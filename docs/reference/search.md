# YCHR Search Specification (`library(search)`)

*Search* is an opt-in, explicitly driven exploration of alternative
branches, provided by the standard library module `search` and
implemented in the Haskell runtime. It is **not** pervasive
backtracking: a program that runs no search executes exactly as it
does today, under the refined operational semantics (ωr), with no VM
changes and no per-step bookkeeping.

Search generalizes the try-keep-or-discard pattern the type checker's
overload resolution once hand-rolled with one throwaway
`run_chr_session/1` per candidate signature; that resolution now runs
over `run_chr_session_ep/1`, `run_chr_session/1` is itself the search
driver (see [`run_chr_session/1` is `run_chr_session_ep/1` made
total](#run_chr_session1-is-run_chr_session_ep1-made-total)), and a
finite-domain solver (propagate, label, propagate, backtrack) would be
another use.

**Availability.** Both backends. How the Scheme runtime implements
the driver is described in
[`dev-docs/SCHEME_BACKEND_GAPS.md`](../../dev-docs/SCHEME_BACKEND_GAPS.md).


## Overview

Search is built from these pieces:

| Piece | Kind | Role |
|---|---|---|
| `alt/1` | CHR constraint, **no rules** | The primitive choice point: a list of alternative goals. Sits inert in the store. |
| `;` | body operator | Surface syntax for a choice between two rule-body conjunctions. Lowers to `alt/1`. |
| `choose/2` | CHR constraint, **derived** | Labeling: bind one variable to one of a list of values. One rule over `alt` and `try_unify`. |
| `between/3` | CHR constraint, **derived** | Labeling over a closed integer interval: unify one variable with each integer of `[Low, High]`, one step at a time. |
| `fail/0` | function | Fails the current branch. |
| `try_unify/2` | CHR constraint | Prolog's `=`: unify, or fail the branch. |
| `solve/1` | function | Runs a goal against a fork of the caller's store; commits to its first solution. |
| `run_chr_session_ep/1` | function, in `library(meta)` | `solve/1` on a fresh, empty session; errors propagate. |
| `findall/2` | function | Runs a goal; collects a copy of a template per solution, then undoes everything. |
| `fold_solutions/4` | function | Folds a function over the solutions, in search order, with early exit. |
| `forall/3` | function | Derived from `fold_solutions`: does every solution satisfy a predicate? |
| `find_n/3` | function | Derived from `fold_solutions`: the first *N* solutions. Terminates on an infinite space. |
| `run_chr_session/1` | function, in `library(meta)` | `run_chr_session_ep/1` made total: a runtime error in the goal is `false` rather than propagating. |

The execution model is *choice at quiescence* (labeling), not
continuation capture:

1. A search entry point forks the calling session (or, for the
   isolated entry points, starts a fresh one) and tells the goal,
   running it to quiescence under the ordinary ωr semantics.
2. At quiescence the driver looks in the store for an alive
   `search:alt/1` constraint. None: the current state is a
   **solution**.
3. Otherwise it takes the *oldest* one, `alt(Goals)`, and tries each
   element of `Goals` in list order: kill the `alt`, tell the goal,
   recurse from step 2.
4. If a branch fails, everything it did is undone and the next
   alternative is tried. When the alternatives run out, the failure
   propagates to the enclosing choice point (or out of the driver).

There is no continuation to capture: after a choice it is always
"tell this goal and propagate to quiescence", which the driver invokes
itself — labeling as CHR does it generally: propagate to fixpoint,
label, repeat.


## The `search` module

```prolog
:- use_module(library(search)).
```

exports

```prolog
:- chr_constraint alt(list(any)), choose(any, list(any)),
                  between(int, int, any), try_unify(any, any).

:- chr_type step(A) ---> continue(A) ; stop(A) ; commit(A).

:- function
    (fail() -> any),
    (solve(any) -> bool),
    (findall(T, any) -> list(T)),
    (fold_solutions(T, any, fun(T, A) -> step(A) end, A) -> A),
    (forall(T, any, fun(T) -> bool end) -> bool),
    (find_n(int, T, any) -> list(T)).
```

`alt/1` has **no rules**; telling it simply stores it. The runtime
recognizes it by its qualified name `search:alt` at arity 1 — one
wired-in name, like `'$call'`, and *provisional*: a general mechanism
for a library to nominate a constraint to the runtime would replace it
without changing the surface language. Everything else in the module
is ordinary CHR and ordinary functions, defined in the library itself.

`alt/1` is declared `:- constraint_use tell_only(alt/1)`: it can be
told from anywhere, but no rule — in this library or in an importing
module — may match on it. A rule head that mentions it is rejected as
`YCHR-45001` when the program is type-checked (see
[type-system.md](type-system.md#constraint-use-checking)); like the
rest of type checking, `--no-check` skips that check.


## Scope: search forks the calling session

`solve(quote(Goal))`, `findall(Template, quote(Goal))` and
`fold_solutions(Template, quote(Goal), F, Acc0)` — and everything built
on them: `forall/3`, `find_n/3`, and `library(state)`'s
`run_state/3` and `run_states/2` ([state.md](state.md)) — run `Goal` in a
**fork of the calling session**:
a session of the same program whose constraint store and propagation
history start as a copy of the caller's, at the moment the entry point
is called. The fork has its own reactivation queue, which starts empty,
and its own call stack.

- **The caller's constraints are visible.** The goal's rules see the
  caller's stored constraints as partners and may fire on them, as a
  rule body's tells would; a caller constraint observing a variable the
  search binds is reactivated *in the fork*. Search explores the goal
  *against* the ambient program state.
- **The caller's store is not changed.** Whatever the search does to
  the store — constraints added, caller constraints removed,
  propagation rules recorded as fired — is discarded when the entry
  point returns, on every exit: commit included. Only bindings of the
  goal's own variables can survive (see
  [What a commit keeps](#what-a-commit-keeps)), so an entry point called
  from a guard does not tell, and a caller constraint that the goal's
  rules consumed is alive and stored again afterwards.
- **The copy is the store as it stands, not a quiescent one.** An entry
  point called from a rule body sees the store mid-rule: the
  constraints the rule removed are already gone, and the active
  constraint is in the copy exactly when the rule keeps it (it is
  stored before a kept rule's body runs). Called from a guard, whether
  the active constraint is in the copy depends on whether it had been
  stored by an earlier activation, so a program must not rely on it.
  Reactivations the caller has queued but not yet run stay with the
  caller; the fork does not run them.
- **Only the search's own choice points are explored.** An `alt` that
  was already in the caller's store — inert outside a search, or
  pending in an enclosing one — is in the copy but is never selected
  by this driver; it is reached, if at all, by the driver that owns it.
- **Goal shape.** `Goal` is a single constraint term, a list of them
  told in order, or a disjunction (see
  [Dynamic disjunction](#dynamic-disjunction)), wrapped in `quote/1`
  to keep it symbolic.
- **Goal resolution is a caller error.** Goal constraint names are
  resolved through the program's exports *in the calling session*
  before the search starts; an unknown, unexported, or wrong-arity
  goal constraint is a loud runtime error — never a `false` result,
  never a failed branch.
- **The goal's variables are its outputs.** The *goal's variables* are
  the unbound variables reachable from `Goal` when the entry point is
  called. They are the result channel, and nothing else is: a commit
  binds them to their values in the solution, and leaves every other
  variable of the caller as it was (see
  [What a commit keeps](#what-a-commit-keeps)). Pass them fresh, and
  unify the caller's own variables with them after the call.
- **Committing to a watched goal variable is a caller error.** If a
  search commits while one of its goal variables is observed by a live
  stored constraint of the calling session, the entry point raises a
  runtime error instead of binding it: `goal variable is observed by a
  stored constraint; pass a fresh variable and unify after the call`.
  A commit binds goal variables outside any rule body, so nothing would
  reactivate that constraint, and its rules would silently miss the new
  value. A search that does not commit — `findall/2`, a fold that never
  answers `commit`, an exhausted `solve/1` — binds nothing and is not
  checked, so it may label a variable the caller's store constrains:
  the caller's constraints see it bound inside the fork, where they are
  reactivated as usual. Like goal resolution, the check runs in the
  calling session, outside `run_chr_session/1`'s catch, so it is never
  a `false`. A constraint of an inert type
  registers no observers (see PROJECT.md, Delay Avoidance), so it does
  not count: nothing would reactivate it either way.

  ```prolog
  % Error if a stored constraint watches R, e.g. after the query
  % bar(R), go(R).
  go(R) <=> solve(quote(foo(R))).

  % Correct: X is fresh; R = X is an ordinary body unification, and
  % reactivates whatever watches R.
  go(R) <=> solve(quote(foo(X))), R = X.
  ```

### Isolated sessions

Two entry points keep the older behaviour, and run `Goal` in a **fresh
session of the current program** instead — an empty store, history and
reactivation queue, with the same rules, functions, host calls and
exports. Neither the caller's constraints nor its choice points are
visible, and the goal's constraints cannot interact with them.

| Entry point | Store | A runtime error in `Goal` |
|---|---|---|
| `solve/1`, `findall/2`, `fold_solutions/4` | fork of the caller's | propagates |
| `run_chr_session_ep/1` (`library(meta)`) | fresh | propagates |
| `run_chr_session/1` (`library(meta)`) | fresh | is `false` |

`run_chr_session_ep/1` ("error-propagating") is `solve/1` on a fresh
session: same driver, same commit on the first solution. It lives in
`library(meta)` beside `run_chr_session/1`, which differs from it only
in catching errors. It exists for a computation that has to
be sealed off from its caller in both directions — the type checker's
overload search, whose attempts must not see the caller's reported
errors and keep their own inside the branch. Everything else in
this document applies to all three; where the starting store matters,
the text says so.

## Choice points

### Selection order

At quiescence the driver scans the store for alive `search:alt/1`
suspensions and takes the **oldest** — first by store insertion
order. Alternatives are tried in **list order**, left to right. Search
is therefore depth-first and fully deterministic: a given program and
goal yield a fixed sequence of solutions.

A type-checked program has no rule that can remove or rewrite an
`alt` before the driver sees it, since `alt/1` is `tell_only` (under
`--no-check` such a rule compiles and fires; see above). The driver
only ever considers what is alive and stored at quiescence.

### Firing a choice

For alternative `G` of `alt(Goals)` the driver, in order:

1. takes a trail mark and snapshots the store refs (see
   [Undo](#commit-and-undo));
2. kills the `alt` constraint, so an alternative cannot rediscover its
   own choice point and recurse forever;
3. **tells** `G` — one constraint, or each element of a list in order,
   or a nested `alt` when `G` is a `;` compound;
4. recurses into step 2 of the overview.

Telling a goal runs the ordinary VM activation path, which drains the
reactivation queue itself; the driver adds nothing on top.

Each alternative is a *goal*, not a value: the choice is between
computations, not bindings. Binding a variable is one computation
among others, which is why `choose/2` is derived rather than
primitive.

### Goal names inside a choice point

Alternatives are resolved when the choice is fired, not when the `alt`
was told, and a *qualified* name is taken at its word — no export
check — because disjuncts lifted out of a `;` are module-internal
constraints no module exports, and they have to be reachable.

An *unqualified* name still goes through the export list, since
nothing at the choice point says which module wrote it; an
alternative naming a constraint the module keeps to itself has to be
spelled `mod:name`:

```prolog
pick_hidden(X) <=> alt([quote(mine:hidden(X, 1)), quote(mine:hidden(X, 2))]).
```

Either way, a name that resolves to no tell procedure is a runtime
error, never a failure.

### `choose/2`, derived

`choose(X, Alts)` binds `X` to one of the values in `Alts`, by one
library rule:

```prolog
choose(X, Alts) <=> alt(maplist(fun(A) -> quote(try_unify(X, A)) end, Alts)).
```

Three visible consequences:

- `choose` does **not** sit in the store: the rule fires at tell time
  and the `alt` is what is stored. A rule of yours can intercept
  `alt`, not `choose`.
- A non-member alternative fails through `try_unify/2`, so the
  backtrack reason is `fail`.
- A non-list `Alts` is a runtime error inside `maplist` at *tell*
  time, not at the choice point.

The driver may later recognize `choose` directly as a fast path — it
is the labeling primitive, and the extra tell plus closure call per
alternative is a measurable constant. That is an optimization, not a
semantic change, and it is not done today.

### `between/3`, derived

`between(Low, High, X)` binds `X` to each integer of the closed
interval `[Low, High]`, ascending, *one step at a time*. It is one
library rule over a small internal step function:

```prolog
between(Low, High, X) <=> alt(between_alts(Low, High, X)).

between_alts(Low, High, _) when Low > High -> [].
between_alts(Low, High, X) ->
    Next is Low + 1,
    [quote(try_unify(X, Low)), quote(between(Next, High, X))].
```

Each step stores a two-alternative `alt`: take the current integer, or
carry on from the next one. Nothing beyond the current step is built, so
the work is proportional to the values actually visited rather than to
the size of the interval: over `between(1, 1000000000, X)`, three
`find_n/3` solutions cost three steps and `solve` reaches the first in
one, where a materialized `range/2` would have to build the whole
interval first. What the stepwise form gives up is the eager form's
flat alternative list: enumerating *N* values costs *N* rule firings and
*N* choice points, the `;`-generator path's cost (see
[`search_generate`](../../test/golden/search_generate/search_generate.chr)),
whereas `choose(X, range(Low, High))` pays for the whole list up front
and then one tell per value.

`Low > High` is the empty interval and so immediate exhaustion: the
branch fails, exactly as `choose(X, [])` does. The step function answers
`[]` rather than calling `fail/0`, so telling an inverted interval
**outside** a search leaves an inert `alt` instead of raising. A bound
`X` turns each step into a membership test through `try_unify/2`; since
the walk is one integer at a time, a value in the interval is reached in
as many steps as its distance from `Low`.

The bounds are **demanded**: `between_alts` compares them, so a bound
that is still unbound when `between` is told is a runtime error at tell
time — not a branch failure and not a delay. (The declared `int`
arguments reject a non-integer call site statically; a value smuggled
through an `any` position follows `lists:range/2`'s arithmetic.) That
is why the rule carries no guard. A guard such as `Low =< High` would
soft-fail on an unbound bound and leave `between` in the store, and a
goal that quiesces with no live `alt` is a **solution**, so
`between(K, 3, X)` would silently succeed with `X` unbound. Comparing
in the step function's *guard* — reached from the rule's body, where
only a rule guard is soft-caught — makes the demand a hard error
instead, and the error names the comparison (see
[Failure and error](#failure-and-error)).

Like `choose`, `between` never reaches the store: the rule fires at
tell time and what is stored is the `alt`. A rule of yours can intercept
that `alt`, not the `between`.

### ωr interaction

Each branch inherits the store, the propagation history, and the
reactivation queue as they stood at the choice point — at the first
choice point of a forking search, that includes everything copied from
the caller, and all three are
restored when the branch is undone. Two consequences:

- A rule that fired in a failed branch is **not** recorded as fired in
  the next alternative: the history snapshot is rolled back with
  everything else, so the same propagation rule fires again if the
  next alternative reaches the same match.
- A rule that fired *before* the choice point stays recorded in every
  branch, which keeps a propagation rule from re-firing per
  alternative.

Within a branch, ωr is unchanged: the branch is an ordinary CHR
computation run to quiescence.


## Disjunction (`;`)

`;` is an infix body operator (`xfy`, priority 1100, so it binds
looser than `,`). Each side is an ordinary body conjunction:

```prolog
h(X) <=> p(X), (b(X) ; c(Y), d(X, Y)), q(X).
```

A module that writes `;` in a rule body must import `library(search)`;
otherwise the disjunction is rejected as `YCHR-20021`
(`DisjunctionWithoutSearch`). The `search:alt` reference is generated,
not written, so qualifying is not an escape here.

`;` belongs to a rule body and nowhere else: a guard, an `is`
right-hand side, or a function body has no goals to choose between,
and a `;` there is rejected as `YCHR-20022`
(`DisjunctionNotInRuleBody`). Inside `quote/1` it stays ordinary data,
which is what makes the dynamic form below work.

### Choice is still at quiescence

**`;` does not branch where it is written.** It tells an `alt`
constraint, which sits in the store until the goal reaches quiescence:
in `p(X), (b(X) ; c(X)), q(X)` the goal `q(X)` is told — and runs to
completion — *before* either branch is picked. Same ωr fixpoint,
different order than Prolog's left-to-right resolution: `;` is not a
control-flow construct suspending the rest of the body but a
constraint recording what is left to decide.

### Variables

A disjunct may mention any variable of the enclosing rule — head,
guard, or body — and introduce fresh ones. Sharing is ordinary: a
binding a branch makes is visible to constraints told before or after
the disjunction, and undone with the branch.

A variable that occurs only inside one disjunct is still allocated
once, before the choice, so it is the same variable in every
alternative that mentions it and survives into code after the
disjunction:

```prolog
h(X) <=> (a(Y) ; b(Y)), c(Y).
```

`c(Y)` is told with `Y` unbound, before the branch is picked, and is
reactivated if the branch binds `Y`.

### `=` stays strict

A failing `X = Y` inside a disjunct is a **runtime error**, exactly as
anywhere else in a rule body ([Failing
unification](#failing-unification)): disjunction does not turn a bug
into a dead end. Write `try_unify(X, Y)` when a mismatch is a dead
end, or `choose(X, [...])` when the disjunction is over values rather
than goals; the error message names both.

### Lowering

Every disjunct is lifted into its own constraint, exactly as lambdas
are lifted into their own functions. This is *explanatory* — the
lifted names are internal, not part of the language — but it pins the
semantics precisely:

```prolog
h(X) <=> p(X), (b(X) ; c(Y), d(X, Y)), q(X).
% ==>
h(X) <=> p(X), alt([quote('__disj_1'(X)), quote('__disj_2'(X, Y))]), q(X).
'__disj_1'(X)    <=> b(X).
'__disj_2'(X, Y) <=> c(Y), d(X, Y).
```

A disjunct's parameters are the variables it shares with the enclosing
rule's scope, sorted ascending, as lambda lifting does for captured
variables. The lifted constraints are declared arity-only (every
argument `any`); the type checker has already checked each disjunct in
place, against the enclosing rule's typing, before this runs.

Nesting needs no special treatment: an inner `;` lowers to an inner
`alt`, told inside the chosen branch and therefore picked at *that*
branch's next quiescence.

### Dynamic disjunction

Inside `quote/1` a `;` compound stays symbolic data, and the driver
interprets it when it reads the goal:

```prolog
Ok is solve(quote((p(X) ; q(X)))).
```

Each side is a goal in the dynamic sense — a constraint term, a list
of them, or a further `;` — so a conjunction must be written as a list,
`quote((p(X) ; [q(X), r(X)]))`. This is the only form of `;` available
at the top level of a query, which is not a rule body and has no place
to lift a disjunct to: a bare `;` there is rejected as `YCHR-30006`
(`DisjunctionInQuery`).


## Failure and error

Search distinguishes **failure** — an ordinary control-flow outcome,
scoped to the current branch — from **error**, which is not.

### `fail/0`

`fail` fails the innermost enclosing branch. It never returns, so its
declared result type (`any`) is never inhabited; write it in body
position (`... <=> fail.`) or as the right-hand side of a conditional
expression.

Calling `fail` when **no search is active** is a runtime error
(`YCHR-60001`, message `fail/0 outside a search`) — loud, not silent
success or a stuck query. A `run_chr_session/1` goal counts as a
search, so `fail/0` inside one fails that sub-session's branch and is
reported as `false`.

### Runtime errors propagate

A runtime error raised inside a branch — arithmetic on a non-number, a
failing body unification, no matching equation — is **not** a branch
failure: it unwinds out of the search entirely and reaches the caller
unchanged — deliberately *unlike* `run_chr_session/1`, which maps
every error to `false`. Conflating a bug with a dead end is exactly
what makes generate-and-test programs undebuggable, so the total
variant is a separate entry point, not a flag on this one.

Bindings are still rolled back to the search's base mark before the
error propagates (ISO `catch/3`-style rollback), so a caller that
catches it — an enclosing `run_chr_session/1`, say, which turns it
into `false` — resumes with the variables it had.

### What can fail a branch

Exactly two things:

1. An explicit `fail/0` — including via `try_unify/2` and therefore
   via `choose/2`, both of which are defined in terms of it.
2. Exhaustion: an `alt` whose alternatives have all been tried, which
   includes `alt([])` and `choose(X, [])`.

A **failing unification in a rule body remains a runtime error**, not
a branch failure — see below.

### Failing unification

`X = Y` in a rule body is a hard runtime error when the two sides
cannot be unified (`YCHR-60001`, `unification failure: cannot
unify …`), search or no search. A body `=` that can never succeed is
a bug in the rule, and a silent dead end would trade the diagnostic
for a wrong answer with no way to get the diagnostic back.

Prolog's `=`, which fails rather than erroring, is a separate
constraint:

```prolog
:- chr_constraint try_unify(any, any).

try_unify(X, Y) <=> unifiable(X, Y) | X = Y.
try_unify(_, _) <=> fail.
```

That is the whole definition — ordinary CHR over the prelude's
`unifiable/2`, no runtime support of its own. Write `try_unify(X, Y)`
in a rule body wherever a mismatch should be a dead end rather than a
bug:

```prolog
place(X, Y) <=> choose(X, [1, 2, 3]), try_unify(Y, X).
```

`unifiable/2` binds nothing, so the guard never leaves a half-done
binding behind, and never raises an instantiation error — an unbound
operand simply means "yes, these can unify".

For a variant that also rejects cyclic answers, swap in
`unifiable_with_occurs_check/2` (see [language.md §Testing
unification first](language.md#testing-unification-first)):

```prolog
try_unify_oc(X, Y) <=> unifiable_with_occurs_check(X, Y) | X = Y.
try_unify_oc(_, _) <=> fail.
```

Then `try_unify_oc(X, f(X))` kills the branch instead of building a
cyclic term.

`try_unify/2` fails via `fail/0`, so calling it **outside a search**
is the same error as calling `fail/0` there; the message names
`fail/0` rather than `try_unify/2`, and the call stack on the error
identifies the rule.

### `run_chr_session/1` is `run_chr_session_ep/1` made total

`run_chr_session/1` (in [`library(meta)`](../../libraries/meta.chr))
is the same driver as `run_chr_session_ep/1`: same fresh session, same
base mark, same commit on the first solution. A choice point the goal tells is
explored exactly as under `solve/1`, and the first solution is
committed (see [What a commit keeps](#what-a-commit-keeps)).

The one difference is at the top of this section: a runtime error
raised inside the goal becomes `false` instead of propagating. That
makes it the language's only error catcher, and is why it is a host
call rather than one line of CHR — there is no catch form to write it
with.

It is therefore **total**: `true` if and only if the goal reaches a
solution, `false` otherwise — runtime error, branch failure, or
exhausted search space alike. Every `false` unwinds to the base mark,
so a failed sub-session leaves no bindings behind.

The cost: `false` does not distinguish "the goal hit a bug" from "the
goal deliberately failed" — bounded, as it is not for search itself,
because the caller gets a boolean it must test rather than a
computation that silently continues.


## Commit and undo

### Undo mechanism

Everything a branch does is undone by two mechanisms:

- **Snapshot** for the store refs — the type-indexed store, the
  suspension map, the propagation history, and the reactivation queue.
  All four hold *persistent* structures behind an `IORef`, so a
  snapshot is a pointer read and a restore a pointer write.
- **A trail** for the mutable cells a snapshot cannot reach: logical
  variable cells (bindings *and* observer-list updates) and the
  `alive` / `stored` flags on suspensions. Every write to those cells
  records its previous contents; unwinding replays them in reverse.

The variable and suspension-id counters are **not** rolled back: they
stay monotonic across backtracking, so an id allocated in an abandoned
branch is never reused, and a stale observer id in some other session
cannot silently reactivate an unrelated constraint.

### One shared trail, marks per choice point

There is **one trail per outermost search**, shared down through every
fork inside it, with a mark taken per choice point (WAM-style) — not
one trail per fork. Store refs are per-fork and vanish with the fork,
but *variable cells are shared across forks*: an inner `solve` that
commits inside an outer search branch must leave its trail entries
visible to the outer driver, or the outer branch's unwind would miss
the inner-committed bindings and the next alternative would run
against contaminated state.

The rules:

- **Fork inheritance.** A fork installs a fresh trail only when there
  is none already, otherwise sharing the enclosing one, so a
  sub-session's writes to shared variables inside an enclosing search
  branch are undone with that branch. Outside every entry point there
  is no trail and nothing is recorded.
- **Marks delimit undo, not forks.** The driver takes a *base mark* on
  entry and a mark per alternative. A failed branch unwinds to that
  alternative's mark; exhaustion, any ending that does not commit, and
  an escaping runtime error unwind to the base mark.
- **A commit's bindings are recorded like any other.** The bindings a
  commit makes (see below) go on the shared trail, so an enclosing
  driver can still undo them.

### What a commit keeps

A commit — `solve/1` and `run_chr_session_ep/1` reaching their first
solution, `run_chr_session/1` returning `true`, a fold step answering
`commit` — keeps exactly one thing: the values of the goal's variables.
At the solution the driver

1. reads each of the goal's variables at its value in the solution,
   dereferenced throughout: a variable the branch bound is replaced by
   its value, and one still unbound stays itself;
2. unwinds everything to the base mark, as a search that does not
   commit does;
3. binds each of the goal's variables to the value read in step 1.

So a search changes nothing in its caller except binding the goal's
variables. A binding the branch made to any other variable of the
caller — for instance by a rule that fired on a copy of a caller
constraint and unified one of its arguments — is undone, together with
the store change that came with it. What the solution saw in such a
variable is kept only where it reached the goal's variables, by value.

In a fresh session every variable the goal can reach came in through
the goal, so there the rule only states what a commit always did.


## Entry points

### `solve/1`

`Ok is solve(quote(Goal))`

Runs `Goal` and stops at the **first solution**, returning `true`.
That solution is **committed**: the goal's variables are bound to their
values in it, and are visible to the caller. Nothing else is kept: the
fork's store is discarded, and any other variable the branch bound is
unbound again (see [What a commit keeps](#what-a-commit-keeps)). If the search space
is exhausted without a solution, everything is unwound to the base mark
and `solve` returns `false`.

"Committed" is relative to the enclosing computation: a `solve`
running inside a search branch leaves its trail entries on the shared
trail, and they are undone if *that* branch is later abandoned.

`run_chr_session_ep/1`, in `library(meta)`, is this entry point on a
fresh session rather than a fork of the caller's, and
`run_chr_session/1` is that with a runtime-error catch around it; see
[Isolated sessions](#isolated-sessions) and [`run_chr_session/1` is
`run_chr_session_ep/1` made
total](#run_chr_session1-is-run_chr_session_ep1-made-total).

### `findall/2`

`Solutions is findall(Template, quote(Goal))`

Explores the **whole** search space and returns the list of solutions,
in search order. At each solution `Template` is copied with
`copy_term/1` semantics — a fresh, structure-sharing-free snapshot
with a distinct fresh variable for each unbound variable it still
contains — and appended to the result.

When the search finishes, **everything is unwound to the base mark**:
the list of copies is all that survives, and no binding made during
the search is visible afterwards. An empty search space gives `[]`,
`findall`'s way of saying "no solutions" — it never fails and never
returns `false`. Exploring the whole space, it does not terminate on
an infinite one; use `find_n/3`.

`Template` is an ordinary expression argument, evaluated once before
the search starts, so it is normally a variable (or a term over
variables) that the goal binds. Being an *evaluated* position, every
variable in it must already be in scope — in a rule body, the head has
to bind it (`YCHR-40002`):

```prolog
% Rejected: X and Y appear in an evaluated position without being bound.
all_pairs(Ss) <=> Ss is findall([X, Y], quote(pair(X, Y, 5))).

% Accepted: the head binds them. They are left unbound afterwards,
% since findall unwinds everything.
all_pairs(X, Y, Ss) <=> Ss is findall([X, Y], quote(pair(X, Y, 5))).
```

This is unlike Prolog's `findall/3`, where the goal's variables are
local to the call.


## Iterating over solutions

`solve` and `findall` are the two extremes: stop at the first
solution, or collect them all. `fold_solutions/4` is the general form:
a fold over the solution sequence, in search order, with early exit
and the driver in control of the iteration.

```prolog
Acc is fold_solutions(Template, quote(Goal), F, Acc0)
```

At each solution, in search order, the driver evaluates

```prolog
'$call'(F, copy_term(Template), Acc)
```

with the solution's bindings still live and nothing yet undone. `F`
returns a `step`:

| Result | Effect |
|---|---|
| `continue(A)` | The accumulator becomes `A`. Backtrack and look for the next solution. |
| `stop(A)` | Stop now. Unwind everything to the base mark. `fold_solutions` returns `A`. |
| `commit(A)` | Stop now. Keep this solution's values of the goal's variables, as `solve` does (see [What a commit keeps](#what-a-commit-keeps)). `fold_solutions` returns `A`. |

Exhausting the search space unwinds everything to the base mark and
returns the accumulator as it stands. `stop` and `commit` differ only
in what happens to the bindings; `stop` is the one you want unless you
specifically need the witness. Making the shorter name the undoing one
is deliberate: committing inside a fold is the surprising outcome, so
it is the one you have to name.

Two properties keep the fold itself intact across backtracking:

- **The witness is a copy.** `copy_term` gives the accumulator a
  snapshot with fresh variables, structurally independent of the
  branch it came from.
- **The accumulator is host state.** It lives in the driver, not in
  the store or on the trail, so backtracking does not touch it.

### What the fold may carry

Those two cover the accumulator's *reference*, not everything
reachable through it. `F` can return a value that *points at* a
variable the branch bound, and the driver stores the accumulator
exactly as it comes back; when the branch is undone the cell reverts,
and so does what the accumulator shows.

**Carry the witness.** That is why `fold_solutions` hands `F` a copy
rather than letting it read the goal's variables directly. Both folds
below are over `pick(X) <=> choose(X, [1, 2, 3])`:

```prolog
% Correct: the witness is a copy and survives the undo.
Xs is fold_solutions(X, quote(pick(X)), fun(C, A) -> continue([C|A]) end, [])
% Xs = [3, 2, 1]

% Wrong: X is the goal's own variable, and every branch that bound it
% has been undone by the time the fold returns.
Xs is fold_solutions(X, quote(pick(X)), fun(_, A) -> continue([X|A]) end, [])
% Xs = [_, _, _]
```

There is no error and no warning: the second fold visits all three
solutions and reports none of them.

`F` is an expression function, so it cannot tell constraints into the
caller's store and has no `=`. It can still bind one of the caller's
variables indirectly, by calling a search entry point that commits —
`solve/1`, or a nested `fold_solutions` whose step answers `commit`;
such a binding is undone by the enclosing backtrack like any other, so
the rule below covers it too.

If you need something from the branch the witness does not carry, make
the template carry it — `fold_solutions([X, Y], …)` copies both — or
copy it yourself with `copy_term`:

```prolog
Xs is fold_solutions(X, quote(pick(X)),
                     fun(_, A) -> continue([copy_term(X)|A]) end, [])
% Xs = [3, 2, 1]
```

The driver does not copy the accumulator for you: that would cost a
full traversal per solution — quadratic for a fold that builds a list
— and leave `fold_solutions` slower than `findall/2` at `findall`'s
own job.

Two error cases: `fail/0` inside `F` fails the current branch, which
behaves exactly like `continue` with the accumulator unchanged, and a
return value that is not a `step` is a runtime error. Runtime errors
raised by `F` propagate out of the search, after unwinding to the base
mark, like any other error in a branch.

`solve` and `findall` are expressible over `fold_solutions` —
`commit(true)` at the first solution, and `continue` accumulating
copies to exhaustion — and stay host calls only because they are
already there and pay no `'$call'` per solution.

### `forall/3`

```prolog
Ok is forall(Template, quote(Goal), P)
```

`true` when `'$call'(P, Copy)` holds at every solution; stops at the
first counterexample and returns `false`. Everything is unwound either
way, and a search with no solutions at all is vacuously `true`.

### `find_n/3`

```prolog
Xs is find_n(N, Template, quote(Goal))
```

The first `N` solutions, as copies of `Template` in search order —
`findall` with a bound. Fewer than `N` if the space is smaller;
`[]` when `N` is zero or negative, without running the goal at all.
`find_n` stops with `stop`, so **everything is unwound** and, as with
`findall`, the copies are all that survives — which is what makes it
usable on an infinite generator, where `findall` would not terminate.


## Nesting

Search nests: an entry point may appear in a rule body, in a
function, in a guard-called function, and inside a goal that is itself
under search. Each nested call forks again and takes its own marks on
the one shared trail:

- an inner **commit** binds the inner goal's variables, on the shared
  trail, so the enclosing driver may still undo them;
- an inner **failure** unwinds only to the inner driver's own marks,
  leaving the outer branch's state alone;
- an inner **error** unwinds to the inner base mark and then keeps
  propagating outward, unwinding each enclosing driver to *its* base
  mark in turn — until it reaches a `run_chr_session/1`, which stops
  it and reports `false`.

An inner forking search copies the outer branch's store, pending
`alt` constraints included, but selects only the choice points told
after it was entered (see [Scope](#scope-search-forks-the-calling-session)),
so it never takes an outer search's pending choice.


## Edge cases

| Situation | Behaviour |
|---|---|
| `alt([])`, `choose(X, [])` | The branch fails: zero alternatives is immediate exhaustion. |
| `alt(G)` where `G` is not a proper list (an atom, an integer, a partial list ending in an unbound variable) | Runtime error at the choice point. Not a failure. |
| An alternative that is not a goal (an integer, an unbound variable) | Runtime error at the choice point, when that alternative is reached. Earlier alternatives may already have produced solutions. |
| An alternative naming a constraint that does not exist | Runtime error at the choice point. Not a failure. |
| `choose(X, Alts)` where `X` is already bound | `try_unify` makes it a membership test: alternatives that do not unify with `X`'s value fail individually, and the branch continues with the next one. |
| `choose(X, Alts)` where `X` is bound by propagation *after* the `choose` was told | Same as above — `X` is dereferenced when the alternative is tried, not when the `choose` was told. |
| `choose(X, Alts)` where `Alts` is not a proper list | Runtime error at *tell* time, inside `maplist`, before anything is stored. |
| `between(Low, High, X)` with `Low > High` | The branch fails: the empty interval is immediate exhaustion, exactly `alt([])`. Outside a search it is an inert `alt`, not an error. |
| `between(Low, High, X)` where `X` is already bound | `try_unify` makes each step a membership test, as in `choose/2`; a value inside the interval is reached one integer per step. |
| `between(Low, High, X)` where a bound is still unbound when `between` is told | Runtime error at tell time, from the comparison in `between_alts/3`. Not a failure, and not a delay: a guard would quiesce as a solution with `X` unbound. |
| Several `alt` constraints alive at quiescence | The oldest is taken; the others stay stored and are reached at a later quiescence, in insertion order. |
| An `alt` killed by a user rule | Never seen by the driver. |
| An `alt` told inside a branch — including the inner `alt` of a nested `;` | Picked up at that branch's next quiescence, so it is nested *under* the current choice. |
| The goal quiesces with no `alt` at all | One solution, immediately. |
| A commit onto a goal variable observed by a live stored constraint of the caller | Runtime error instead of the commit, from every entry point that commits, `run_chr_session/1` included. A search that does not commit is not affected. See [Scope](#scope-search-forks-the-calling-session). |
| An empty goal list | Quiesces immediately with no `alt`: one solution. |
| Non-terminating propagation inside a branch | Does not terminate. Search adds no fairness or depth limit. |
| `;` in a module that does not import `library(search)` | Compile-time error, `YCHR-20021`. |
| `;` in a guard, an `is` right-hand side, or a function body | Compile-time error, `YCHR-20022`. |
| `;` at the top level of a query | Compile-time error, `YCHR-30006`. Wrap it: `solve(quote((A ; B)))`. |


## Tracing

The REPL's `:trace` emits six search events: entering and leaving a
search, selecting a choice point, trying an alternative, reaching a
solution, and backtracking.

Abridged from `:trace --all bound_pick(X, Ss).` over
`test/golden/search_basic`, where `X` is bound to 2 before a
`choose(X, [1, 2, 3])`, so labeling is a membership test. Elided:
the frames outside the search, `choose`'s `maplist` building its three
goals, the ordinary activation of the second and third `try_unify`,
and the alternative list where it repeats as an argument.

```
      call search:findall(2, pick3(2))
        search findall
        tell search_basic:pick3(2)
          activate c#1: search_basic:pick3(2)
            try occurrence search_basic:pick3 #1 (rule __rule_31)
              fire __rule_31 [c#1]
              kill c#1: search_basic:pick3(2)
              tell search:choose(2, [1, 2, 3])
                activate c#2: search:choose(2, [1, 2, 3])
                  try occurrence search:choose #1 (rule __rule_20)
                    fire __rule_20 [c#2]
                    kill c#2: search:choose(2, [1, 2, 3])
                    ...
                    tell search:alt([try_unify(2, 1), try_unify(2, 2), try_unify(2, 3)])
                      activate c#3: search:alt([...])
                        store c#3: search:alt([...])
        choice c#3: [try_unify(2, 1), try_unify(2, 2), try_unify(2, 3)]
        try alt 1/3: try_unify(2, 1)
        tell search:try_unify(2, 1)
          activate c#4: search:try_unify(2, 1)
            try occurrence search:try_unify #1 (rule __rule_22)
              call prelude:unifiable(2, 1)
                host call unifiable(2, 1) = false
              return false
              guard failed
            try occurrence search:try_unify #2 (rule __rule_23)
              fire __rule_23 [c#4]
              kill c#4: search:try_unify(2, 1)
              call search:fail
        backtrack (fail)
        try alt 2/3: try_unify(2, 2)
        tell search:try_unify(2, 2)
          ...
              unify 2 = 2
        solution
        backtrack (more solutions wanted)
        try alt 3/3: try_unify(2, 3)
        tell search:try_unify(2, 3)
          ...
              call search:fail
        backtrack (fail)
        end search findall (exhausted)
        host call findall(2, pick3(2)) = [2]
```

The `choose` layer is what the derived form costs in a trace: a rule
firing, a `maplist` over the values, and a `try_unify` tell per
alternative. A hand-written `alt` shows only the last three levels.
Each occurrence also reports the `fire` that keeps or removes the
constraint, the guard decision that dropped it (here `try_unify`'s
`unifiable` guard rejects `2` against `1` and `3`), and what the
`kill` takes out of the store.

`backtrack` is emitted **after** the undo, so when it appears the
bindings, store, history and reactivation queue are back to what they
were at the choice point. Its reason distinguishes the two ways a
branch can fail from the one way it can succeed and still be
backtracked out of:

| Reason | Meaning |
|---|---|
| `fail` | `fail/0` was called. |
| `alternatives exhausted` | Every alternative of the choice point has been tried. |
| `more solutions wanted` | A solution was reached and the caller asked to keep going. This is `findall`'s normal mode, and is *not* a failure. |

`end search` reports `(committed)`, `(stopped)` or `(exhausted)`.
The label after `search` is the entry point, so `run_chr_session/1`
traces as `search run_chr_session` and `end search run_chr_session`
like any other.


## Worked example

Labeling is the smallest example that exercises every part of the
model — propagate, choose, prune, backtrack — so it is used here; it
is not what search exists for.

```prolog
:- module(search_example, [pair/3]).
:- use_module(library(search)).

:- chr_constraint pair(any, any, any), sum_is(any, any, any).

% Post both choices and the check in one go.
pair(X, Y, S) <=> choose(X, [1, 2, 3]), choose(Y, [1, 2, 3]), sum_is(X, Y, S).

% The guard demands both values, so while X or Y is unbound it delays
% (soft-guard failure) and `sum_is` stays stored. Labeling binds them;
% reactivation retries the guard; a wrong sum fails the branch.
sum_is(X, Y, S) <=> not(X + Y == S) | fail.
```

`Ok is solve(quote(pair(X, Y, 5)))` binds `X = 2`, `Y = 3` — the first
pair in search order that survives the check — and
`Ss is findall([X, Y], quote(pair(X, Y, 5)))` yields
`Ss = [[2, 3], [3, 2]]` with `X` and `Y` left unbound.

Written with `;`, the choice is between goals rather than values —
what you want when the branches do different work:

```prolog
% A tiny generator. `nat(N)` binds N to 0, 1, 2, ... in order.
:- chr_constraint nat(any), succ_of(any, any).

nat(N) <=> (try_unify(N, 0) ; nat(M), succ_of(M, N)).
succ_of(M, N) <=> integer(M) | N is M + 1.
```

The guard on `succ_of` is not decoration: the second branch tells
`nat(M)` and `succ_of(M, N)` together, and the inner choice that binds
`M` is not made until the next quiescence, so without the guard
`M + 1` would be reached with `M` unbound and abort. Delaying on an
unbound argument is the ordinary way to write a rule that has to wait
for a choice.

`Ns is find_n(5, N, quote(nat(N)))` yields `Ns = [0, 1, 2, 3, 4]`.
`findall` on the same goal would not terminate.

Complete, runnable programs live in `test/golden/search_*/`.


## Non-goals

- **No pervasive backtracking.** Nothing outside a search entry point
  is undoable.
- **No continuation capture.** The `Chr` monad is untouched; there is
  no `logict`-style non-determinism monad, and CHR code cannot suspend
  and resume a computation.
- **No cursor over solutions.** Iteration is *internal* — the driver
  runs the loop and calls back into the program. There is no handle a
  caller can hold and pull from, because the state a solution depends
  on lives on a shared trail the caller could unwind out from under
  it. An external iterator needs the driver rewritten around an
  explicit stack — worth doing for a REPL that offers Prolog's `;`
  prompt, and not in scope here.
- **No search strategies.** Depth-first, left-to-right, in list order.
  No breadth-first, no iterative deepening, no branch-and-bound, no
  labeling heuristics. A heuristic is expressible in the program: build
  the alternatives list in the order you want, and choose *when* to
  tell the choice point.
- **No constraint-directed backjumping.** A failure discards the whole
  branch; there is no analysis of which choice caused it.
- **No finite-domain solver.** `library(search)` provides the choice
  and undo mechanism only; an FD library could be built on top of it,
  separately.
