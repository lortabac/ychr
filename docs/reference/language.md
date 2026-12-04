# YCHR Language Reference

YCHR accepts standard CHR with Prolog-compatible syntax: constraint
declarations, simplification (`<=>`), propagation (`==>`) and
simpagation (`\`) rules, guards, bodies. Below: where YCHR diverges
from the K.U.Leuven CHR-in-Prolog dialect. The optional
static type checker is specified in [type-system.md](type-system.md).

## Lexical syntax

- Comments: `%` to end of line. No block comments.
- Atoms: a lowercase letter, then letters, digits, `_`. `__` is
  reserved (the compiled-name separator). Prefix word operators
  (`chr_constraint`, `function`, `class`, …) must be quoted to be used
  as atoms. Quoted atoms are `'…'`: `''` for a quote, escapes `\\`,
  `\'`, `\n`, `\t`; any other `\c` is `c`. `__` and `%%u` are rejected
  inside quotes too.
- A bare atom and a 0-arity data constructor are the same value.
- Variables: an uppercase letter or `_`, then letters, digits, `_`.
  `_` alone is the anonymous variable; each occurrence is distinct. In a
  rule head or equation pattern it is the wildcard: it matches anything
  and binds nothing. Everywhere else it is an ordinary fresh variable.
  A `_` passed to a macro becomes a fresh named variable, shared by
  every copy of that argument
  ([macros.md](macros.md#expanding-a-goal-macro)).
- Integers: decimal digits, optional `-`, arbitrary precision. No `_`
  separators, no hex/octal/binary.
- Floats: `digits.digits`, optional `-`. No exponent.
- Strings: `"…"`, escapes `\"`, `\\`, `\n`, `\t`. Type `string`, not
  code lists.
- `:` qualifies a name with its module: `lists:append`.
- `::` (`xfx 200`, looser than `:`) attaches a label: `x :: X` in a
  type declaration, `point::x` in a
  [labelled field](#labelled-fields) reference.
- `[]`, `[a, b]`, `[H | T]` are `'.'/2` cells.

## Directives

| Directive | See |
|---|---|
| `:- module(Name, Exports).` / `:- module(Name).` | [Modules](#modules) |
| `:- use_module(M).` / `:- use_module(M, Imports).` | [Modules](#modules) |
| `:- chr_constraint Decls.` | [Constraints](#constraints) |
| `:- chr_type T ---> Cs.` / `:- opaque_type T.` | [Type and constructor exports](#type-and-constructor-exports), [type-system.md](type-system.md) |
| `:- function` / `:- open_function` / `:- class` / `:- open_class` | [Functions](#functions) |
| `:- extend_function` / `:- extend_class` / `:- extend_class_type` | [Declaration placement](#declaration-placement) |
| `:- inline Decls.` | [Inlining](#inlining) |
| `:- constraint_use Decls.` | [Constraint use](#constraint-use) |
| `:- macro Head ---> [Goals].` / `:- macro Name/N.` and `Head ---> [Goals].` clauses | [macros.md](macros.md) |
| `:- macro_decls Head ---> [Clauses].` / `:- macro_decls Name/N.`, and uses `:- Name(Args).` | [macros.md](macros.md#declaration-macros) |

Declaration directives take comma-separated lists:
`:- chr_constraint a/1, b/2.` Any other directive is a
[declaration macro](macros.md#using-a-declaration-macro) use. If no
such macro is visible, it's an error (`UnknownDirective`, YCHR-15024),
so delete foreign Prolog directives like `:- dynamic(foo/1)`. (Written
without parentheses, `:- dynamic foo/1.` is a syntax error, YCHR-50001:
`dynamic` is not an operator.)

## Rules

```
[Name @] Head <=> [Guard |] Body.            % simplification
[Name @] Head ==> [Guard |] Body.            % propagation
[Name @] Kept \ Removed <=> [Guard |] Body.  % simpagation
```

Heads are comma-separated constraint applications. A head conjunct
that names a function at that arity, or a `host:` call, is an error
(`YCHR-20050`); a constraint `f/1` next to a function `f/2` is fine.
A data constructor, qualified or not, is not a constraint either: a
qualified one in a head or a body goal is `YCHR-20051`.
Guards are comma-separated boolean expressions with ask semantics (no
binding); they are expressions, not Prolog predicates, and may call
[host functions](#host-calls) or user-defined functions. Bodies are
comma-separated tells; [`tell/N`](#dynamic-tells-telln) tells a
constraint chosen at run time.

## Modules

A module may declare its name, its exports and its imports:

```prolog
:- module(order, [leq/2]).
:- use_module(library(lists)).
:- chr_constraint leq/2.

reflexivity   @ leq(X, X) <=> true.
antisymmetry  @ leq(X, Y), leq(Y, X) <=> X = Y.
idempotence   @ leq(X, Y) \ leq(X, Y) <=> true.
transitivity  @ leq(X, Y), leq(Y, Z) ==> leq(X, Z).
```

Without an export list:

```prolog
:- module(order).
```

This exports every constraint, function, type, macro and operator the
module declares, and re-exports no imports. A file with no `:- module` header
is an *unnamed* module with the same visibility; diagnostics call it
`<a>` for `a.chr`. Several header-less files may be combined, but two
inputs may not carry the same module name — whether written with an
explicit `:- module` or taken from the same basename — and are rejected
(`YCHR-10004`). Header-less modules do not see each other's names. To
import one, give it a `:- module` header.

Names are qualified with their defining module; unqualified references
resolve through the module's imports. Data constructors and atoms are
qualified the same way: `palette:red`. If two imports export the same
name and arity, an unqualified use is rejected (`YCHR-20001`). Data
constructors are name-only, so for them the same name at any arity
clashes (`YCHR-20012`). Qualify it, or, when the clash is with the
prelude, rename yours.

Qualifying does not bypass imports: `m:name` is valid only if the
current module imports `m` and the import makes `name` visible.
Unimported module: `YCHR-20014` (`ModuleNotImported`). Unknown module:
`YCHR-20015` (`UnknownModule`). Imported module without that export:
`YCHR-20009` (`NotExportedByModule`). Imported module that exports it,
but whose import list leaves it out: `YCHR-20044`
(`ExcludedByImportList`).

Only references can be qualified. A definition head (a declaration, a
type or constructor head, a top-level equation) can't be `m:name`,
even with the module's own name: `YCHR-15029`
(`QualifiedDefinitionName`). Extension targets are references, so they
can be (see [Declaration placement](#declaration-placement)).

`:- use_module(library(M))` names a bundled library: `M` is resolved
from the standard library map, and an unknown name is rejected
(`YCHR-10001`). A bare `:- use_module(M)` names a *user module*
supplied to the compiler, or `prelude`. It is not looked up on any
search path. Any other name, including a bundled library or `host`,
is rejected (`YCHR-10005`). `:- use_module` directives
come before everything else in the file (`YCHR-20007`). The bundled
libraries `aggregates`, `chr`, `files`, `lists`, `maybe`, `meta`,
`pairs`, `search`, `state` and `strings`
([`libraries/`](../../libraries/)) need an explicit `library(...)`
import outside the REPL. The prelude is always imported, in full; an
import list on it is rejected (`YCHR-20019`). `host` and `prelude` are
reserved and cannot name a user module (`YCHR-16019`).

`chr` is an empty compatibility module: it declares and exports
nothing. It exists so that a Prolog module carrying
`:- use_module(library(chr)).` compiles unchanged, as long as the rest
of the module is Prolog-compatible.

Operators are declared with `op(Priority, Type, Name)` entries in an
export or import list. There is no `:- op` directive.

### Type and constructor exports

A user-defined type is declared with `:- chr_type`
([type-system.md](type-system.md)):

```prolog
:- chr_type col ---> red ; green ; blue.
```

Export it with `type(Name/Arity)`, where *Arity* counts type
parameters, not constructors. That exports every constructor too;
`type(Name/Arity, [Con1, Con2, ...])` restricts which are visible:

```prolog
:- module(palette, [type(col/0)]).         % all constructors of col
:- module(palette, [type(col/0, [red])]).  % only `red`
:- module(palette, [type(col/0, [])]).     % type but no constructors
```

The same form in a `use_module` import list intersects with the
exporter's allowlist:

```prolog
:- use_module(palette, [type(col/0, [red])]).
```

A constructor named in either list but not declared on the type:
`YCHR-20008`. On the import side, a constructor declared on the type
but excluded by the exporter's allowlist: `YCHR-20011` ("declared but
not visible", distinct from "unknown"). A qualified reference
`palette:green` to a constructor outside `palette`'s allowlist:
`YCHR-20010`; to one `palette` exports but your import list leaves
out: `YCHR-20044`. Bare and qualified syntax see the same view of the
module.

### Opaque types

`:- opaque_type` declares a nominal type with no data constructors,
introduced and eliminated only by the functions declared over it
([type-system.md](type-system.md#opaque-types)). Opaque types share
the type namespace with algebraic types and use the same
`type(Name/Arity)` export/import form. Naming a constructor in the
allowlist form is `YCHR-20008`.

### Macro exports

A macro ([macros.md](macros.md)) is a module-level name, like a
constraint or a function, exported and imported with
`macro(Name/Arity)`:

```prolog
:- module(shapes, [macro(count/2)]).
:- use_module(shapes, [macro(count/2)]).
```

A module with no export list exports every macro it defines, same as
for constraints and functions.

## Constraints

The arity-only form is standard CHR:

```prolog
:- chr_constraint leq/2.
```

With the type checker, the declaration may carry argument types; the
arity is then the number of positions:

```prolog
:- chr_constraint leq(int, int).
:- chr_constraint sorted(list(T)) requiring lt(T, T) -> bool.
```

`requiring` attaches *bounds*: function signatures that must be in
scope at the concrete instantiation of a type variable
([type-system.md](type-system.md)). A constraint may not share name
and arity with a function-like declaration in the same module
(`YCHR-16016`).

## Constraint use

`:- constraint_use Tag(Name/Arity), ...` declares which rule-head
position(s) a constraint's occurrences may appear in — see
[kept and removed](type-system.md#constraint-use-checking) for what
those positions mean:

```prolog
:- constraint_use fact(log/2), event(click/1), tell_only(alt/1).
```

| Tag | Allowed occurrences | Typical use |
|---|---|---|
| `any` (default) | kept, removed, or none | ordinary constraints; writing it is only documentation |
| `fact` | kept only | an accumulated or derived fact, never retracted by a rule |
| `event` | removed only | a one-shot signal, consumed exactly once |
| `tell_only` | none at all | told but never matched, e.g. a search driver's internal constraint |

Each entry names a constraint declared `:- chr_constraint` in the
*same* module: `:- constraint_use` does not reach across modules the
way `:- extend_function` does, so there is exactly one declaration
site per constraint. A `Name/Arity` not declared in the module is
`ConstraintUseUnknownConstraint`, `YCHR-16025`; naming one constraint
more than once — under the same tag or different tags — is
`ConstraintUseConflictingDeclaration`, `YCHR-16026`. A constraint with
no `:- constraint_use` entry defaults to `any`.

The directive only records the policy. Checking rule heads against it
is a type-checking feature, specified in
[type-system.md](type-system.md#constraint-use-checking).

## Functions

A function is declared with `:- function` and defined by Erlang-style
`->` equations, tried top-to-bottom:

```prolog
:- function member/2.

member(_, [])     -> false.
member(X, [X|_])  -> true.
member(X, [_|Xs]) -> member(X, Xs).
```

Equation patterns match exactly like rule heads (the same
head-normal-form machinery): repeated variables become equality
guards, literal and compound patterns become match-and-extract steps.
`0` matches only the integer 0; `[X | Xs]` only a non-empty cons cell.

Equation guards follow `when`, as in Erlang, and have rule-guard ask
semantics: no binding, comma-separated booleans, any function in scope:

```prolog
:- function factorial/1.

factorial(0)            -> 1.
factorial(N) when N > 0 -> N * factorial(N - 1).
```

Guards are ordinary rule guards, not Erlang's restricted guard set.
`:- extend_function` and `:- extend_class` equations use `when` too.

`when` is a built-in `xfy` operator at priority 1105: looser than `,`
and `;`, tighter than `->`. Outside an equation head it is just an
operator: `when(A, B)` and a bare `when` atom still work, and the
printer writes the atom as `'when'`. The one exception is an equation
head: `when(A, B) -> ...` is the same term as `A when B -> ...`, so a
function `when/2` cannot be defined (likewise `'|'/2`).

Rule guards keep `|` (`H <=> G | B`). The old equation syntax,
`f(X) | X > 0 -> ...`, is `BarInFunctionGuard`, YCHR-15031, with a hint
to use `when`.

Functions are callable in every evaluating position
([Tell-side evaluation](#tell-side-evaluation)). No matching equation
is a runtime error.

### Sequencing in function bodies

A body may be a comma-separated sequence. The last item is the result;
earlier items run strictly left-to-right, for effect or to bind:

```prolog
:- function factorial/1.

factorial(0)            -> 1.
factorial(N) when N > 0 ->
    host:print(N),
    Prev is factorial(N - 1),
    N * Prev.
```

A non-final item must be one of:

- `X is E`. The LHS must be a variable (function bodies have no
  unification); otherwise `NonVariableIsInFunctionBody`, YCHR-30004.
- A host call `host:f(args)`; the result is discarded.
- A function call `f(args)` or `'$call'(F, args)`; the result is
  discarded.

Anything else — `=`, a CHR tell, `true`, a bare `(A, B)` — is
`NonPreludeFunctionBodyItem`, YCHR-30003, with a hint at the item. A
single-expression body is the degenerate case.

A top-level comma is always a sequencer, in functor form `','(A, B)`
too. To return a `,/2` value, quote it: `f() -> quote(','(foo, bar)).`

An `is` binding may shadow a parameter or an earlier binding. The RHS
sees the old value; later items and the result see the new one. This
is lexical shadowing, not unification, so `f(X) -> X is X + 1, X.` is
well-typed even when `X` and `X + 1` differ in type.

Lambdas accept the same form:

```prolog
make_doubler() -> fun(X) -> Y is X + 1, Y * 2 end.
```

### `:- function` vs `:- class`

`:- function` takes one typed signature; more is YCHR-16011. `:- class`
overloads a name across several signatures; the equations still form
one top-to-bottom set. `:- open_function` / `:- open_class` are the
cross-module counterparts. `requiring` is allowed on `:- function`,
`:- open_function` and `:- chr_constraint`, never on a class form
(YCHR-15005). A one-signature `:- class` checks like the matching
`:- function`. Overloading rules:
[type-system.md](type-system.md#signature-overloading).

### Refinement predicates

A closed `:- function` with the signature `name(any) -> bool` may
carry a `refining` clause naming the type a successful call proves of
its argument, as in `:- function is_list(any) -> bool refining
list(A)`. A guard calling it on a bare variable then types that
variable. The clause is an axiom the checker trusts. On any other
function-like declaration it is YCHR-16021, on a `:- chr_constraint`
YCHR-15020, and combining it with `requiring` does not parse.
Rules and rationale:
[type-system.md](type-system.md#refinement-predicates).

### Declaration placement

All declarations of one name live in one module, and the declaration
group plus its equations form a contiguous block of module items.
Split declarations: `DiscontiguousFunctionDecls`, YCHR-15004.
Equations interleaved with unrelated items: `DiscontiguousEquations`,
YCHR-15001. To extend across modules, use `:- open_function` /
`:- open_class` with `:- extend_function` / `:- extend_class` /
`:- extend_class_type`. The target can be qualified:

```prolog
:- extend_class_type oc:sz(string) -> int.
:- extend_class oc:sz(_) -> 0.
```

Extending a closed declaration is YCHR-16005; the wrong kind,
YCHR-16013/16014/16015; something that is not a function at all (a
constraint, a qualified constructor, a `host:` call), YCHR-16027; a
free-floating equation outside the declaring module, YCHR-16006.

### Inlining

`:- inline name/arity, ...` marks a function declared in the same
module as a candidate for substituting its body directly at a call
site, in place of an ordinary call:

```prolog
:- function inc/1.
:- inline inc/1.
inc(X) -> X + 1.
```

Only a function with exactly one equation, no guard (including one
synthesized from a non-variable parameter pattern — every parameter
must be a plain variable or `_`), and no statements before its result
is eligible; declaring `:- inline` on anything else is a compile
error (YCHR-30007/30008/30009, one per violation). The function must
also be local (`InlineUnknownFunction`, YCHR-16023) and closed, not
`:- open_function` / `:- open_class` (`InlineOpenFunction`,
YCHR-16024) — `:- class` is fine, since overloading is type-level
only and there is one runtime equation set. Two or more `:- inline`
functions calling each other, directly or transitively, is
`InlineCycle`, YCHR-30010: a function with no finite inlined form.
A function is named by name and arity, so `f/1` calling `f/2` is not
a cycle.

At a given call, the substitution happens only when it cannot change
what gets evaluated, when, or how often: an argument that is a
variable, a literal, `_`, or a nullary constructor may always be
substituted, but anything else (another call, a host call, `'$call'`,
or a non-nullary constructor) only when its parameter is used exactly
once, not inside `quote/1`, and — together with every other such
argument — in the same left-to-right order the call wrote them in.
Otherwise that one call site keeps calling the function; this is
silent, not a diagnostic, and it is what makes `:- inline` safe to
write on a function even when some of its callers cannot benefit.
`=` and `quote/1` do not evaluate their operands, so an inline call
there is left as is.
The function's own procedure is always compiled too, since `fun
name/arity`, `'$call'`, and `is`'s evaluables table still need it.

An inlined call has no procedure call of its own, so it also has no
call-stack frame: an error inside it is attributed to the caller's
frame, and it never appears as its own frame in a trace. That is the
cost of the hint.

The prelude marks its arithmetic and comparison functions (`+ - * /
div mod rem < > >= =< == \==`) and its type tests (`var`, `nonvar`,
`integer`, `float`, `atom`, `boolean`, `string`, `ground`) this way,
and `call/2` … `call/11`, so a `call(F, X)` in a higher-order function
like `maplist` compiles to a direct `'$call'(F, X)`.

## Expression forms

Every expression position parses the same terms; what a term *means* is
decided at resolution (see [Tell-side evaluation](#tell-side-evaluation)).

| Form | Meaning |
|---|---|
| `42`, `-3`, `3.14`, `"text"`, `foo`, `'a-b'` | Literals. |
| `X`, `_Tail`, `_` | Variable; `_` is the anonymous variable. |
| `f(A, B)` | Function call, constructor, or tell, depending on what `f` resolves to. |
| `[a, b]`, `[H \| T]`, `[]` | Lists. |
| `M:name`, `M:name(A)` | Module-qualified reference. |
| `host:name(A)` | [Host call](#host-calls). |
| `quote(E)` | `E` as data, unevaluated ([`quote/1`](#the-quote1-quoting-form)). |
| `fun(X, Y) -> Body end` | Lambda; parameters are variables or wildcards. |
| `fun name/arity` | Function reference. |
| `type(name/arity)` | [Type reference](#type-references): the type's name as a value. |
| `'$call'(F, A1, …, An)` | Wired-in dynamic call, 1–10 applied arguments (the callable does not count); prefer the prelude's `call/N`. |
| `tell(G, A1, …, Ak)` | [Dynamic tell](#dynamic-tells-telln), a goal only: tell `G` with `A1..Ak` appended. |
| `get_field(L, X)`, `set_field(L, X, V)`, `new_record(C, Fields)` | [Labelled fields](#labelled-fields). |
| `X is E`, `X = E`, `A == B`, `A \== B` | Evaluation, unification (tell), structural (ask) equality and disequality. |
| `A ; B` | [Disjunction](#disjunction-in-rule-bodies) in a rule body. |

## Tell-side evaluation

Many positions that standard CHR treats symbolically are evaluated. A
compound whose head names a declared function is a call and runs
there; one whose head names a data constructor is a value of that
constructor.

Evaluating positions:

- rule-body constraint arguments (tell-side): `c(1 + 2)` stores `c(3)`;
- top-level goals;
- function and constructor arguments inside the above;
- the right-hand side of `is`;
- rule guards and equation guards;
- equation right-hand sides.

Non-evaluating positions:

- operands of `=` ([The `=` operator](#the--operator));
- rule heads and equation patterns, which match on shape: `f(g(X))`
  matches a compound with a compound argument whatever `g` resolves to;
- inside `quote(...)`.

A variable in an evaluating position must be bound by the rule head or
the equation's parameters (`YCHR-40002`);
`test/golden/soft_guard_hard_positions` enumerates the positions.

An anonymous `_` is a fresh logical variable outside a rule head or
equation pattern, distinct per occurrence: `c(_)` is `c(V)` for a fresh
`V`, and a constraint told with one observes it, so binding `V` later
reactivates the constraint (see
[Interaction with reactivation](#interaction-with-reactivation-and-the-propagation-history)).
This holds whether the `_` was written in a rule body, in a goal
argument, or reached through `read_term_from_string/1`. In a head or
equation pattern the same spelling is the wildcard: it matches anything
and binds nothing.

```prolog
:- chr_constraint store/1, ask/1.
store(X), ask(R) <=> R = X.
```

`store(1 + 2), ask(R)` stores `store(3)`, then binds `R = 3`.
`store(member(1, [0, 1, 2]))` stores `store(true)`.

### Constructor and function names must not collide

A compound's head decides between call and constructor, so a name may
not mean both:

- A data constructor and a function of the same name in **one module**:
  `ConstructorFunctionCollision`, `YCHR-16020`. Both spell `mod:name`.
- An **unqualified** reference to a name that is a constructor in one
  import and a function in another: `ConstructorFunctionAmbiguity`,
  `YCHR-20020`.

Arity is not compared: constructors are name-only in the type system,
so constructor `foo/0` clashes with function `foo/1`. The prelude is
imported in full, so no constructor may be used bare under a prelude
function name (`var`, `float`, `string`, `atom`, `not`, …); the prelude
import cannot be narrowed (`YCHR-20019`), so rename the constructor.

Across modules, qualifying names exactly one thing:

```prolog
:- use_module(node).   % declares the constructor leaf/1
:- use_module(grow).   % declares the function    leaf/1

build(N, R) <=> show(node:leaf(grow:leaf(N)), R).
```

`fun name/arity` always names the function, and `quote(...)` contents
are opaque data, so neither is affected. A constraint may share a name
with a constructor: a compound is never read as a constraint call.

### The `quote/1` quoting form

`quote(...)` passes a term unevaluated:

```prolog
store(quote(plus(2, 3)))   % stored as store(plus(2, 3))
```

`quote` is reserved: `:- function quote/1.` and
`:- chr_constraint quote/1.` are rejected. The form is allowed in every
evaluating position and nests; its contents parse as a surface term,
and unbound logical variables inside become part of the value.

In a *tell* argument a quoted subtree may introduce a variable the rule
has not bound, exactly like an `=` operand:

```prolog
h(X) <=> store(quote(pair(X, Y))).   % Y is a fresh logical variable
```

Elsewhere — an `is` right-hand side, a function argument, a guard — an
unbound name is still `YCHR-40002`. In heads and equation patterns
`quote(X)` is an ordinary compound.

Quoted contents skip module-visibility checks: qualified atoms inside
are not validated against any allowlist or namespace, which is the
supported way to build synthetic qualified atoms with no exported
declaration. They are still data, though: an atom *applied to
arguments* inside `quote` that names a constructor is that constructor,
and the type checker checks its arity. A bare atom is a name, not an
application — that is how a functor is written — so `quote(box / 1)`
and `quote(type(box / 1))` build the data they say even when a
constructor is called `box`. The `type(name/arity)` of
[§Type references](#type-references) names the type outside a quote;
inside one it is a plain compound, so `quote(type(box / 1))` is data,
not a type reference.
Outside `quote(...)`, `M:n` must resolve to a visible function,
constraint or data constructor of `M` (§Type and constructor exports).

### Type references

`type(name/arity)` is the name of a type, as a value:

```prolog
:- chr_type box(T) ---> box(T).

go(R) <=> R = type(box/1).
```

The name may be qualified (`type(aggregates:aggregator/3)`) and follows
the usual visibility rules for type names. The built-in types `int`,
`float`, `string`, `any` and `type_name` can be named too
(`type(int/0)`). An unknown or invisible type, or a wrong arity, is
`YCHR-20046`; an operand that is not `name/arity` is `YCHR-20047`.

The value has type `type_name` and prints as the reference that made
it, `type(m:box / 1)`. At runtime it is an atom with a reserved spelling,
`__type__1__m__box`, which is also how the type checker names types
internally. No constructor or source atom can be spelled that way
(`__` is rejected in source atoms), so a type name is never equal to a
constructor value, even when the two share a name (`box` above).

It is a value form, like `fun name/arity`: it is read as one in
evaluating positions, in `=` operands and on the left of `is`. Inside
`quote(...)` it is a plain compound. In a head or equation pattern it
would be data that never matches a type name, so it is `YCHR-20049`
there; compare in a guard instead: `f(N) when N == type(int/0) -> …`.

`type/1` is reserved: a constraint, function, goal macro or data
constructor `type/1` is `YCHR-20048`. Other arities of `type` are fine.

### Tell-time evaluation errors

Evaluation is eager; there is no auto-suspension or symbolic fallback.
An unbound logical variable flows through user-defined function calls
as an ordinary value, but the moment something demands a concrete
value (typically a host operation such as arithmetic or comparison)
evaluation fails — `YCHR-60001` on the Haskell interpreter. Use
`quote(...)` to keep an expression symbolic.

Failures come in two kinds:

- an **instantiation failure** — a value was demanded of a variable
  that is still unbound, so no verdict was possible;
- a **general failure** — everything else: a definite mismatch, a type
  error, division by zero, an arity mismatch.

Equation selection is such a demand and reports the two separately: a
pattern test that meets an unbound variable at the position it
inspects raises "argument *K* of `M:f/N` is not sufficiently
instantiated to select an equation" (instantiation); a fully
instantiated argument no equation covers raises "no matching equation
in `M:f/N`" (general). `'$call'` does the same for an unbound closure
operand. A user-written equation guard decided on values in hand is a
definite mismatch: `pos(N) | N > 0` on `pos(0)` fails generally and
dispatch moves to the next equation.

Dispatch stops at the first failing test, so the argument named is the
first that blocked, not necessarily the only one that would have.

Outside a rule guard both kinds are hard errors; only the diagnosis
differs. Inside one, an instantiation failure is caught — next section.

### Soft guard failure

A **rule guard** — the conjunction between `|` and the body of a
simplification, propagation or simpagation rule — is evaluated with
instantiation failures caught. Such a failure makes the guard
**false**: the rule does not fire for that combination of constraints,
nothing is reported, and solving continues. When the missing variable
is bound later, constraint reactivation retries the occurrence with a
value in hand.

```prolog
:- chr_constraint c(int), mk(int), out(int), later(int).

m @ mk(_)    <=> c(E), later(E).   % c is stored while E is unbound
l @ later(E) <=> E = 1.
r @ c(N)     <=> N > 0 | out(N).   % N unbound at the first activation
```

`r` is tried while `N` is free: `>` raises an instantiation failure,
the guard is false, `c(E)` stays stored. `l` binds `E`, which
reactivates `c`; `r` is retried with `N = 1` and tells `out(1)`.

This holds for every rule guard. There is no opt-in or opt-out syntax.

#### The demand-driven principle

An instantiation failure is raised only when a computation demands the
value of an unbound variable, never from an unbound variable merely
being present in an argument list. A variable that is only carried
does not delay:

- a *pass-through* argument (`id(X) -> X.`);
- an *ignored* argument (`fst(pair(A, _)) -> A.` on `pair(1, U)`, `U`
  unbound);
- data construction (`quote(...)`, constructor application, `=`);
- primitives total on unbound values — `==`, `\==`, `unifiable`,
  `unifiable_with_occurs_check`, the type
  predicates (`var`, `nonvar`, `ground`, `integer`, `atom`, …),
  `term_variables`, `copy_term`.

A demand point is one of:

| Demand point | Example |
|---|---|
| Function-equation dispatch inspecting an unbound argument position | `length([1\|T])` with `T` unbound |
| `'$call'` on an unbound closure operand | `'$call'(F, 1)` with `F` unbound |
| A strict host primitive reaching its failure path with an unbound argument | `N > 0`, `X + 1`, `string_length(S)` |
| A host function whose marshalling reports `UnboundValue` | `host:f(X)` with `X` unbound |
| A rule guard that evaluates to an unbound variable | `c(B) <=> B \| body.` with `B` unbound |

The host primitives below are strict scalar operations with no ignored
arguments, so for them "an unbound argument on the failure path" means
"the value was demanded":

| Primitives | On an unbound argument |
|---|---|
| `+`, `-`, `*` | instantiation failure |
| `div`, `mod`, `rem` | instantiation failure |
| `/` | instantiation failure |
| `<`, `>`, `=<`, `>=` | instantiation failure |
| `int_to_float`, `float_to_int` | instantiation failure |
| `string_to_int`, `string_to_float` | instantiation failure |
| `string_concat`, `string_length`, `string_split`, `string_upper`, `string_lower` | instantiation failure |
| `read_file`, `write_file` | instantiation failure |
| `write`, `writeln`, `panic` | instantiation failure |
| `compound_to_list`, `list_to_compound` | instantiation failure |
| `name_base` | instantiation failure |
| `read_term_from_string` | instantiation failure |
| `==`, `\==`, `unifiable`, `unifiable_with_occurs_check` | answers normally (never raises) |
| `var`, `nonvar`, `ground`, `integer`, `float`, `atom`, `boolean`, `string` | answers normally (never raises) |
| `term_variables`, `copy_term` | answers normally (never raises) |

**Precedence.** Under-instantiated *and* ill-typed — `X + "foo"` with
`X` unbound — the instantiation diagnosis wins. In a rule guard the
rule delays; once `X` is bound, the type error is a hard general
failure.

**Unbound guard result.** A guard demands a boolean, so a guard whose
value is an unbound variable is an instantiation failure and delays:

```prolog
r @ c(B) <=> B | out(1).      % B unbound: delays; B bound to true: fires
```

A guard that evaluates to a *bound* non-boolean is a general failure
and stays a hard error ("guard did not evaluate to a boolean").

#### The catch boundary

The catch sits at exactly one point: the rule-guard residual of a rule
occurrence. It is not a general handler.

- **Not inside function bodies.** There, an instantiation failure from
  an equation guard or a nested call propagates out at once; later
  equations are not tried. Dispatch is monotonic: a definite mismatch
  moves to the next equation, a cannot-decide aborts the call. The
  failure reaches whatever demanded the function's value; if that was
  a rule guard, it is caught there.
- The boundary is the whole guard, so a failure deep inside a
  recursive call is caught like one at the top level. `length/1` is in
  `library(lists)`, so with `:- use_module(library(lists)).`
  `r @ c(L) <=> length(L) > 0 | body.` on the partial list `[1|T]`
  delays even though `length`'s recursive dispatch raised it.
- `is` expressions, rule bodies and top-level goals are not guard
  positions. An instantiation failure there is a hard `YCHR-60001`.
- `run_chr_session/1` keeps its own boundary: it runs an isolated
  sub-session and reports *any* failure as `false`, rolling the
  sub-session back as it does.

A guard never tells. `=`, constraint additions and the other body forms
are not guard syntax, and a function called from a guard cannot tell
either, so abandoning a half-evaluated guard leaves the store, the
propagation history and the reactivation queue as it found them. That
is what makes the catch sound.

The one thing that outlives a guard is a host function that binds a
variable it was handed — the search entry points (`solve/1`,
`run_chr_session/1`, …) do this with the goal's variables, their
result channel. Those bindings persist, but equally when the guard
evaluates to false, so this is a property of effectful host calls in
guards, not of the delaying. If it matters, keep effectful host calls
in rule bodies, where they run once and only when the rule fires.

#### Interaction with reactivation and the propagation history

A retry is possible because:

- the propagation history is consulted *after* the guard, so a delayed
  guard leaves no history entry to block a later firing;
- the active constraint is killed only inside the fire block, so a
  delayed rule leaves it stored and observing its variables.

A stored constraint with occurrences to run observes every unbound
variable reachable from its arguments, including variables nested
inside compound terms; binding one pushes the constraint onto the
reactivation queue and its occurrences run again.

#### Non-guarantees

Soft guard failure delays a rule; it is not coroutining.

- **No retry without an observer.** Some *stored* constraint must
  observe the missing variable. A guard that delays on a variable
  reachable only from, say, a global or a value built inside the guard
  is never retried.
- **Passive occurrences are not retried.** Occurrences the compiler
  proved can never fire are not generated, and reactivation runs only
  generated ones.
- **No failure is reported.** A rule that delays for ever looks like a
  rule whose guard was false. A query with fewer bindings than
  expected: suspect an unbound variable at a guard.
- **A delayed rule is not fair.** The retry happens on the next
  activation, in ordinary ωr order; there is no wake-up queue or
  priority.

## Disjunction in rule bodies

`;` separates two alternative body conjunctions: infix, priority 1100,
`xfy`, looser than `,`:

```prolog
h(X) <=> p(X), (b(X) ; c(Y), d(X, Y)), q(X).
```

The module must import `library(search)` (`YCHR-20021`). `;` is a
rule-body form only: in a guard, an `is` right-hand side or a function
body it is `YCHR-20022`; at the top level of a query, `YCHR-30006`.
Semantics — choice points, lifting, shared variables, `quote/1` — are in
[search.md](search.md#disjunction-).

## Dynamic tells: `tell/N`

`tell(G, A1, ..., Ak)` tells the constraint `G` names, with `A1..Ak`
appended to `G`'s own arguments — the CHR counterpart of Prolog's
`call/N`. `G` is an atom or a compound; `tell(c(X), Y)` and `tell(c, X, Y)`
both tell `c(X, Y)`. `tell` takes one to ten arguments; a bare `tell`
or one with more is `YCHR-20030`.

```prolog
:- module(tasks, [run/2, step/1, done/1]).

:- chr_constraint run/2, step/1, done/1.

% Tell each goal of a list, appending the same argument to every one.
% The prelude's `tell_list/2` already does this; `run/2` spells it out.
run([], _) <=> true.
run([G | Gs], X) <=> tell(G, X), run(Gs, X).

step(X) <=> host:print(step(X)).
done(X) <=> host:print(done(X)).
```

```
ychr> run([quote(step), quote(done)], 1).
step(1)
done(1)
ychr> run([quote(nope)], 1).
=== runtime error ===
tasks.chr:8:1: YCHR-60001
<<rule __rule_25>>
CHR runtime error: tell: no constraint nope/1 is visible in module tasks
run([G | Gs], X)
```

`tell` is a goal: it may appear in a rule body, a disjunction branch or
a query. In a guard, an `is` right-hand side, or a function or lambda
body it is `YCHR-20029`; inside `quote/1` and in head and equation
arguments, `tell(...)` is ordinary data. The name is reserved, so
declaring a constraint or function `tell` is `YCHR-16003`.

`G` is an evaluated expression, like any constraint argument. When it
is written as a literal compound or atom, the tell is resolved at
compile time: `tell(c(X), Y)` *is* the goal `c(X, Y)`, type-checked as
one, and an unknown name is the usual `YCHR-20002`. A literal body
control form — `(A, B)`, `(A ; B)`, `true`, `=`, `is`, another `tell` —
is not a constraint and is `YCHR-20031`; write the goal directly.
Otherwise the term is resolved when the tell runs. That covers a
variable, `quote(...)`, a host call, and a compound whose head names a
function at *any* arity, which is called to compute the goal.

- The name is resolved in the module the rule was written in, by the
  same rules as a goal written there: its own constraints and those its
  imports make visible, unqualified when exactly one constraint or
  function matches the name and total arity, `M:name` otherwise. A
  query resolves against every module's exports. The prelude's own rules
  are the one exception, because they are handed goals named by their
  caller; see [`tell_list/N`](#telling-a-list-tell_listn).
- An unbound `G` is an instantiation error. Any other value that does
  not name a visible constraint — a number, a string, a list, an
  unexported or ambiguous name, the wrong arity — is a runtime error
  (`YCHR-60001`).
- The appended arguments are constraint arguments, so a variable that
  first appears there, or inside a quoted `G`, is a fresh logical
  variable the told constraint can bind:
  `tell(G, R), S is R * 2` reads `R` back.
- A macro is expanded at compile time, so only a literal `G` can name
  one.

### Telling a list: `tell_list/N`

The prelude declares `tell_list/1` through `tell_list/10` for the common
"tell every goal of a list" shape — the CHR counterpart of a `maplist`
over `call/N`:

```prolog
run(Gs, X) <=> tell_list(Gs, X).
```

`tell_list/2` is that whole rule: it tells each goal of `Gs` the way the
hand-written `run/2` above does. `tell_list(Gs, A1, ..., Ak)` tells
`tell(G, A1, ..., Ak)` for each `G` of the list, in order:
`tell_list/1` appends nothing, and each wider arity appends its trailing
arguments to every goal. The wider arities exist so a list of goals can
share a fixed tuple of arguments; `tell_list/1` and `tell_list/2` are the
ones usually wanted.

- The goals are constraints of the *calling* program. A rule compiled
  into the prelude cannot name them itself, so a dynamic tell written
  there resolves a goal's bare name against the program's constraints as
  a whole. That is the one place a tell may name something the module it
  is written in cannot see.
- Because that resolution is program-wide, two constraints of the same
  bare name and arity in *different* modules make the name ambiguous for
  every `tell_list` call, even from a module that imports only one of
  them. The error names both candidates; rename one, or tell it
  qualified. A name a module keeps to itself is not in the table at all,
  so it stays private.
- A goal is an evaluated argument, so a symbolic one is written
  `quote(note)` or `quote(note(X))`. A bare `note` is data, and the
  renamer warns (`YCHR-20101`).
- Each element is told in turn, so the ordering rules of `tell/N` apply
  per element; an element that names no visible constraint is the same
  `YCHR-60001` a plain `tell` of it would be.

## The `=` operator

`=` is pure structural unification; neither operand evaluates. A
compound on either side is data, even when its head names a declared
function or host call. Every variable in either operand is a
unification slot; a name not yet in scope becomes a fresh logical
variable.

```prolog
test(R) <=> Y = 10, R = Y.                       % Y introduced by '='
test(R1, R2) <=> pair(X, Y) = pair(1, 2),        % X, Y introduced under ctor
                 R1 = X, R2 = Y.
test(R) <=> R = 1 + 1.                           % R bound to compound '+(1, 1)'
test(R) <=> R = double(YY).                      % R bound to compound 'double(YY)';
                                                 % YY allocated as a fresh var
```

Use [`is`](#the-is-operator) to evaluate. The same policy applies in
rule bodies and queries.

`=` has no occurs check: `X = f(X)` succeeds and builds a cyclic term.
Printing it, `copy_term` and later unifications over it may not
terminate. On failure `=` is an error (`YCHR-60001`), and outside a
search the bindings it made before the failing part stay.

### Testing unification first

`unifiable(X, Y)` and `unifiable_with_occurs_check(X, Y)` (both in the
prelude, both `(any, any) -> bool`) answer whether `X = Y` would
succeed. They bind nothing, wake nothing and never raise, on either
answer, so they work in guards, in `is` and in function bodies.

`unifiable_with_occurs_check` also says `false` when the only unifier
would be cyclic: `X` vs `f(X)`, `X` vs `[a | X]`, and `f(X, Y)` vs
`f(Y, g(X))` are all `false`. When it says `true`, an `X = Y` right
after it succeeds and builds no cycle. It is the check a
Hindley–Milner type checker wants:

```prolog
unify(A, B, Ctx) <=> unifiable_with_occurs_check(A, B) | A = B.
unify(A, B, Ctx) <=> type_error(Ctx, A, B).
```

A failed `unify` leaves both sides as they were. The guard binds
nothing, so the constraints watching `A` and `B` are woken by the body
`=`, not by the guard.

Its arguments must be acyclic. If a plain `=` already built a cycle,
the answer is unspecified and the call may not terminate, as with
`copy_term`. So once you use it, send every unification of those terms
through it (or use `=` only to bind a fresh variable).

## The `\==` operator

`\==` is ask-disequality: it is the boolean negation of `==`, so it is
true when its two arguments are not structurally identical after
dereferencing. It never binds, which makes it usable in a guard exactly
like `==`:

```prolog
nonzero(X) <=> X \== 0 | count(X).
```

`==` and `\==` are ordinary declared calls, so their arguments are
expressions and are evaluated first, as everywhere else (see
[Tell-side evaluation](#tell-side-evaluation)). `1 + 1 \== 2` is
therefore false — the left operand is the value `2` before the
comparison runs. That differs from Prolog, where it is true. A variable
bound to an unevaluated term is compared as the data it holds:
`T = 1 + 1, T \== 2` is true, since `T` holds the compound and not `2`.

Two distinct unbound variables are `==` neither way round — they are
`\==` — while `X \== X` is false. Being structural, `\==` is not a
unifiability test: `quote(p(X, 1)) \== quote(p(2, Y))` is true for
distinct `X` and `Y` even though the two terms unify, and there is no
`\=` operator; write `not(unifiable(X, Y))` for that. Like `==`, `\==`
answers normally on unbound operands rather than raising an
instantiation failure.

The operands share a type, `'\=='(A, A) -> bool`, exactly as `==`'s do,
so two different concrete types are a type error rather than a
disequality that happens to be true: `1 \== "a"` is `YCHR-60001`. Type
one side `any` (or compare at a type variable) to ask across types.

`\==` sits with the other comparisons at priority 700, `xfx`:
`X = a \== b` parses as `X = (a \== b)`. In a quoted atom the
backslash is escaped, so the operator's own spelling is `'\\=='`.

## The `is` operator

`is` accepts any expression on the RHS, including user-defined and
host function calls.

```ychr-repl
ychr> R is member(1, [0, 1, 2]).
R = true.
```

`is` and `=` sit at priority 750, `xfx` (Prolog: 700, shared with the
comparisons), so a comparison on the RHS needs no parentheses:

```ychr-repl
ychr> B is 1 < 2.
B = true.
```

The operator table is a built-in core (the directive keywords, `=`,
`is`, the rule operators, `when`, `requiring`, `refining`, …) plus the
prelude's `op/3` exports. `:list_operators` in the REPL prints it.

A REPL *query* is parsed with a wider table than a module: the union of
the built-in core and every loaded module's operator exports, not only
the modules a particular import list allows. An operator a library
declares is therefore usable in a query even when the query's module
imports the library without listing that operator — for example
`library(aggregates)`'s `?` and `\+`. Inside a module's source the
import list still decides.

An RHS that is a variable evaluates the term it is bound to, the same
way the equivalent expression written inline evaluates:

```ychr-repl
ychr> T = 1 + 1, R is T.
R = 2,
T = prelude:(1 + 1).
ychr> T = host:'+'(1, 1), R is T.
R = 2,
T = host:(1 + 1).
```

A compound whose functor names a declared function or a host call is
called, and its arguments are walked the same way. Every other compound
is a value: it is rebuilt as written, with its arguments walked. So a
constructor term is a value wherever it comes from — `R is pair(1, 2)`
and `T = pair(1, 2), R is T` both bind `pair(1, 2)` — and the parts of
a stored term that name a call are evaluated: `T = pair(1 + 1, 2), R is
T` binds `pair(2, 2)`.

Walking is not the same as writing the expression inline in one place:
an argument written as a variable is dereferenced there but not walked,
while a stored term's arguments are walked. `X = pair(1 + 1, 2),
R is copy_term(X)` copies `pair(prelude:(1 + 1), 2)`, whereas
`T = copy_term(pair(1 + 1, 2)), R is T` is `pair(2, 2)`. Build an
argument where you want it evaluated.

A nullary function written in a module is reached the same way. A
zero-arity compound is an atom at run time, but the atom keeps the
function's qualified name, so the walk calls it: `R is zero` and
`X = zero, R is X` both call `zero/0`, and `X = pair(zero, 1), R is X`
binds `pair(42, 1)`. The cost is that such an atom stops being
printable data: `X = zero` stores the atom, and `is` reads it as the
call.

Two names are exceptions. A nullary host call, because the host
registry is keyed by bare name while the stored atom carries a mangled
one: `X = host:'fail'(), R is X` binds `host:fail`. And an unqualified
name inside `quote(...)`, which keeps the bare spelling no function is
registered under, so `X = quote(zero), R is X` stays `quote(zero)`. A
*qualified* name inside `quote` keeps its mangled spelling, which is a
key, so `X = quote(m:zero), R is X` calls `m:zero`.

`quote(...)` keeps a subtree symbolic where it is written, but the
resulting value is an ordinary term: `=` keeps the `quote` compound, and
`is` on a variable bound to it walks the compound like any other data,
so `X = quote(1 + 1), R is X` binds `quote(2)`.

## Labelled fields

A constructor may name its arguments. Labels are a front-end
convenience: they are gone before type checking and compilation, which
only see positional arguments.

```prolog
:- module(points, [type(point/2), type(shape/0), get_x/1, set_x/2, origin/0]).

:- chr_type point(X, Y) ---> point(x :: X, y :: Y).
:- chr_type shape ---> circle(r :: float) ; rect(float, float).
```

- `Label :: Type` labels one argument. A label is an atom
  (`YCHR-15032` otherwise).
- A constructor labels all its arguments or none (`YCHR-15034`).
  `circle` is labelled, `rect` is not.
- Labels of one constructor are distinct (`YCHR-15033`). Other
  constructors, of the same type or not, may reuse a label.
- `::` anywhere else in a type is `YCHR-15035`. That includes the list
  cell `[T | list(T)]` and a constraint declaration.
- Positional construction and matching still work: `point(1, 2)`, and
  a head or equation pattern `point(A, B)`.

Three expression forms use labels:

| Form | Value |
|---|---|
| `get_field(L, X)` | The argument of `X` labelled `L`. |
| `set_field(L, X, V)` | A copy of `X` with that argument replaced by `V`. |
| `new_record(C, [L1 = E1, ..., Ln = En])` | The term `C(...)` with each `Ei` at label `Li`. |

```prolog
:- function get_x/1, set_x/2, origin/0.
get_x(P) -> get_field(x, P).
set_x(P, V) -> set_field(point::x, P, V).
origin -> new_record(point, [y = 0, x = 0]).
```

```
ychr> X is get_x(point(1, 2)).
X = 1.
ychr> X is set_x(point(1, 2), 9).
X = points:point(9, 2).
ychr> X is origin.
X = points:point(0, 0).
```

They are allowed where a value is evaluated: guards, `is` right-hand
sides, function bodies, arguments of a told constraint, queries. As a
goal, in a head or equation pattern, as an `=` operand or on the left
of `is` they are `YCHR-20060`: there is no matching by label, and
`X = new_record(...)` would not evaluate it, so write
`X is new_record(...)`. Inside `quote/1` they are plain data.

The label `L` is written literally, in one of three forms:

- `lab`: the one visible constructor with label `lab`. No such
  constructor is `YCHR-20052`; more than one is `YCHR-20053`, and the
  message lists them.
- `ctor::lab`: label `lab` of constructor `ctor`. `ctor` resolves like
  any constructor name. No visible constructor `ctor` with that label
  is `YCHR-20054`.
- `m:ctor::lab`: the same, with a module-qualified constructor.

A label is visible where its constructor is: exporting
`type(point/2, [])` hides `x` and `y` too. Like every name in a macro
body, a label is resolved where the macro is used, so a library macro
should write `m:ctor::lab`. A label that is not written
literally (a variable, a number, a call) is `YCHR-20055`.

`new_record`'s first argument is a constructor name, plain or
module-qualified. The second is a literal list of `Label = Expr`, with
plain labels of that constructor, in any order, each exactly once. No
label has a default. Errors: the list is not a literal list of
`Label = Expr` (`YCHR-20056`); the constructor is not visible or has no
labels (`YCHR-20057`); a label is missing, repeated or unknown
(`YCHR-20058`). `new_record` becomes the positional term, so the
arguments are evaluated in declaration order, not in the order written.

`get_field`, `set_field` and `new_record` are reserved at every arity,
like `tell`. The wrong arity is `YCHR-20059`; declaring one as a
constraint or function is `YCHR-16003`.

`get_field` and `set_field` become calls to two functions the compiler
writes for each labelled argument. For `x` above:

```prolog
'get_field(point__::x)'(point(A1, _)) -> A1.
'set_field(point__::x)'(point(_, A2), V) -> point(V, A2).
```

The names hold `__`, so no source can name them. If the type has other
constructors, each gets an equation that panics, so for `r`:

```prolog
'get_field(circle__::r)'(circle(A1)) -> A1.
'get_field(circle__::r)'(rect(_, _)) -> panic("get_field(circle::r): not a circle/1").
```

An unbound argument matches no equation, so a guard waits for it as it
would for a hand-written accessor
([Soft guard failure](#soft-guard-failure)). A value built by another
constructor is a runtime error:

```
ychr> X is get_field(r, rect(1.0, 2.0)).
=== runtime error ===
libraries/prelude.chr:314:1: YCHR-60001
<<function prelude:panic/1>>
get_field(circle::r): not a circle/1
panic(S) -> host:panic(S)

=== stack trace ===
points.chr:4:13: YCHR-60001
<<function points:get_field(circle__::r)/1>>
get_field(circle :: r, X)
```

The two functions are typed from the declaration: `get_field(x, P)`
checks as `point(X, Y) -> X`, and `set_field(x, P, V)` as
`(point(X, Y), X) -> point(X, Y)`. So `set_field` cannot change a
field's type.

## Runtime errors: `panic/1`

The prelude's `panic(string) -> any` aborts the run with a runtime
error (`YCHR-60001`) whose message is the string, verbatim, followed by
the usual stack trace. It returns no value, so it fits any position: a
rule body, a function equation's result, an `is` right-hand side. To
put a term in the message, render it with `library(meta)`'s
`write_term_to_string/1`.

```prolog
nonneg(X) when X >= 0 -> X.
nonneg(_) -> panic("nonneg: negative argument").
```

A panic is a general failure, not an instantiation failure, so a rule
guard does not soften it: a guard that panics aborts the run (see
[Soft guard failure](#soft-guard-failure)). The only thing that catches
it is `library(meta)`'s `run_chr_session/1`, which turns it into that
call's `false`, as it does any runtime error; the `library(search)`
entry points let it propagate.

## Lambdas and function references

Lambdas are Erlang-style, delimited by `end`, so one fits inside a
compound argument without parentheses:

```prolog
:- function apply/2.
apply(F, X) -> call(F, X).

result(R) <=> R is apply(fun(X) -> X + 1 end, 5).
```

Parameters are variables and wildcards only; no pattern matching. Use
a named function with several equations for that. A lambda needs at
least one parameter; use `:- function` for a no-arg helper.

Lambdas are first-class: passed as arguments, returned, called via the
prelude's `call/N`. Free variables are captured *by value* when the
lambda expression is evaluated, then passed as hidden parameters to a
lifted top-level function:

```prolog
:- function make_adder/1.
make_adder(N) -> fun(X) -> X + N end.
```

`fun name/arity` (`fun member/2`) makes a named function a first-class
value the same way. The name may be qualified, `fun lists:member/2`, and
then follows the usual rules for a qualified name. It must name a
function: `fun` on a constraint, a data constructor or a `host:` name is
`YCHR-20045`. A string read with `read_term_from_string/1` accepts the
same spellings and yields the same value (see
[Scheme backend portability](#scheme-backend-portability)).

### `call` and `'$call'`

The prelude's typed `call/N` family is the everyday way to invoke a
lambda or function reference:

```prolog
R is call(fun(X) -> X + 1 end, 5).
R is call(fun double/1, 10).
```

One wrapper covers each supported arity: `call/N` applies its first
argument to `N-1` further arguments, so the family spans `call/2`
(unary application) through `call/11` (ten arguments), with a
polymorphic signature per arity. For example, `call/4` is typed
`call(fun(A, B, C) -> D end, A, B, C) -> D`.

`call` is a thin wrapper over the wired-in primitive
`'$call'(F, A1, ..., An)`, which the renamer recognizes directly. The
`'$'` prefix is not a naming convention and `$` is not reserved for
other primitives. `'$call'` takes a callable and applies it to between
one and ten arguments; the callable does not count, so `'$call'(F)` has
no applied arguments and a bare `'$call'` has no callee at all. Both of
those, and eleven or more applied arguments, are `YCHR-16022`, raised
during resolution. The limit is a property of the surface language,
aligned with the `call/N` family above: that family is the supported
way to apply a callable, and every arity it covers is reachable through
it. Prefer `call/N` and reserve `'$call'` for the layer below the typed
wrapper.

`'$call'` also accepts the surface shape `fun name/arity` assembled at
run time — by `list_to_compound`, a host call, or unification — not only
the compiled reference a source `fun` produces. The name is resolved
against the program's functions at the call, with the same matching
rules as `read_term_from_string/1`, so

```prolog
F is list_to_compound([quote('fun'),
                       list_to_compound([quote('/'), quote('+'), 2])]),
R is call(F, 1, 1).                        % R = 2
```

A name that resolves to no function, or to several functions at that
arity, is not a callable and reports the ordinary `call: no matching
closure`.

## Strings: `library(strings)`

```prolog
:- use_module(library(strings)).

string_concat(string, string) -> string.
string_length(string) -> int.
string_split(string, string) -> list(string).   % string, separator
string_upper(string) -> string.
string_lower(string) -> string.
```

`string_length` counts characters, not bytes: `string_length("café")` is
4. `string_upper` and `string_lower` apply the host's case mapping:
`string_upper("café")` is `"CAFÉ"`, on both backends.

`string_split(S, Sep)` cuts `S` at every occurrence of `Sep`, in order.
Nothing is dropped: empty pieces stay, so `string_split("a,,b", ",")` is
`["a", "", "b"]`, a separator at either end gives an empty first or last
piece, and `string_split("", ",")` is `[""]`. `Sep` may be longer than one
character (`string_split("a::b", "::")` is `["a", "b"]`). An empty `Sep`
is a runtime error, `string_split: empty separator` — there is nothing to
cut on. Both backends split the same way.

Each of these is a thin wrapper over a host primitive, so they share the
demand behaviour of the others: an unbound argument is an instantiation
failure, a rule guard delays on it, and a wrong-typed one is a general
error.

## Numbers from strings

The prelude reads numbers back out of strings:

```prolog
string_to_int(string) -> int.
string_to_float(string) -> float.
```

The accepted text is exactly what a numeric literal spells, and nothing
else:

| Call | Result |
|---|---|
| `string_to_int("42")` | `42` |
| `string_to_int("-7")` | `-7` |
| `string_to_int("007")` | `7` |
| `string_to_float("3.7")` | `3.7` |
| `string_to_float("-0.0")` | `-0.0` |

So there is no surrounding whitespace, no leading `+`, no exponent
(`"1e5"` is not a number), and only ASCII digits count. `string_to_int`
wants an integer and `string_to_float` wants digits on both sides of
the `.`: `string_to_int("3.7")`, `string_to_float("42")` and
`string_to_float(".5")` all raise. Digits are arbitrary precision, as
in source: a 30-digit string is that integer.

Anything that is not a number is a runtime error (`YCHR-60001`) naming
the call and the text, e.g. `string_to_int: "abc" is not a number`. An
unbound argument is an instantiation failure like every other strict
primitive, so a rule guard delays on it. Both backends accept and
reject the same set.

## Files: `library(files)`

```prolog
:- use_module(library(files)).

read_file(string) -> string.            % whole file
write_file(string, string) -> any.      % path, contents
```

`read_file(Path)` returns the whole file as a string.
`write_file(Path, S)` creates the file, or truncates it, and writes
`S`; it returns the unit atom, like `write/1`. Both read and write
UTF-8, whatever the locale, and leave line endings and a BOM alone. A
relative path is relative to the process's working directory.

A failure — missing file, missing directory, no permission, or a file
that is not valid UTF-8 — is a runtime error (`YCHR-60001`) naming the
call and the path, e.g. `read_file: data.txt: No such file or
directory`. Both work the same on the Scheme backend. Only the reason
text can differ: the interpreter gives the OS's text (or, built with
MicroHs, a shorter category like `Does not exist`), while the Scheme
runtime knows "No such file or directory", "Permission denied",
"Read-only file system" and "Not valid UTF-8", and says "I/O error"
for the rest.

## Host calls

`host:` reaches into the host language:

```prolog
X + Y -> host:'+'(X, Y).
```

`host:` is a wired-in qualifier, not a module; the resolver dispatches
it to the host function the name denotes. Host calls are allowed in
every evaluating position: equation bodies, `is` right-hand sides,
guards, constraint arguments. A rule head is not one: a `host:` call
there is `YCHR-20050`. Arguments are evaluated before the call;
the result flows back as an ordinary value. `host` is reserved and
cannot name a user module (`YCHR-16019`).

The prelude, `library(strings)` and `library(files)` wrap the host
arithmetic, comparison, string and file operations, so most programs
never write `host:`.

## Scheme backend portability

`print/1`, `write_term_to_string/1`, `read_term_from_string/1` and
`name_base/1` work on both backends. `print/1` renders its argument
with the surface pretty-printer followed by a newline, and returns the
unit atom `()`. `write_term_to_string/1` returns that same surface
rendering as a string instead of printing it, so an unbound variable
becomes the text `"_"` rather than an error.
`read_term_from_string/1` parses its string argument as a term, using
the program's operator table — the same one the goal parser uses, so the
prelude's arithmetic and comparison operators and any operator a loaded
module declares are readable. Both backends do this: the Scheme compiler
emits the table into the generated library, the session carries it, and
the reader consults it. A session created without a compiled program
(the runtime's hand-built sessions) gets the built-in table only, the
same `builtinOps` the interpreter gives a hand-built session. An
operator that is neither built-in nor declared by a loaded module is a
syntax error on either backend.
An unbound argument is an instantiation error, so a guard that reads
one delays until it is bound.
`fun name/arity` in a read string is a first-class function reference,
exactly as the source spelling is: the reader resolves the name against
the program's functions and yields the same closure value a compiled
`fun name/arity` does, so `call/N` can apply it. An unqualified name
matches any loaded module's function of that base and arity — the view a
top-level goal has; a qualified `module:name` picks one exactly and is
also how to disambiguate. An unknown name, or one that two modules declare at the
same arity, raises a runtime error. A `fun` term that is not a reference
spelling — `fun X/1`, or a lambda's parameter list — stays an ordinary
term. The reader does not implement `quote/1`, so `fun` resolves inside
a `quote(...)` too. Both backends do this.
On both backends `_` becomes a fresh logical variable and a repeated
variable name is one shared variable, and a parse failure raises a
runtime error. Both binding printers keep their own fixed table
(the built-in operators plus the arithmetic and comparison ones), so a
user-declared operator prints as a compound (e.g. `'&&&'(a, b)`) even
though it is readable, while `1 + 1` prints infix on both. Both
backends render atoms the same way: an
identifier starting with a lowercase letter and otherwise made of
letters, digits and underscores prints unquoted, unless it is a
reserved word operator, and anything else is single-quoted with `''`
for an embedded quote and `\\`, `\n`, `\t` for a backslash, newline and
tab — the escapes the reader decodes — so `hello world` prints as
`'hello world'`, `is`
as `'is'`, and the unit atom as `'()'`. Flonums are the one rendering
exception, each backend using its host language's float format; the
divergence is recorded in `dev-docs/SCHEME_BACKEND_GAPS.md`. NaN and
the infinities print the same on both, in Scheme's spelling: `+nan.0`,
`+inf.0` and `(-inf.0)`. They have no source syntax and
`read_term_from_string` does not read them back.
Both backends implement `run_chr_session/1` and
all of `library(search)`.
