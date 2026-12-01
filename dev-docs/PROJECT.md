# CHR Compiler for Dynamically-Typed Procedural Languages

## Project Overview

This project implements a compiler for Constraint Handling Rules (CHR) that targets dynamically-typed procedural languages. The surface language is standard CHR with Prolog-compatible syntax. The compiler is implemented in Haskell and compiles CHR to an internal abstract VM. The abstract VM representation can then be compiled to JavaScript or Scheme, or interpreted directly in Haskell.

The compilation scheme follows Van Weert, Wuille, Schrijvers, and Demoen, "CHR for Imperative Host Languages" (K.U.Leuven), which describes a basic scheme based on the refined operational semantics (ωr) plus a catalogue of optimizations.


## Architecture

The system has three layers:

```
CHR source (Prolog-compatible syntax)
  │
  ▼
P-Expr Parser ──▶ Parser ──▶ Collect ──▶ Rename ──▶ Resolve ──▶ Desugar ──▶ TypeCheck (optional)
  │
  ▼
CHR-to-VM Compiler (Haskell)
  │
  ▼
Abstract VM Program
  │
  ┌──────────────┬──────────────┐
  ▼              ▼              ▼
  JavaScript     Scheme         Haskell
  backend        backend        interpreter
```

The `P-Expr Parser` is a generic, operator-table-driven Prolog term
parser (`YCHR.Internal.PExpr`); the `Parser` converts the flat p-expr terms it
produces into the surface AST. `Collect` resolves the library-import
closure and rewrites every import into a uniform `CollectedModule`
before renaming.

### Frontend

Parses standard CHR with Prolog-compatible syntax. Produces an internal representation of CHR handlers: constraint declarations, rule definitions (simplification, propagation, simpagation), with heads, guards, and bodies. Parsing is layered: a generic, operator-table-driven Prolog term parser (`YCHR.Internal.PExpr`) reads source text into flat, dot-terminated, source-annotated p-expr terms, and the CHR parser (`YCHR.Internal.Parser`) then converts each term into the surface AST. In between, `YCHR.Internal.DeclMacro` expands `:- macro_decls` uses on the terms, so conversion only sees the generated clauses. After parsing, the Collect phase (`YCHR.Internal.Collect`) resolves the transitive library-import closure, rejects a bare `use_module(M)` naming anything but a supplied module or `prelude` (YCHR-10005; a bundled library needs `use_module(library(M))`), and rewrites every import into a uniform `CollectedModule`, so everything downstream sees a single kind of import. The frontend pipeline then runs Rename → Resolve (module flattening + declaration-kind validation) → Desugar, with an optional static type-check stage on the desugared AST. `:- macro` definitions (compile-time term rewriting over goal positions; see [docs/reference/macros.md](../docs/reference/macros.md)) expand during Rename, at each of its goal positions, so Resolve onward sees only the expanded program.

The Resolve phase, in addition to flattening modules, also commits to a structurally typed expression representation. The surface AST uses a uniform `Term` for everything a compound can be — a data constructor application, a user function call, a dynamic dispatch (`'$call'`), a function reference (`fun foo/2`), a lambda, or a host call. `Resolve.termToExpr` translates each `Term` in expression position into a typed `YCHR.Internal.Resolved.Expr` (`VarExpr`, `IntExpr`, `CtorExpr`, `CallExpr`, `ApplyExpr`, `FunRefExpr`, `LambdaExpr`, `HostExpr`, …). The translator consults the program's function-name set exactly once, at this boundary; the call-vs-constructor decision is then a structural property of the AST. Desugar, Compile, and TypeCheck all dispatch on `Expr` constructors without re-checking any function-name set. `Term` itself stays as the value type for the surface, the DSL, pretty-printing, the runtime/value bridge, and head/equation patterns (which match on data shapes, not values).

Tell-side constraint arguments — in rule bodies (`D.BodyTell`) and top-level goals — are *evaluated* expressions, like other expression positions in the language (function args, constructor args, `is` RHS). A compound argument whose head names a declared function becomes a `CallExpr` and runs at tell time; an unqualified bare expression like `1 + 1` evaluates via the prelude's `+` function. Users who want to pass a symbolic compound term opt out via the existing `quote(...)` quoting form (`quote(plus(2, 3))` keeps the inner tree opaque). An argument expression that mentions a logical variable that is still unbound at tell time runtime-errors — there is no auto-suspension or symbolic fallback.

Goal arguments are also *renamed* before they are evaluated, whether the goal came from surface text or was built by the host (`YCHR.Convert`, `YCHR.DSL`). `Run.prepareGoalTerm` runs `Rename.renameQueryArgsWith` over them in `NoResolveEvaluated` mode (head-pattern naming, plus the evaluated-position checks YCHR-20040 and YCHR-20025), so a bare reference to a declared, exported data constructor is canonicalized to `Mod:name` and matches the compiled head patterns. `runProgramWithGoalDSL` is the choke point for the host-built path; `runGoalConstraint` is the variant for goals that have already been prepared. The renaming environment is built once per program and carried on `CompiledProgram.queryRenameEnv`.

`=` is the exception: it is *pure structural unification*, with neither operand evaluated. `X = 1 + 1` binds `X` to the symbolic compound `prelude:+(1, 1)`, not to `2`. Use `is` when you want arithmetic evaluation. The same policy applies in both rule bodies and queries (the compile path lowers `=`'s operands through `compileTerm . exprToTerm`, mirroring the query-side `exprToValue`).

### CHR-to-VM Compiler

Implemented in Haskell. Transforms CHR handlers into VM programs following the compilation scheme from the paper. This includes:

- Head Normal Form (HNF) transformation: all head arguments become distinct variables, implicit equalities become explicit guard conditions.
- Occurrence numbering: occurrences are numbered top-to-bottom, right-to-left as specified by ωr.
- Generation of procedures: `tell_c`, `activate_c`, `occurrence_c_j`, `reactivate_dispatch`.

Some optimizations are applied at this stage (see the Optimizations section).

### Backends

Each backend translates the abstract VM program to target language code. The generated code depends on a target-specific runtime library.

Separately from the backends, the compiler itself can be *hosted* in a browser: MicroHs and Emscripten build the interpreter and the whole front end to WebAssembly, which is what the web playground (`playground/`) runs. That generates no target code, so it is orthogonal to the JavaScript backend listed under "Work Remaining".

### Runtime Libraries

Each backend (JavaScript, Scheme, Haskell) ships a runtime that provides logical variables, compound terms, the constraint store, the propagation history, the reactivation queue, and recursion management (trampolining or explicit stacks where the host lacks TCO). Logical variables and compound terms are opaque to the VM: dedicated instructions (`NewVar`, `Unify`, `Equal`, `MakeTerm`, `MatchTerm`, `GetArg`) are implemented by the runtime using whatever representation is natural for the target language.


## Abstract VM Design

The VM is a small imperative language represented as a Haskell AST. It is the complete interface between the compiler and the runtime: the compiler never emits calls to runtime functions by name. The VM has three kinds of callable entities:

1. **VM instructions**: dedicated instructions for everything the runtime provides (constraint store operations, unification, term manipulation, etc.). Backends translate these to appropriate runtime calls.
2. **`CallExpr`**: calls to compiler-generated procedures (occurrence procedures, activate, tell, etc.).
3. **`HostCall`**: calls to host language functions (arithmetic, comparisons, user-written guard and body expressions).

### Program Structure

A VM program is a record bundling the list of named procedures with a little metadata: the number and source names of constraint types and rules (for store pre-allocation and runtime introspection), an *evaluables dispatch table* mapping a `(functor, arity)` key to the procedure name of the corresponding user-defined function (consulted by `EvalIs` when `is` walks a dereferenced compound term, and for the atom a zero-arity one collapses to), a *callables dispatch table* mapping a closure's `(functor, identity field, declared arity)` key to the procedure name of the function or lifted lambda it designates (consulted by `ApplyClosure` at every dynamic call), a *tellables dispatch table* mapping a `(calling module, goal functor, arity)` key to a constraint's `tell_c` procedure (consulted by `TellTerm`, and empty unless some module tells dynamically), plus a second, origin-less *unqualified tellables* table keyed by `(functor, arity)` alone (consulted only when the scoped lookup misses and the scope is the prelude, which is what lets the prelude's `tell_list/N` reach goals its own module cannot name), and the list of *inert* constraint types — those whose `activate_c` runs no occurrence procedure, because the type has no occurrences at all or only passive ones. A runtime may skip registering an inert constraint as an observer of the variables in its arguments, since reactivating it could do nothing; honoring the list changes no result, so a backend may ignore it; both runtimes honour it, since it is what keeps a deep search's rule-less choice points off every variable's observer list. Each procedure has a name, a parameter list, and a body consisting of a sequence of statements. The compiler generates the following kinds of procedures for each CHR handler:

- **`tell_c`**: Entry point for adding a constraint. Creates a suspension and calls `activate_c`. The suspension is *not* stored here: storage is postponed to the latest point that could observe the constraint (Late Storage, paper §5.3) — before a non-empty rule body that keeps the active constraint, or at the end of `activate_c` if it survives every occurrence. A constraint removed during its own activation is never stored at all.
- **`activate_c`**: Tries all occurrence procedures in order for a given constraint. Implements early drop (returns as soon as an occurrence signals the constraint was killed).
- **`occurrence_c_j`**: Handles the j-th occurrence of constraint c. Contains nested iterations over candidate partner constraints, guard checking, history checking, and rule firing (kill + body execution). Returns a boolean: `true` if the active constraint was dropped (early drop), `false` to continue with further occurrences.
- **`reactivate_dispatch`**: Dispatches reactivation by examining the constraint type of a suspension and calling the appropriate `activate_c`.

### Statements

| Statement | Description |
|-----------|-------------|
| `LetVal name valExpr` / `LetId name idExpr` | Bind a local variable to the result of a value or id expression. |
| `AssignVal name valExpr` / `AssignId name idExpr` | Mutate an existing value- or id-bound variable. |
| `If boolExpr thenStmts elseStmts` | Conditional execution. The condition is statically a `BoolExpr`. |
| `Foreach label cType suspVar conditions body` | Labeled loop over the constraint store. Iterates over all stored constraints of type `cType` satisfying the index conditions. Each condition (an `IndexCondition` with `argIndex` and `expectedValue`) requires that the argument at `argIndex` is `BEqual` to `expectedValue`. Binds the current suspension to `suspVar`. Index conditions use `BEqual` (ask) semantics. |
| `Continue label` / `Break label` | Resume the next iteration of, or exit, the named `Foreach`. Enables backjumping when a partner dies and early drop when the active constraint is killed. |
| `Return valExpr` | Return a value from the current procedure. |
| `ExprStmt valExpr` / `BoolExprStmt boolExpr` | Evaluate a value or boolean expression for its side effects, discarding the result. Used for procedure calls, host calls, and tell-side `BUnify` in statement position. |
| `Store idExpr` | Add a constraint suspension to the constraint store. Unless the constraint's type is inert (see Program Structure), this also registers the constraint as an observer of every unbound variable reachable from its arguments (recursing into compound terms) for reactivation. |
| `Kill idExpr` | Remove a constraint from the store, mark as not alive. |
| `AddHistory ruleName historyIds` | Record a rule firing in the propagation history. The operand is a `HistoryIds`: the matched constraint identifiers as a head-position-indexed tuple. Its constructor is private; `mkHistoryIds` takes position-tagged ids and establishes the order, so the same match keys to the same entry whichever occurrence is active. It is a tuple and not a set on purpose — for `leq(X,Y), leq(Y,Z) ==> leq(X,Z)` the matches `(c1,c2)` and `(c2,c1)` are distinct firings and both must happen. |
| `DrainReactivationQueue suspVar body` | Iterate over all constraints pending reactivation (populated by `BUnify`), binding each to `suspVar` and executing `body`. The body dispatches to the appropriate activate procedure. |
| `TellTerm module goal [valExpr]` | Tell a constraint chosen at run time — a dynamic `tell(G, A1, …)` written in `module`. The goal is dereferenced, `A1..` are appended to its own arguments, and the `(module, functor, arity)` key is resolved through the program's *tellables* table to a `tell_c` procedure. An unbound goal is an instantiation error; anything else that misses is a general error. |
| `PushFrame frame` | Push a runtime call-stack frame (source location + pretty-printed source). Emitted at rule fires and function entries; used for stack traces. |
| `TraceFire ruleId historyIds` | The rule with that id is firing on the constraints the listed id-expressions name. Only the interpreter's tracer reads it; it changes nothing, and a backend that does not trace leaves it out of the code it generates. Emitted for every rule, at the head of its firing block — inside the history check where the rule keeps one — so a simplification or simpagation reports its firing as a propagation rule does (which had its `AddHistory`). |
| `TraceGuard` | The rule's guard was rejected. Emitted in the else branch of the guard's `If`, and read by the tracer only, which tells a plain rejection from a soft failure on an unbound operand (a `BSoftGuard`). That `If` holds the user's guard and the aggregates; the head equalities HNF made sit in an `If` of their own around it, with no marker, so a head mismatch is not reported as a guard failure. |

### Expressions

VM expressions are split by the kind of value they produce: `ValExpr`
produces an ordinary `Value`, `IdExpr` produces a constraint
identifier, and `BoolExpr` produces a boolean. The split is enforced
by the type system; `BFromVal` is the explicit bridge from `ValExpr`
to `BoolExpr` for user-written value expressions used in boolean
position.

#### Value expressions (`ValExpr`)

| Expression | Description |
|------------|-------------|
| `Var name` | Reference to a value-bound variable. |
| `Lit literal` | Literal value (see Literals below). |
| `CallExpr name [callArg]` | Call a compiler-generated procedure, return result. |
| `HostCall name [valExpr]` | Call a host language function. |
| `EvalDeep valExpr` | Evaluate in deep-deref mode (variable references are dereferenced and the mode propagates). |
| `EvalIs valExpr` | The `is`-with-variable-RHS marker: evaluate in deep-deref mode, then walk the resulting value and evaluate any compound subterm whose `(functor, arity)` names a declared evaluable, and any atom that names one at arity 0 (a zero-arity compound is an atom at run time). Emitted only for `R is X` where the RHS is syntactically a variable. |
| `ApplyClosure valExpr [valExpr]` | Apply a first-class callable — the whole of `'$call'(F, A1, …)`. The closure is dereferenced, turned into a `CallableKey`, and resolved through the program's *callables* table; the procedure it maps to is called with the closure's captures followed by the arguments. An unbound closure is an instantiation error; anything else, including a closure applied at an arity it was not declared at, is a general "no matching closure" error. |
| `NewVar` | Create a fresh unbound logical variable. |
| `MakeTerm functor [valExpr]` | Construct a compound term. |
| `GetArg valExpr index` | Extract an argument from a compound term by 0-based index. |
| `FieldArg idExpr argIndex` | Extract a constraint argument from a suspension by index. |
| `FieldType idExpr` | Extract the constraint type tag from a suspension. |

#### Constraint-id expressions (`IdExpr`)

| Expression | Description |
|------------|-------------|
| `IdVar name` | Reference to an id-bound variable. |
| `CreateConstraint cType [valExpr]` | Create a constraint suspension (not yet stored). Returns a constraint identifier. |

#### Boolean expressions (`BoolExpr`)

| Expression | Description |
|------------|-------------|
| `BLit Bool` | Boolean literal. |
| `BNot boolExpr` | Logical negation. |
| `BAnd boolExpr boolExpr` / `BOr boolExpr boolExpr` | Logical conjunction / disjunction (short-circuiting). |
| `BMatchTerm valExpr functor arity` | Check if a value is a compound term with the given functor and arity. |
| `BEqual valExpr valExpr` | Check structural equality (ask semantics). No mutation. Uses Prolog `==`: two distinct unbound variables are not equal. |
| `BIdEqual idExpr idExpr` | Compare two constraint identifiers for equality. |
| `BAlive idExpr` | Check if a constraint is still alive. |
| `BIsConstraintType idExpr cType` | Check if a suspension has the given constraint type. Used for dispatch in reactivation. |
| `BNotInHistory ruleName historyIds` | Check that a rule has not fired with this combination of constraint identifiers. Same `HistoryIds` operand as `AddHistory`. |
| `BUnify valExpr valExpr` | Unify two terms (tell semantics). Returns success. May mutate variables. Pushes affected constraints onto the reactivation queue. |
| `BFromVal valExpr` | Bridge a value-producing expression into boolean position; runtime-checks that the wrapped `ValExpr` evaluates to `VBool`. Used at the early-drop check and for user expressions in guards. |
| `BEvalDeep boolExpr` | Evaluate in deep-deref mode (mirrors `EvalDeep` for booleans). |
| `BSoftGuard boolExpr` | Evaluate with *instantiation* errors caught: an unbound variable reaching a demand point yields `false` instead of aborting. Emitted around rule-occurrence guard residuals only. |

#### Call arguments (`CallArg`)

| Expression | Description |
|------------|-------------|
| `AVal valExpr` / `AId idExpr` | Procedure-call argument tagged by kind. |

### Fields

A constraint suspension is referred to by its constraint identifier (an `IdExpr`, typically an `IdVar`). Its fields are read with the value expressions `FieldArg` and `FieldType`, both of which take the suspension's `IdExpr`:

| Expression | Description |
|------------|-------------|
| `FieldArg idExpr argIndex` | A constraint argument by 0-based index. |
| `FieldType idExpr` | The constraint type (for reactivation dispatch). |

The constraint identifier itself is not a field — it is the `IdExpr` value already in hand. Internal fields such as `alive`, `stored`, and `activated` are managed by the runtime and accessed only through dedicated VM constructs (`BAlive`, `Store`, etc.).

### Literals

- `IntLit Integer` — integer literal (arbitrary precision; carried as `Integer` end to end so programs cannot silently overflow)
- `FloatLit Double` — floating-point literal
- `AtomLit Text` — atom (symbolic constant)
- `TextLit Text` — string literal
- `BoolLit Bool` — boolean literal

There is no wildcard literal. Source `_` is an anonymous logical
variable outside a rule head or equation pattern, so it lowers to
`NewVar`; in a head or equation pattern HNF consumes it before
compilation and no VM operand is emitted at all.


## Key Design Decisions

### Unification Semantics

Two operations are provided:

- **`Unify` (tell)**: Prolog `=` semantics. Binds variables, returns success/failure as a boolean. As a side effect, pushes affected constraints onto the reactivation queue.
- **`Equal` (ask)**: Prolog `==` semantics. Identity/structural equality with no mutation. Two distinct unbound variables return `false`. Used in guards.

The distinction matters because guards must not leave half-done bindings if they fail. Guards use `Equal`, bodies use `Unify`.

### Reactivation Model

Reactivation follows this flow:

1. When a constraint of a non-inert type is stored (`Store`), the runtime registers it as an observer of every unbound variable reachable from its arguments. This recurses into compound terms, so a variable nested inside an argument (e.g. the `X` in `pair(X, 1)` or `[X, X]`) is observed too — otherwise binding it later would silently fail to reactivate the constraint. An *inert* type is one whose `activate_c` runs no occurrence procedure, so its reactivation could do nothing; the program header lists them (see Program Structure).
2. When `Unify` binds a variable, the runtime pushes the constraints observing that variable onto a reactivation queue, skipping any that are already dead. Nothing removes an id from an observer list, so without that filter a variable would keep enqueueing every constraint that ever observed it. The drain checks liveness again, since a constraint can die between being enqueued and being reached. Binding also moves the variable's observers onto the unbound variables reachable in its new value (or merges the two lists, for a variable-to-variable binding), so after `X = g(A)` a later `A = 1` still wakes them.
3. The compiler generates code using `DrainReactivationQueue` to iterate over the queue and dispatch each constraint to its `activate_c` procedure via `reactivate_dispatch`.

This is the *Selective Constraint Reactivation* optimization (paper §5.3). The blanket `reactivate_all` procedure used for the modification problem (paper §5.1–5.2) is intentionally not generated.

### Recursion Optimizations Belong to Backends

The VM uses plain procedure calls (`CallExpr`) and does not include trampoline or explicit stack instructions. Each backend is responsible for preventing call stack overflow using the technique most appropriate for its target:

- JavaScript: trampolining
- Scheme: tail call optimization (in compliant implementations) or trampolining
- Haskell interpreter: native support for deep recursion, or explicit strategy

The Scheme backend implements early return with `call/cc`, but only where
a return is actually non-local. A procedure whose `Return`s can only
leave it from tail position compiles to a plain value-producing
expression; a procedure with a `Return` trapped inside a `Foreach` or
`DrainReactivationQueue` body keeps the `call/cc` escape. This matters
because `call/cc` captures the continuation on every call, so a
non-tail-recursive procedure wrapped unconditionally pays O(depth) per
call and O(depth²) overall (measured at ~20× on the `sum(2000)` example).
`Break` and `Continue` likewise emit a `call/cc` at the loop that owns
the label, and only when the loop body names it — the compiler emits
`Continue` for backjumping, and `Break` only where a `takemin`/`takemax`
firing finds its selected match again.

### Constraint Store Implementation

Indexing is delegated entirely to the runtime. The VM's `Foreach` specifies a constraint type and a set of argument conditions, and the runtime is responsible for finding matching constraints. This keeps the compiler simple and avoids baking indexing strategies into the VM.

The store is a map from constraint type to an append-only sequence of suspensions. A kill only clears `alive`, so the dead ones stay; when they outnumber the live ones, the next store of that type swaps in a new sequence with only the live ones (in order) and drops the type's index, which the same store refiles. That is O(1) per kill, and never happens during a search, which holds slots into the old sequence. Each suspension contains:

- `type`: the constraint type name
- `id`: a unique constraint identifier
- `args`: an array of argument values
- `alive`: a boolean flag
- `stored`: a boolean flag (Late Storage makes `Store` idempotent)

A `Foreach` whose conditions name a position the program indexes is answered from that index instead of a scan (`YCHR.Internal.Runtime.Index`); everything else — including a `Foreach` with no conditions, and a condition whose value is not fully ground — linearly scans the type's sequence, skipping dead entries and checking each condition with `Equal` semantics. The index is built from the program by `indexablePositions` (`YCHR.Internal.VM.Index`), which reads off exactly the `(constraint type, argument position)` pairs some `Foreach` condition refers to, so a program with no such conditions pays nothing. That set is carried on `CompiledProgram`/`SessionInput` as a lazily computed field, since the walk covers every procedure of the program — prelude included — and a session is created per goal.

A suspension is filed under a ground key only when the indexed argument was fully ground when it was stored; every other one goes into that position's non-ground fallback set, which every lookup for that position scans. The resulting candidate list is therefore a *superset* of the matches, in store order, and the per-candidate condition check remains the decision procedure — see "YCHR.Internal.Runtime.Index" for why that is the safe direction. The index is a persistent structure restored by the same search snapshot as the store it describes.

Indexing is on demand, so a store that is too small to profit pays nothing. A type is not indexed until its bucket reaches `indexThreshold`, at which point the existing bucket is filed in one pass; a lookup for a type that is not indexed yet is the scan it was before. Two fallbacks keep the index a win-or-neutral change: an unindexed type, and a candidate set that would not be smaller than the whole bucket. See `src/YCHR/Internal/Runtime/Store.hs` for the exact layout and iterator semantics.

The Scheme runtime implements the same optimization with the same interface and the same on-demand threshold (`scheme/ychr/store.sls`, with the keys built by `scheme/ychr/var.sls`). Its store is a vector of growable per-type vectors; the index is a per-type alist from argument position to a bucket map (ground key → growable vector of store slots) plus a non-ground fallback vector, both in ascending slot order, so a lookup hands them to the loop as they are and the loop merges the two in place, with no copy, built from information the compiler emits into the generated library (`%make-session`'s second argument, derived from `YCHR.Internal.VM.Index.indexablePositions`; its third is the program's operator table, which `read_term_from_string` parses with, and its fourth the program's constraint type names, which `print_store` and `write_store_to_list` label a stored constraint with). The search driver restores that index together with the store through the trail (`(ychr trail)`): both the index pointer installed when a type crosses the threshold and every entry filed while a search is active, so a branch never answers from slots a restored store no longer has. The generated `Foreach` picks a driver condition with the same two guards as the interpreter: a condition may only be evaluated eagerly at loop entry if it is total (`YCHR.Internal.VM.Index.nonRaising`, whose counterpart over the interpreter's slot AST lives in `YCHR.Internal.Runtime.Interpreter`), and only for a position the store is currently indexing.

When several conditions pass both guards and have ground keys, both runtimes drive the loop from the one with the fewest candidates (key bucket plus fallback set; a tie goes to the earlier condition). Each bucket and fallback set keeps its size, so the comparison costs nothing. Without this, a lookup like `sig(O, N, S) \ lookup(O, N, R)` where every fact shares `O` scans all of them, and a run is quadratic; `test/golden/bench_index_two_keys` is the benchmark for it.


## Compilation Scheme

The compiler follows the scheme from the paper, generating VM code as follows.

### Head Normal Form

Each rule is first normalized. All head arguments become distinct variables, and implicit equalities are made explicit guards. For example:

```
leq(X, X) <=> true.
```

becomes:

```
leq(X, X1) <=> equal(X, X1) | true.
```

### Occurrence Numbering

Occurrences are numbered top-to-bottom, right-to-left as specified by ωr. Removed occurrences are tried before kept occurrences in the same rule.

### Generated Procedures

For each constraint, the compiler emits one `tell_c`, one `activate_c`, and one `occurrence_c_j` per occurrence. A single `reactivate_dispatch` is shared across the program.

### Occurrence Procedure Structure

Each occurrence procedure follows this pattern:

1. Iterate over candidate partner constraints using `Foreach` with index conditions.
2. Extract partner fields using `FieldArg` / `FieldType`.
3. Check constraint ID distinctness using `BNot (BIdEqual ...)`. A test is emitted only when the two operands' constraint types can coincide: a suspension identifier is never reused — the allocator's counter is monotone, backtracking does not rewind it, and search forks share it — so a test comparing constraints of different types is statically true and is elided by the compiler (see `wrapInPartnerLoops` in `YCHR.Internal.Compile`).
4. Check guards using `BEqual` (for implicit equality guards) and `HostCall` (for user-written guards). The two are separate `If`s, the implicit equalities outside.
5. Check propagation history using `BNotInHistory` (for propagation rules only).
6. Fire the rule: `AddHistory` (propagation rules), `Kill` removed constraints, execute body.
7. After body: check `BAlive` for active constraint (early drop) and partner constraints (backjumping).
8. Return `true` for early drop, `false` to continue to next occurrence.

### Body Execution

Rule bodies are compiled as sequences of statements:

- CHR constraint additions become `CallExpr "tell_c" [args]`.
- Built-in constraint tells (like `Unify`) become the corresponding VM instruction, followed by `DrainReactivationQueue` to process reactivations.
- Host language statements become `HostCall`.


## Optimizations

The paper describes numerous optimizations. Each should be considered individually for whether it belongs in the CHR-to-VM compiler or in the VM/backend. Here is a summary with notes on placement:

| Optimization | Description | Stage |
|-------------|-------------|-------|
| Loop-Invariant Code Motion | Schedule guard tests as early as possible to avoid trashing. | CHR-to-VM compiler |
| Indexing | Use hash/tree indexes for efficient partner lookup. **Implemented in both runtimes**: each records a per-argument index for every position a `Foreach` condition names (derived from the program), and answers such a lookup from a key bucket plus the position's non-ground fallback set, driven by the condition with the fewest candidates. See `YCHR.Internal.Runtime.Index` and `scheme/ychr/store.sls`. | Runtime (via Foreach index conditions) |
| Join Ordering | Reorder partner lookups to maximize index usage. | CHR-to-VM compiler |
| Set Semantics | Replace iteration with single lookup when at most one match exists. | CHR-to-VM compiler (may need VM support) |
| Early Drop | Stop handling active constraint once killed. | CHR-to-VM compiler |
| Backjumping | Resume outer loop when partner dies. | CHR-to-VM compiler (via Continue) |
| Non-Robust Iterators | Use cheaper iterators when robustness not needed. | Runtime |
| Late Storage | Postpone storing until necessary. **Implemented**: `Store` is emitted before a non-empty kept-active rule body and at the end of `activate_c`; `Store` is idempotent in both runtimes. | CHR-to-VM compiler |
| Late Allocation | Postpone suspension creation until necessary. | CHR-to-VM compiler |
| Propagation History Maintenance | Garbage collect stale history entries. | Runtime |
| Propagation History Elimination | Remove history when not needed. | CHR-to-VM compiler |
| Guard Simplification | Remove redundant guard conjuncts. | CHR-to-VM compiler |
| Passive Occurrences | Skip occurrences that can never fire. | CHR-to-VM compiler |
| Selective Constraint Reactivation | Reactivate only affected constraints. | Runtime (observer pattern) |
| Delay Avoidance | Skip reactivation when modifications cannot affect guards. **Partly implemented**: the trivial instance, an *inert* constraint type (no occurrence procedure to run), is computed by the compiler and listed in the program header; neither runtime registers observers for one. | CHR-to-VM compiler |
| Memory Reuse | Reuse suspension memory for replaced constraints. | Runtime / Backend |
| Recursion Optimizations | Trampoline, explicit stack. | Backend |


### Haskell Interpreter Performance

The optimizations in the table above come from the paper and live at the
algorithmic level. The four items below come from profiling the Haskell
interpreter itself and are implementation-level. Three of them have been
settled by measurement. The first was implemented and discarded — what
it removes does not show up in the benchmarks, and it costs a second AST
for the interpreter to maintain. The second was implemented and kept.
The fourth's first change was implemented and discarded too: it is
slower than the code it replaces, by about 5% on the one benchmark that
exercises it, because the profile that motivated it was built with
`-fprof-auto`, which stops the `length` and `!!` it removes from
inlining; its second change was not attempted. The third's `CallExpr`
half was implemented and kept, and its `HostCall` half was later tried
twice and dropped (see below, and `MICROHS_PERFORMANCE.md` §7C.7). All
four are recorded here, with the evidence that motivates them and the
measurements that settled the others, so that whoever picks them up does
not have to re-derive it. The third is the one whose *shape* was wrong in
the first proposal and right in the second: item 3 as written named the
index space, but what it bought on the MicroHs side was the monad layer,
and `MICROHS_PERFORMANCE.md` §7C.3 now records `InterpM` flattened to
`Env -> Chr` for −8 % reductions on the `check` workloads.

The measurements are from the workload used to profile the interpreter
here — the CHR type checker running over its own sources:

```
ychr check typechecker/*.chr +RTS -p
```

On 2026-09-23 that run took 7.1 s and allocated 18.0 GB (profiler
figures). Parsing and CHR-to-VM compilation account for 4.3% of the
time and 4.5% of the allocation; 91.8% of the time and 89.8% of the
allocation are the interpreter running the compiled program. Under the
finer instrumentation described below, the same workload makes 2.74 M
procedure calls, 29.8 M value expression evaluations and 22.4 M
statement executions.

Two cautions about reading a profile of this build:

- The `ychr` package is instrumented with cost centres on exported
  bindings only, so the report charges the rest of the interpreter loop
  to `callProc` (73.0% individual time, 66.0% allocation) and never
  mentions `execStmts`, `evalValExpr` or `lookupProc` at all. (Exported
  hot-path helpers — `bindParams`, `matchTerm`, `getArg`, `deref`,
  `equal` — do keep their own cost centres, and the dependencies carry
  theirs.) Rebuilding the local package with
  `cabal build exe:ychr --ghc-options=-fprof-auto` (this rebuilds no
  dependencies) splits it up, and the per-function figures quoted below
  are from that run. The extra cost centres are not free — that run
  reports 11.3 s and 22.1 GB, because they also inhibit inlining — so
  use it for shares, not for absolute costs.
- A profiled build is not the shipping build. `+RTS -s` on the same
  binary reports 30.0 GB allocated where the profiler reports 18.0 GB,
  because the profiler excludes its own overhead. GC is 0.46 s of
  8.35 s (5.5%), with 679 MB copied, so this workload is
  allocation-bound in the mutator rather than GC-bound.

**1. Intern names, and key the hot maps by the interned id. — tried and discarded.**

`Name` is `newtype Name = Name {unName :: Text}`
(`src/YCHR/Internal/VM/Types.hs`) with a derived `Ord`, so every step of
a `Data.Map` lookup or insertion on a `Name`-keyed map is a `Text`
comparison. The fine profile puts 9.4% of individual time in
`$fOrdText_$ccompare` and 3.4% in `Ord Name`'s `compare` — 12.8% of the
run, from 92.9 M entries of the former — and attributes essentially all
of it to four callers: the `Var` case of `evalValExpr`, `lookupProc`,
`insertVal`, and `lookupHostCall`.

The obvious change — give `Name`, or a runtime-only key type, a compact
integer id assigned at compile time, and key every map by it — was
implemented and measured. It was built as its own stage rather than as a
field on `Name`: the compiler's IR keeps text names (that same value is
what the s-expression serializer writes and what the Scheme backend
reads, so the serialized form stays text-only), one total walk assigns
the ids in order of first appearance and interns the names into a program
type the interpreter alone reads, and the session's tables — the
procedure map, a call's local environment — are `IntMap`s over the
resulting ids. The source text rides along on every interned name, so
diagnostics, the call stack and trace events are unchanged. The invariant
is enforced rather than documented: an interned name can only come from
the interner, so a key that names nothing cannot be written down.

It did remove the comparisons. On the fine profile (both trees built with
`cabal build exe:ychr --ghc-options=-fprof-auto`, run over
`typechecker/*.chr`), `$fOrdText_$ccompare` falls from 9.7% of individual
time and `Ord Name`'s `compare` from 3.5% to neither appearing in the
report at all, the `Data.Map` rebalancing those lookups feed (`balanceL`
1.1%, `balanceR` 1.2%) goes with them, `insertVal` halves from 4.1% to
2.1%, and the run goes from 8.75 s to 7.87 s with allocation down from
18.04 GB to 17.30 GB.

It was discarded because that win does not survive to where the project
measures it. On `make bench`, interleaved rounds against a worktree at the
parent commit put every benchmark inside run-to-run noise:
`typecheck/pairs_library`, the benchmark this section names as the proxy,
moved by −0.9%, the micro-benchmarks by a few percent either way, against
a same-tree inter-round spread of 3–10%. So the ~10% the fine profile
shows over the checker's own sources — a workload where the interpreter
loop really is ~92% of the time — is not visible in the benchmark that
stands in for it, and two costs weighed against it:

- **A second AST.** The interpreter's program type mirrors the VM's
  constructors and fields. It fails loudly rather than silently (a new VM
  constructor or field makes the walk non-exhaustive, which is an error
  under `-Wall -Werror`), but it is a second place to edit and review for
  every VM change, and the stage moved `ProcMap`, `SessionInput`,
  `CompiledProgram` and `initSessionEnv` with it.
- **The scope shrank once measured.** Interned host-call dispatch was part
  of the attempt and had to be given back: interning the registry's ~50
  keys at every session init is a search of the whole program table per
  key — a fixed ~9 µs per session, which no long workload notices and
  every short one pays. In the same interleaved setup `guard` went
  12.5 µs → 21.4 µs, `leq` 7.2 µs → 15.3 µs and `sum_list_test`
  43.4 µs → 52.2 µs, while `fib`, `leq_closure` and the search benchmarks
  moved by under 2%. What is left after that is the compiler's own names,
  for the environment and the procedure map.

If it is ever picked up again, the two numbers to beat are the ones above,
and the cheaper shape to try first is a cached comparison key on `Name`
itself — an `Ord` that compares a text-derived integer and falls back to
the text on a tie — which needs no second AST and no API movement, at the
price of a small portable hash and an `Ord Name` whose order is no longer
text order.

**2. Slot-indexed locals instead of the name-keyed `Env`. — implemented.**

The interpreter no longer runs the VM AST. It runs a second,
interpreter-owned AST in which every local variable is a per-procedure
integer slot (`YCHR.Internal.Interpreter.Slots`), and its environment is
one mutable cell array per call, `Env = IOArray Int Cell`, indexed by
that slot rather than by `Name`; a cell holds a `Value`, a
`SuspensionId`, or nothing. (The environment was two slot-keyed
`IntMap`s when this item landed; `dev-docs/MICROHS_PERFORMANCE.md`
§7C.2 replaced them with the array and measured it.) The phase is
derived once per compiled program, lazily, and carried on
`CompiledProgram.slotProgram`;
`YCHR.Internal.Runtime.Session` copies it into `SessionInput`, the
interpreter reads its local environments out of its own per-call `Env`
and its procedure tables out of `SessionEnv.procEntries` (index-keyed)
and `SessionEnv.procMap` (name-keyed), and query-time lifted lambdas are
merged in by `YCHR.Internal.Interpreter.Slots.addProcedures` before the
session exists.

Why a second AST rather than a compiler-emitted slot: the code
generation backends want names. `YCHR.Internal.Backend.Scheme` emits a
target-language binder per local (`let (mangle-name n) …`, and a `let`
for a `Foreach` loop variable), where the target's own lexical
addressing already does what a slot does and where the emitted
identifier has to be a name anyway; the planned JavaScript backend is a
code generator too, and PROJECT.md's list of what "each backend ships a
runtime" for deliberately excludes local-variable representation. So
the VM stays the compiler-to-runtime interface and the phase lives in
the interpreter's namespace (`YCHR.Internal.Interpreter.Slots`) — but it
is derived at compile time all the same, the way `indexPositions` is,
because a session is created per goal and the compiled type-checker is
901 procedures: a per-session lowering would rewrite 856 KB of VM before
a short goal had done any work. It is a pure static phase, not runtime
machinery, and it is interpreter-specific, so neither `Runtime` (the
dynamic layer: monad, session, store, variables, trail, the interpreter
loop) nor `VM` (the target-independent IR: types, serialization,
`Index`) is its home. The move leaves one compiler-to-interpreter import
edge (`Compile.Pipeline` imports `Interpreter.Slots`), which was the
compiler layer's only import of `Runtime`, so the compiler now reaches
no runtime machinery at all; the phase module is a leaf — data types and
total pure functions over the VM types, with no monad, `IORef` or IO —
so the edge carries no runtime machinery, and if a second consumer ever
appears the module lifts to a shared namespace with a rename.

The phase is total and structure-preserving: every VM `Stmt`,
`ValExpr`, `BoolExpr`, `IdExpr` and `CallArg` constructor has exactly
one counterpart, so a VM constructor added without one makes the
lowering non-exhaustive — a compile error under `-Wall -Werror` — and
every name the walk cannot place gets a fresh slot that nothing binds,
so the interpreter still reports its own "unbound variable" runtime
error instead of the phase failing. Slots are numbered from one counter
per procedure, shared by both kinds, because a parameter is
heterogeneous at run time and must occupy the same slot number whether
it lands in a value cell or an id cell, and the counter's final value
is the procedure's slot count — the size of the per-call array. See
`dev-docs/INVARIANTS.md` for what is and is not an invariant here.

What it removes is visible in the fine profile (both trees built with
`cabal build exe:ychr --ghc-options=-fprof-auto`, run over
`typechecker/*.chr`; the environment was still the two `IntMap`s here,
which is what C.2 later replaced, so these shares are the `IntMap`
version's): the run goes from 25.33 s / 20.93 GB to 18.16 s /
19.30 GB; `$fOrdText_$ccompare` falls from 9.3% of individual time to
4.7% and `Ord Name`'s `compare` from 3.2% to 1.1%; `bindParams` from
4.0% to 1.8% and `insertVal` from 3.8% to 1.8%; and `balanceL` plus
`balanceR` (1.5% and 0.7%) leave the report entirely, their place taken
by the `IntMap` insert at 1.8% / 4.6%. The array version's figures are
in `dev-docs/MICROHS_PERFORMANCE.md` §7C.2.

`make bench` is the authority and it agrees, by more than those
shares suggested: measured by interleaving the benchmark binary against
one built from the parent commit, three rounds a side, every benchmark
is faster and none is slower. `typecheck/pairs_library` — the benchmark
that stands in for the checker — goes from a 372.8 ms median (377.8,
370.9, 372.8 ms) to 324.0 ms (319.0, 326.3, 324.0 ms), **−13.1%**;
`leq_closure` 17.89 ms → 16.16 ms (−9.7%), `fib` 1.103 → 0.981 ms
(−11.1%), `graph_test` 124.2 → 108.2 µs (−12.9%), `sum_list_test`
33.86 → 29.41 µs (−13.1%), the four search benchmarks −5% to −6%, and
the two smallest cases −3.9% (`guard`) and −0.8% (`leq`). Each side's
own three-round spread is under 2.5%, so the effect is well outside it.
For contrast with the discarded item 1: interning removed *all* the
`Text` comparisons and did not move this benchmark; removing the
environment along with them does.

**3. Resolve call targets at compile time. — implemented.**

(Measured 2026-10-08; the full write-up, including the MicroHs side that
motivated a second look, is in
`dev-docs/MICROHS_PERFORMANCE.md` §7C.1.)

`CallExpr` and `HostCall` carry a `Name` that the runtime looks up on
every call: `lookupProc` (2.74 M calls per run — an `IORef` read plus a
`Map Name Procedure` search, 1.1% of time, and 0.8 points of `Ord Name`'s
`compare` before its share of the `Text` comparisons underneath) and
`lookupHostCall` (1.83 M calls, 0.4 points of `compare`). A `CallExpr`
target is known to the compiler, so the VM can carry a procedure index
and the runtime index a vector, keeping the name only for diagnostics
and the call stack. A `HostCall` target is not: the registry is a
runtime argument of `interpret` and callers hand in different ones
(`defaultHostCallRegistry`, the search driver's, a host-built
extension), so its index can only be assigned when the session is
initialised, against whatever registry it was given. The `EvaluableKey`
and `CallableKey` lookups behind `is` and `'$call'` are already one map
lookup each — that part is done — but those keys carry a `Name` into a
`Text`-keyed map: they are worth the index treatment this item describes,
and item 1's measurements say they are not worth interning. The
compatibility surface is the serialization format plus the Scheme backend
and driver, which
resolve by name today; and the index space has to stay open, because
query-time lambdas are added to the procedure map at run time.

The `CallExpr` half is done, in the interpreter's slot phase rather than
in the VM: the VM IR, its s-expression format and the Scheme backend keep
their names, and `SCallExpr` carries a `CallTarget` (`ProcIndex` or the
fallback `ProcName`) that `lowerProgram` resolves against the program's
own procedure list. The runtime table is `SessionEnv.procEntries`, a
boxed `Data.Array` indexed by the unwrapped `Int`. The entry table was
first built as an `Int`-keyed `Map`, §7C.1 having measured an `IntMap`
at 3.9 times a `Map Int` lookup under MicroHs; `MICROHS_PERFORMANCE.md`
§7C.8 then replaced the map with the array — the one container those
measurements found fastest on both hosts. Query-time lambdas are
resolved against the union
of the compiled names and their own by `Slots.addProcedures`, so the
index space stays open exactly where it was. `interpret` and a hand-built
`Program` keep the name path and their `unknown procedure` runtime error,
and a new `YCHR.Internal.VM.Closure` check asserts that compiler output
never leaves a call target unresolved (see `dev-docs/INVARIANTS.md`'s
"Closed procedure-name set"). The `HostCall` half has since been tried
twice and dropped: the second attempt, on item 8's `Data.Array`, wins on
most of the call-heavy benchmarks (up to −4 % on the
`typecheck/pairs_library` proxy, with `graph_test` flat) but regresses the
two small session-dominated ones by 3 to 5 % and every MicroHs arm it was
measured on, and `MICROHS_PERFORMANCE.md` §7C.7 records both attempts and
the numbers; the `evaluables`/`callables` index treatment is still open.

It was kept on the measurements, not on the profile: on GHC criterion
(three interleaved rounds a side) `typecheck/pairs_library` moves −2.1 %
and most micro-benchmarks −1 % to −5.8 %, at the cost of a 0.10 %
allocation increase, while MicroHs `check pairs_library` falls 1.01 % in
reductions. Unlike item 1, this is not a second AST and moves no public
type: the slot phase item 2 introduced is where the resolution lives.

**4. One traversal, not two, in the argument-access primitives. — first change tried and discarded.**

`getArg` (`src/YCHR/Internal/Runtime/Var.hs`), and `getConstraintArg`
and `suspArg` (`src/YCHR/Internal/Runtime/Store.hs`), each check
`idx >= 0 && idx < length args` and then apply `!!`: two traversals of a
list that is usually two or three elements long, for an index the
compiler fixed when it emitted the instruction. `matchTerm` walks the
same list to check `length args == arity`. The fine profile counts 4.7 M `$w!!`
applications, all of them in those three functions (`getArg` 3.29 M
calls, `suspArg` 1.11 M, `getConstraintArg` 335 K), and 40.7 M
`$wlenAcc` steps in total, of which about 23 M come from those three
plus `matchTerm` (3.64 M calls) and the rest from `bindParams`' arity
check (the check item 4's first change tried to fuse). Together they are
about 2.1% of the time, and none of that work is necessary.

Its first proposed change — index in one pass — was implemented and
does not pay off. The accessors became one walk of the spine, returning
the element itself (no `Maybe`, no closure on the success path, the
out-of-range case raising the same named error), and `bindParams` fused
its arity check with the binding and dropped the `zip [0 ..] args` the
old `foldl'` consumed. On `make bench` the code it replaces is faster,
not slower. `sum_list_test` is the benchmark that shows it — its library
function matches on list spines, so it is the one that spends its time
in these two spots — and with the `bindParams` change alone the original
is consistently **~5% quicker** over six alternating rounds a side
against a worktree at the parent commit: per-round criterion medians of
11.3–11.8 µs against 11.8–12.2 µs, each side's own min-to-max span under
3.6% and the two sets not interleaving. Each half regresses on its own
(the accessors by ~6%, `bindParams` by ~4.9%), and
`typecheck/pairs_library` is flat either way. The absolute times are not
comparable with item 2's for the same benchmark — those came from an
earlier session and a differently configured build.

The cause is the first caution above, applied to the profile itself:
`-fprof-auto` puts a cost centre on `length` and `!!`, which stops them
inlining, so the report charges the interpreter for list work the
shipping `-O1` build does not do — two short walks become one tight loop
once `length` and `!!` inline, and `foldl'` over `zip [0 ..]` is a shape
GHC fuses into a counted loop with no intermediate list. The 2.1% share
is a property of the profiled build, and a hand-written walk gives the
optimizer less to work with than the library functions it replaces.
The second change — fusing `BMatchTerm` with the `GetArg` that usually
follows it in compiled output, so the value is dereferenced once and the
argument list walked once — was not attempted. It changes the compiler's
output rather than the runtime's helpers, but the measurement above is a
reason to expect little from it, and the same holds for the
`deepEvalValue` and `applyClosure` `length args` this item wanted to
fold in.

The same profile lists three smaller candidates that are not scheduled
here: the `try` wrapped around every host call (`invokeHostCall`,
1.83 M calls), `execForeach`'s `toList` of a store snapshot on every
loop entry, and the per-statement allocation in `execStmts`/`execStmt`
(11.4% and 6.4% of allocation).

That left item 3 as the one item still unimplemented, and the evidence the
other three accumulated was worth carrying to it, because the relative
shares in the profile have not predicted the benchmarks: item 1 removed
every `Text` comparison and moved nothing, item 2 removed the local
environment and moved everything, and item 4's first change removed two
list walks and moved backwards. Item 3 is item 1's remaining scope — the
procedure and host-call tables and the keys behind `is` and `'$call'` —
so the experiment that settled item 1 is already evidence about it.

Item 3 has since been tried, and this time the benchmark agrees: its
`CallExpr` half is implemented and `typecheck/pairs_library` moves
−2.1 % on criterion, with no other benchmark outside its own interleaved
spread. Its `HostCall` half was later tried twice and dropped on
measurement (`MICROHS_PERFORMANCE.md` §7C.7); the
`evaluables`/`callables` keys are still open. What made the difference is
not that the profile was wrong this time — `lookupProc` is ~1 % of
profiled time, as item 1 predicted — but that the change is small: it
resolves calls where item 2 already built the interpreter's own AST, so
it adds no second AST and no public type, which is what the discarded
interning attempt could not avoid. See
`dev-docs/MICROHS_PERFORMANCE.md` §7C.1 for the measurements, including
the MicroHs-side container measurement that the item's MicroHs motivation
turned out to hinge on: the entry table was a `Map Int` at first, and
§7C.8 later moved it to the boxed `Data.Array` those same measurements
found fastest on both hosts.

Judge any of this with `make bench` and re-profile as described above.
The relevant benchmark is `typecheck/pairs_library`, which drives the
same CHR type checker over a different unit than the profile did, so
use it as a proxy; the numbers in this section come from a profiled
build over the checker's own sources and are indicative, not a
baseline.

One item outside that list is now the largest lever measured on the
MicroHs side, and it is a runtime setting rather than a source change:
`MICROHS_PERFORMANCE.md` §4.1 re-measures the heap-size knob on the
current interpreter and finds the default 50 M-cell heap spends 47 s of
143 s in the collector on `check typechecker/*.chr`, against 16 s at
`+RTS -H150M` (108 s) and 9 s at `-H300M` (101 s). It is worth having
only once a run's own GC bill exceeds the fixed page cost of the larger
heap, so it is a recommended argument for long runs rather than a
default.


## User-Defined Functions

The language supports user-defined functions: pattern-matching, top-to-bottom evaluated equations with optional guard clauses. Functions are declared with `:- function` directives and defined with Erlang-style equations using `->`:

```
:- function factorial/1.
factorial(0) -> 1.
factorial(N) when N > 0 -> N * factorial(N - 1).
```

Functions are callable in guards, `is` RHS expressions, and rule body position (discarding the result). They compile to ordinary VM procedures via `CallExpr` — no new VM instructions are needed.

Equation patterns are normalized using the same Head Normal Form (HNF) machinery as rule heads: non-variable patterns become fresh variables with explicit guard conditions. Equations are tried top-to-bottom; if no equation matches, a runtime error is raised.

Function names are qualified like constraint names and cannot collide with constraint declarations in the same module (rejected as YCHR-16016, `ConstraintFunctionCollision`). A rule head conjunct that names a function at its arity, or a `host:` call, is YCHR-20050 (`FunctionInHead`, in `Rename`); a constraint and a function with the same name but different arities don't clash.

A function name may not pun on a data-constructor name either, because the head of a compound is what decides between a call and a constructor application. Declaring both in one module is YCHR-16020 (`ConstructorFunctionCollision`, in `Resolve`): both spell as `mod:name`, so qualifying could not disambiguate. Across modules the two *are* distinguishable, so the declarations stand and only a bare reference is rejected, per use site, as YCHR-20020 (`ConstructorFunctionAmbiguity`, in `Rename`); `mod:name` keeps working. Arity is not part of either comparison — data constructors are name-only in the type system.

### Closed and Open Functions

Functions come in two flavors. A function declared with `:- function ...`
is *closed*: all of its declarations (typed or untyped) and all of its
equations must live in one module — the declaring module — and the
declarations must form a contiguous block of module items. A function
declared with `:- open_function ...` is *open*: the same constraints
apply to its primary declarations, but other modules may extend it
with equations via `:- extend_function name(P1, ..., Pn) [when Guards] -> Body.`.
`:- function` / `:- open_function` accept only a single signature
(multi-sig groups are rejected as YCHR-16011, `MultiSigOnFunction`),
and may carry a `requiring` clause for bounded polymorphism.

Multi-signature overloading uses the parallel pair `:- class` /
`:- open_class`. `:- open_class` is extended cross-module via
`:- extend_class_type (name(T1, ..., Tn) -> Tret).` (new signature)
and `:- extend_class name(P1, ..., Pn) [when Guards] -> Body.` (new
equation). `:- class` / `:- open_class` cannot carry `requiring`
(rejected as YCHR-15005, `RequiringOnClass`).

Both extension directives resolve their target through the importing
module's imports, or qualified as `m:name`. Targeting a closed
declaration is rejected (YCHR-16005, `ExtendsClosedFunction`), and so
is a target that is not a function at all, such as a constraint
(YCHR-16027, `ExtensionTargetNotFunction`). Targeting the wrong kind is
also rejected: `:- extend_class_type` on `:- open_function`
(YCHR-16013), `:- extend_class` on `:- open_function`
(YCHR-16014), and `:- extend_function` on `:- open_class`
(YCHR-16015). Writing a free-floating equation
`name(args) -> body.` outside the declaring module is also rejected
(YCHR-16006); the importer must use `:- extend_function` /
`:- extend_class` instead.

### Lambdas and Function References

Anonymous functions use Erlang-style syntax: `fun(X, Y) -> Expr end`. The `end` keyword delimits the lambda body, allowing lambdas to appear inside compound-term arguments without parentheses. Lambdas are first-class values that can be passed as arguments, returned from functions, and called with `'$call'`:

```
:- function apply/2.
apply(F, X) -> '$call'(F, X).

result(R) <=> R is apply(fun(X) -> X + 1 end, 5).
```

Lambdas capture free variables from their enclosing scope (closures). A function returning a lambda retains the captured values:

```
:- function make_adder/1.
make_adder(N) -> fun(X) -> X + N end.
```

Named functions can be referenced by name and arity using `fun name/arity` syntax (e.g., `fun double/1`) and called with `'$call'`.

Internally, `fun(X, Y) -> Expr end` is syntactic sugar for the ordinary compound term `'->'(fun(X, Y), Expr)`. The `end` keyword is purely a parsing convenience and does not appear in the AST. During desugaring, lambdas are lifted to top-level functions named `__lambda_N`, with free variables passed as additional parameters. The lambda value becomes a closure: a compound term carrying the captured variable values, which `'$call'` unpacks at the call site.


## Already implemented

- Generic Prolog term ("p-expr") parser in `src/YCHR/Internal/PExpr.hs`.
- Frontend parser in `src/YCHR/Internal/Parser.hs` (converts p-expr terms to the surface AST).
- Surface AST types in `src/YCHR/Internal/Parsed.hs`.
- Library-import collector in `src/YCHR/Internal/Collect.hs` and `src/YCHR/Internal/Collected.hs`.
- Desugared AST types in `src/YCHR/Internal/Desugared.hs`.
- Renaming (qualifying constraint names) in `src/YCHR/Internal/Rename.hs`.
- Resolution (flattens modules into a single program, validates declaration kinds) in `src/YCHR/Internal/Resolve.hs` and `src/YCHR/Internal/Resolved.hs`.
- Desugaring in `src/YCHR/Internal/Desugar.hs`.
- A user-friendly DSL to construct a CHR program in Haskell in `src/YCHR/DSL.hs`. See [`docs/reference/dsl.md`](../docs/reference/dsl.md) for the user-facing reference.
- An ergonomic value-conversion interface in `src/YCHR/Convert.hs`: `ToTerm`/`FromTerm` classes bridging Haskell values and CHR `Term`s, result-decoding helpers, and a typed query wrapper (`runQuery`). Generics-free and portable; GHC-only `Generic` derivation lives in `src/ghc/YCHR/Convert/Generic.hs`. See [`docs/reference/convert.md`](../docs/reference/convert.md).
- An umbrella entry point in `src/YCHR.hs` (module `YCHR`) that re-exports the common compile-and-query surface (compilation, typed queries, and the `ToTerm`/`FromTerm` value bridge) as a single `import YCHR`. `YCHR.DSL` (program construction) and `YCHR.Convert.Generic` (GHC-only generic derivation) stay opt-in companion imports. The library's `exposed-modules` are grouped into a supported public API (`YCHR`, `YCHR.DSL`, `YCHR.Convert`, `YCHR.Run`, `YCHR.Types`, plus GHC-only `YCHR.Convert.Generic`) and internal modules exposed only for the in-package CLI, tests, and benchmarks.
- VM types in `src/YCHR/Internal/VM/Types.hs` (re-exported from `src/YCHR/Internal/VM.hs`).
- CHR-to-VM compiler in `src/YCHR/Internal/Compile.hs`.
- Compile-time embedding of `libraries/*.chr` and `typechecker/*.chr`, which lives *outside* the library in the shared `embed/` source directory (`YCHR.Embedded`, `YCHR.Embedded.StdLib`, `YCHR.Embedded.TypeCheck`). It is compiled into the components that want a self-contained binary — the `ychr` executable, the test suite, the benchmark and the `stlc` example — all of which therefore depend on `template-haskell`. The library instead takes the parsed standard library (`YCHR.Internal.StdLib.StdLib`, built by `parseStdLib`) and the compiled type-checker (`SessionInput`, built by `YCHR.Internal.TypeCheck.Compiled.compileTypeCheckerModules`) as explicit inputs, so it carries no Template Haskell dependency. The MicroHs build has no Template Haskell, so its `ychr` executable compiles `src/mhs/YCHR/Embedded.hs` instead: the same `loadResources` entry point, backed by the modules `make resources` decodes once at build time into the gitignored `generated/` (generator `codegen/Main.hs`, emitter `embed/YCHR/Embedded/Generate/`, which is GHC-only), so the MicroHs binary pays for the standard-library parse and the type-checker compilation at build time rather than in every process. The library's `YCHR.Internal.Resources` still ships the on-disk loader for embedders. See [`docs/how-to/embed-a-chr-module.md`](../docs/how-to/embed-a-chr-module.md#5-supplying-the-resources), `MICROHS_GAPS.md` gap 5, and `MICROHS_PERFORMANCE.md` option B.
- Optional static type checker. The checker *is* a CHR program, under `typechecker/`. Its whole Haskell side is `src/YCHR/Internal/TypeCheck.hs` — the entry points `typeCheckProgram` / `typeCheckGoals` and the diagnostic decoder — plus `src/YCHR/Internal/TypeCheck/{Encode,Render,Error,Compiled}.hs`: `Encode` turns a desugared program into one ground term, `Render` formats solved types back into source syntax, and `Compiled` compiles the checker's sources once on first demand. Declaration collection, slot skeletons, the walkers, overload resolution and warning suppression all happen in CHR. Programs without type annotations are accepted unchanged. A constraint's type parameters only take determined types (type-system.md §Determined types): `env.chr`'s `determining_types` computes the determining type constructors, they reach the solver as `determining_type/1` facts, and `solver.chr`'s `check_determined` checks every use site. That is what makes the skolem merge of a multi-head rule sound; two function skolems never merge. It reports errors and warnings; `--Werror` promotes the latter, and the CLI's `--no-check` skips the checker outright (whole-program and per-goal). See [`docs/reference/type-system.md`](../docs/reference/type-system.md).
- The CHR side is: `ast.chr` (the encoded AST's declarations — a matched pair with `Encode.hs`, and its header records how a mismatch between the two is caught), `diag.chr` (the diagnostic vocabulary — `error/3` and `warning/3` are declared over `error_code`/`warning_code` and `error_detail` rather than `any`, so `ychr check --Werror` on the checker's own source rejects a report site that invents a code; the code↔detail pairing is not statically checked and is enforced instead by `decodeError` — plus the report constraints and per-unit warning suppression; each report stays in the store, and the entry points collect them in report order with `library(aggregates)`'s `collect/3`. Suppression is keyed on a `unit_id` that spells "outside any checking unit" as `no_unit` instead of a sentinel integer), `env.chr` (the declaration environment), `pure.chr` (the checks that need no solver — duplicate constructors, type-definition validation, constructor arity), `solver.chr` (the solver core: the type representation, the meet table, overload resolution, bound discharge and the guard-derived-evidence rules, every diagnostic carrying a structured `ctx`), `skel.chr` (slot skeletons and variable collection), `walk.chr` (the declaration facts, the rule walk, the function-equation walk, the class-function overload search — one `run_chr_session_ep/1` (`solve/1` on a fresh session) per equation over a `;` chain of attempts, where an attempt that does not fit its candidate signature ends in `fail/0` and the search driver undoes everything it did — and the goal walk), and `main.chr` (the two entry points). The gensym counters (`rigid_supply` in `solver.chr`, `decl_rigid_supply` and `scope_supply` in `walk.chr`) are `library(state)` keys, so a request made before its counter is seeded is a runtime error rather than a silent suspension. Every module — `env.chr`, `pure.chr`, `skel.chr`, `walk.chr` and `solver.chr` — expresses its list traversals with `library(lists)` / `library(pairs)` higher-order functions (`maplist`, `concat_map`, `foldl`, `filter`, `all`, `any`, `all2`, `same_length`, `assoc_get`, `assoc_put_with`, …) instead of hand-rolled recursion, and the solver's trial substitution and per-bound candidate sets are plain association lists rather than bespoke pair types. That is a deliberate readability-over-speed choice, taken with the cost measured, in two steps. The first four modules were worth about +80% of the checker's runtime over the golden corpus (13.4 s → 24.4 s for the corpus's programs plus their rule bodies as goal lists), spread over about 55 call sites at roughly 2–3x per list element. `solver.chr` came last — it had been left as a rule-for-rule mirror of the Haskell solver it replaced so the two could be read side by side while that port was in progress, and was converted once that reason lapsed — for +8% of `cabal bench`'s `typecheck/pairs_library` (180.6 ms → 195.3 ms, measured 2026-09-03). The two figures are over different workloads and do not sum. Neither step has a hot spot to reclaim: the cost is closure dispatch through `'$call'`, not wrapper overhead. That diagnosis held up — keyed `'$call'` dispatch (see "Already implemented") has since removed the per-call dispatch chain and taken a further 13% off this benchmark. The declaration facts a session needs are built as data before being told, so the overload search can hand a whole declaration environment to each attempt (`retell_decls`; the list is `copy_term`ed once per equation before it enters the search, so no variable is shared with a stored fact of the caller — which is also what the search driver's commit-time watched-goal-variable check demands) instead of re-deriving it from the AST on every attempt. Checking one golden program cost ~47 ms on average and checking a query's goals ~13 ms when last measured over the whole corpus (2026-09-02, before the conformance walk was removed); nearly all of the goal figure is per-program work the query repeats (encode, `build_tc_env`, `tell_decls`), and caching that across queries is left to a general mechanism rather than a per-caller one. `cabal bench`'s `typecheck/pairs_library` is the standing single-program measurement.
- Pattern-match exhaustiveness checking for functions over algebraic types in `src/YCHR/Internal/Exhaustiveness.hs` (Maranget's usefulness algorithm), reported as a warning with a concrete unmatched example. It runs on the resolved program, so `Compile.Pipeline` stores its result as a lazy `CompiledProgram.exhaustivenessWarnings` field, but only `YCHR.Internal.ProgramCheck` reports it, so `--no-check` turns it off along with the rest of type checking.
- Opt-in search: `libraries/search.chr` plus
  `src/YCHR/Internal/Runtime/{Search,Trail}.hs`. `alt/1` is an ordinary
  CHR constraint with no rules, so it sits inert in the store; the
  driver forks the calling session (copying its store and propagation
  history, both persistent, so the copy is pointer reads), runs the goal
  to quiescence, takes the oldest live `search:alt` suspension told
  since the fork, and tells each of its alternative goals in turn. The continuation after a choice is always "tell this goal
  and propagate to quiescence", which the driver invokes itself, so
  nothing has to be captured and neither the VM nor the `Chr` monad
  changes.
  Because an alternative is a *goal*, `choose/2` is not primitive: it
  is one library rule, `choose(X, Alts) <=> alt(maplist(fun(A) ->
  quote(try_unify(X, A)) end, Alts))`. `between/3` is one rule more of
  the same, over an internal `between_alts/3` that offers the current
  integer and the next step, so the closed interval is enumerated one
  value at a time and never materialized. The surface disjunction operator
  `;` is the other way in, lowered by
  `src/YCHR/Internal/Desugar/Disjunction.hs` — a pass shaped like
  lambda lifting, run after it and after the type checker has seen each
  branch in the rule it was written in, which lifts every disjunct into
  its own arity-only constraint and rewrites the node into an `alt`
  tell.
  What deriving `choose` costs is measured by the standing A/B pair
  `test/golden/search_label` (216 labeling branches through `choose`)
  and `test/golden/search_label_alt` (the same search with the `alt`
  written out): 2.13 ms against 2.00 ms, and 2.12 ms against 1.97 ms,
  in two `cabal bench` rounds on 2026-09-05 — about 7–8%, or ~0.65 µs
  per choice point for the rule firing, the `maplist` with a closure
  call per value, and the extra tell. `test/golden/search_generate`
  (36.0 ms then, 32.8 ms since the search-driver fix below) is the `;`
  path on its own, a recursive generator walked to depth 150. Recognizing `choose` in the driver as a fast path is the
  optimization those numbers exist to judge; it is not done.
  Solutions are fetched by three host calls over one driver. The
  driver's per-solution callback answers `continue` / `stop` /
  `commit`. Every exit unwinds to the base mark taken when the search
  was entered; `commit` differs only in reading the goal's variables'
  values first and binding them again afterwards, in the calling
  session — the one thing a search leaves behind. `solve/1` and
  `findall/2` are the
  constant functions `commit` and `continue`, and `fold_solutions/4`
  runs the user's step function to decide. `forall/3` and `find_n/3`
  are derived over `fold_solutions` in CHR rather than added to the
  driver, which used to cost one `call_2` dispatch branch each for every
  program that imports the library (keyed `'$call'` dispatch, see
  "Already implemented", has since removed the per-arity chain) and
  still costs one `length/1` per solution in `find_n`, over a list
  bounded by the N the caller asked for. Both costs are paid only by a
  program that imports the library. Measured 2026-09-07 by interleaving
  three `cabal bench` rounds against a clean worktree at the parent
  commit: the three search benchmarks (`search_label`,
  `search_label_alt`, `search_generate`) do not move outside their
  run-to-run spread, and `typecheck/pairs_library` is 227.3 ms against
  223.3 ms, +1.8%, slower in 3 of 3 rounds with each side's own spread
  under 0.4%. That last one is *unexplained* and was not the dispatch
  branches: at the time of that measurement the type checker did not
  import `library(search)`, and a compiled `typechecker/*.chr`
  contained no reference to it. (It does import it now — the overload
  search is written over `solve/1` — so the reading is pinned to the
  tree as it stood then.) It is
  within this benchmark's documented run-to-run range, and smaller than
  the 3.4% of drift between the 230.8 ms recorded for it on 2026-09-04
  and the 223.3 ms recorded for the same code here.
  The accumulator lives in an `IORef` the driver owns, so backtracking
  does not roll it back — and, deliberately, does not copy it either.
  A step function can return a value *pointing at* a variable the
  branch bound, which reverts when the branch is undone; copying would
  cost `O(|acc|)` per solution, quadratic for a
  list-building fold, and leave `fold_solutions` slower than
  `findall/2` at `findall`'s own job. So the witness is copied, the
  accumulator is not, and the contract is documented and pinned by the
  golden pair `test/golden/search_fold/{copied,aliased}`.
  Undo is a
  snapshot of the four store references (persistent structures behind
  one `IORef` each, so undo is a pointer write) plus a trail for the
  cells a snapshot cannot reach — variable cells and the
  `alive` / `stored` suspension flags, hooked at `writeVarState` and
  the `Store` flag writes. One trail is shared down through nested
  forks with a mark per choice point, so the goal-variable bindings a
  nested search commits are recorded on it and stay undoable by the
  enclosing one; the counters
  stay monotonic across backtracking. `SessionEnv.trail` is `Nothing`
  outside a search, so an ordinary program pays a field read and a
  branch per variable and flag write, and records nothing.
  That is not free. Measured 2026-09-04 by interleaving `cabal bench`
  rounds against a clean worktree at the parent commit: the
  micro-benchmarks (`leq`, `fib`, `sum_list_test`, `graph_test`,
  `lambda_test`, `guard`) move by 0–3%, at or below this machine's
  run-to-run noise, while `typecheck/pairs_library` is consistently
  slower — 6 of 6 interleaved pairs, median 245.6 ms against 230.8 ms,
  about +6%. Two things were ruled out: removing `search.chr` from the
  embedded stdlib does not recover it (so it is not the extra
  declarations or the longer `call_N` dispatch chains), and an
  in-branch A/B that deletes only the two hook calls accounts for most
  of it (+3.5% on the same benchmark). The type checker is a
  unification solver, so it reaches `writeVarState` far more often per
  unit of work than the CHR micro-benchmarks do; that is where the cost
  lands. The hook cannot simply skip `deref`'s path-compression writes,
  which are the bulk of them: a cell compressed to point past a
  variable the branch bound has to be restored alongside it.
  That figure is the cost of the hook to a program with no search
  *active*. The checker now runs one, so its overload attempts record
  on the trail for real. What that costs has not been isolated. The
  A/B available is the whole migration against the mechanism it
  replaced: measured 2026-09-08 the same way, over three interleaved
  rounds, `typecheck/pairs_library` is 202.5 ms against a 201.9 ms
  baseline, +0.3% at the median and slower in 1 of 3 rounds, with each
  side's own spread over its three rounds at 5–6%. That delta bundles
  at least three effects with different signs — trail recording during
  attempts, the longer `call_N` dispatch chain from `walk.chr` now
  importing `library(search)`, and one fork per equation in place of
  one per attempt — so it says the migration is free at this
  benchmark's resolution, and says nothing about any of the three on
  its own. Isolating the trail needs a third arm that adds only the
  `use_module`. The three search benchmarks, which do not run the
  checker, do not move outside the same spread. Do not read the
  201.9 ms baseline against the 223.3 ms recorded the day before: it
  is the same benchmark on the same machine and the gap is drift.
  The driver used to be quadratic in the depth of a search path, for
  two reasons that were both runtime representation costs rather than
  anything in the spec. A killed constraint stays on the observer
  lists of every variable its arguments reach, so a path of depth `k`
  left `k` dead choice points observing the search variable and
  binding it enqueued all of them; and dead choice points stay in the
  store sequence, so `findChoice` rescanned the whole consumed prefix
  at every quiescence. Three changes fix it: `enqueueObservers` drops
  ids whose suspension is dead, `search:alt` is an *inert* constraint
  type and so registers no observers at all (see the Delay Avoidance
  row and Program Structure), and `findChoice` scans from a per-branch
  cursor — the index of the choice the branch was entered on, plus
  one, which is sound because a flag only goes back to alive by trail
  undo and an undo restores a state whose cursor was already at most
  that index. Measured on `test/golden/search_deep` (an
  O(1)-per-solution generator under `forall` to a bound, so every
  solution adds one choice point to the path), wall clock less the
  ~0.5 s of compilation, on 2026-09-07: at a bound of 10000, 15.0 s
  before, 0.83 s with the two observer changes, 0.19 s with the cursor
  as well. A bound of 100000 was over 300 s before and takes 2.1 s
  now. The two observer changes leave the shape quadratic — at bounds
  of 10000, 20000 and 40000 they cost 0.83 s, 3.4 s and 13.6 s — and
  it is the cursor that makes it linear.
  What this costs a program that never searches is at or below this
  machine's run-to-run spread. Over three `cabal bench` rounds
  interleaved against the parent commit, every micro-benchmark moves
  by under 4%; `sum_list_test` and `lambda_test` are slower in 3 of 3
  rounds by about 2% and 3%, which is where the per-store set
  membership test and the per-observer flag read land, and
  `typecheck/pairs_library` stays inside its documented ±10–15%. The
  three existing search benchmarks are all faster in 3 of 3 rounds:
  `search_generate` by 10% (36.5 ms → 32.8 ms), `search_label_alt` by
  3.5% and `search_label` by 2.5%.
  The remaining known O(depth) case is a constraint *with* rules that
  is created and killed once per level: it still leaves one dead
  observer per level, now costing a map lookup and a flag read rather
  than queue traffic. The asymptotic answer there is amortized
  compaction of a variable's observer list, which needs `Var.hs` to
  reach an alive flag through a `SuspensionId`; no measured program
  shows the pattern, so it is not built.
  `run_chr_session/1` (`library(meta)`) is the same driver: it
  predated the search and had become a near-duplicate of `solve/1`, so
  it is now `hostRunChrSession` in `Search.hs` — same base mark, same
  commit on the first solution, but on a fresh, empty session
  (`ForkStore`'s `FreshStore`) rather than a copy of the caller's, and
  with one runtime-error catch around it. `run_chr_session_ep/1` is the
  same without the catch, for the type checker's overload search, whose
  attempts must not see the caller's reports. The catch is
  the reason `run_chr_session/1` cannot be written in CHR over
  `run_chr_session_ep/1`: the language has no catch form. The merge also gives it two behaviours
  it did not have. A `false` is now rolled back to the base mark
  rather than leaving the sub-session's bindings in place, and a
  choice point the goal tells is explored rather than sitting inert —
  a goal that tells `alt` is a search whichever entry point runs it.
  Goal resolution and a commit's watched-goal-variable check stay
  outside the catch, so a misspelled or unexported goal constraint is still a loud
  caller error and not a `false`. `forkSessionEnv` and `forkSearchSessionEnv` collapsed into
  the latter, since every fork now belongs to a search.
  The cost is that a sub-session's writes are trailed even when no
  enclosing search is running. That is not measured: no benchmark
  calls `run_chr_session/1`, and the one hot caller that used to — the
  type checker's overload resolution — migrated to `solve/1` in
  8082a26, and from there to `run_chr_session_ep/1`. The per-write cost itself is the one recorded above for the
  trail hook.
  The Scheme runtime implements the same driver
  (`scheme/ychr/trail.sls` and the search section of
  `scheme/ychr/runtime.sls`): its store is mutable rather than
  persistent, so a fork shares the caller's store objects and every
  store, index and history write is trailed instead of snapshotted. See
  `dev-docs/SCHEME_BACKEND_GAPS.md` and
  [`docs/reference/search.md`](../docs/reference/search.md).
- Unification variables for the Haskell runtime in `src/YCHR/Internal/Runtime/Var.hs`.
- Constraint store for the Haskell runtime in `src/YCHR/Internal/Runtime/Store.hs`.
- Propagation history for the Haskell runtime in `src/YCHR/Internal/Runtime/History.hs`.
- Reactivation queue in `src/YCHR/Internal/Runtime/Reactivation.hs`.
- Haskell interpreter in `src/YCHR/Internal/Runtime/Interpreter.hs`.
- User-defined functions: parsing, renaming, desugaring, compilation, and interpretation.
- Scheme backend (`src/YCHR/Internal/Backend/Scheme.hs`) and runtime (`scheme/ychr/`).
  A `host:` call to a name the runtime doesn't map is emitted as a plain
  call, so `ychr compile -t scheme` and `gen-driver` take `--import SPEC`
  (repeatable; `generateSchemeWithImports`) to add the library that binds it.
  See [`docs/how-to/call-host-functions.md`](../docs/how-to/call-host-functions.md#on-the-scheme-backend).
  Each generated library exports a session thunk (named after the library's
  final segment) plus two identifier aliases per exported constraint:
  qualified (`module:name/arity`, always) and short (`name/arity`, when
  unique within the library). The aliases are bound to the underlying
  mangled `tell_*` procedures, so callers reach them by direct identifier
  reference with no runtime lookup. The `(ychr)` umbrella library
  re-exports the runtime, pretty-printer, and `(ychr repl)` helpers
  (`open-session`, `tell`) so end-users can drive a compiled program
  interactively without writing a driver script — see
  [`docs/how-to/scheme-repl.md`](../docs/how-to/scheme-repl.md).
  CHR lists are native Scheme lists (pairs and `'()`), so lists pass
  between CHR and Scheme code unchanged; see
  `dev-docs/SCHEME_BACKEND_GAPS.md` ("Lists are native"). Other compounds
  are flat records, each a sealed child of a parent type per arity up
  to 8. A functor whose name holds `__` (a declared constructor) has its
  own type and the functor is the type's name; any other functor shares
  one type per arity and keeps the functor in a field
  ("Flat compounds" there). `ychr scheme-types` (`YCHR.Internal.Backend.SchemeTypes`)
  writes, for one module, a library of constructors, predicates and
  accessors over those records plus an optional schema; with
  `--ground` the library dereferences nothing, for clients that only
  handle ground terms, and `(ychr var)` exports `ground?` to check
  them; see
  [`docs/reference/scheme-types.md`](../docs/reference/scheme-types.md).
  `ychr repl --repl-backend=chez` uses the same runtime for its Scheme
  backend. Haskell keeps the query front end: `Compile.compileQueryGoals`
  lowers the prepared `[D.BodyGoal]` to VM statements, and
  `Scheme.generateQuery` renders one expression (a `letrec` when the
  query has lifted lambdas) that binds the query variables, registers
  the query's lifted lambdas in the session's callables table, executes
  the statements and prints the result with `pretty-query-result`. A
  persistent Chez process (`scheme/ychr/repl-server.scm`) evaluates one
  such expression per query: user output and bindings go to inherited
  stdout, while an `YCHR-REPL-OK`/`YCHR-REPL-ERR` frame on stderr keeps
  the protocol separate. The generated library therefore also exports
  each exported constraint's mangled `tell_*` procedure and
  `reactivate_dispatch`; the query code runs outside the library and can
  reach those procedures no other way.

- **Keyed `'$call'` dispatch**: `'$call'` no longer compiles to a dispatcher procedure. A dynamic call compiles to the `ApplyClosure` VM construct, and the program carries a *callables* dispatch table mapping the shape of a closure value to the procedure that implements it — one map lookup where the old code scanned a chain of `If` branches whose length grew with the number of same-arity functions and lifted lambdas the program (including every imported library) defined.
  The table is keyed by `CallableKey {functor, identity, arity}` and mirrors the *evaluables* table that `EvalIs` consults. The functor is the closure term's own functor: `"/"` for a function reference `fun name/arity`, whose identity is the flattened source name (`module:name`) and whose declared arity is the second field; `__closure` for a lifted lambda, whose identity is the lifted function's VM name and which records no arity, so the arity it is *applied* at is used. The functor being part of the key is what stops an ordinary data term whose first argument happens to be a function name from dispatching. The declared-arity half is equally load-bearing: one identity can name several functions (`call/2` and `call/3`), so a key of functor and identity alone would redirect an application of `fun call/2` to `call/3`. The runtime reads the closure's two header fields through their bindings, the way the dispatchers' `BEqual` comparisons dereferenced their operands; captures are passed to the callee as `GetArg` handed them, un-dereferenced. Failures keep the dispatchers' kinds and messages: an unbound closure is an instantiation error, so a rule guard soft-fails and retries after reactivation; a non-callable, or a callable applied at an arity it was not declared at, is a general `call: no matching closure`.
  Nothing is generated per call arity any more, so `genCallFunDispatches`, `callFunProcName`, `PKCallDispatch` and the `(call-dispatch …)` serialization tag are gone, and `Compile.buildCallables` replaced them. `maxCallArity = 10` stays, but only as the surface-language limit `Resolve.termToExpr` enforces (YCHR-16022): it was previously forced by the one-dispatcher-per-arity code generator, and the limit is now aligned with the prelude's `call/N` family rather than with any implementation shape. The Scheme backend registers the table with `register-callable!` and applies closures with `%apply-closure`; the driver emits the same `%apply-closure` for a `'$call'` in a goal. `SchemeDriver`'s function-reference encoding was also brought in line with `Compile.compileExpr`: it minted `module__name` with `vmName` where the table is keyed on the flattened `module:name`, so a function reference reaching a driver could never have matched. That arm is reachable — a function reference passed to a declared function inside a goal resolves and is exercised by the `closure_dispatch_errors` golden case `driver_funref`.
  Measured 2026-09-22 by interleaving rounds of the new benchmark binary with a baseline binary captured from the parent commit, both reading the same fixtures. Two independent five-round comparisons give `typecheck/pairs_library` a 178.4 ms median (176.6–182.0 ms) against 155.0 ms (153.4–156.7 ms), −13.1%, and then 183.2 ms (179.5–202.9 ms) against 157.1 ms (152.5–162.1 ms), −14.2%: faster in 10 of 10 interleaved pairs, each side's own spread a few percent. A single full-suite round gives 188.4 ms → 157.0 ms (−16.7%), and moves the two most `'$call'`-heavy micro-benchmarks, `sum_list_test` (−48%) and `lambda_test` (−33%); `fib` (+5.5%) and `guard` (+1.1%) are inside this benchmark's documented ±10–15% run-to-run spread, as are the search benchmarks. The scaling claim is the durable one: per-`'$call'` cost no longer grows with the number of callables the program defines.

- **Dynamic tells** (`tell/1` … `tell/10`): `tell(G, A1, …, Ak)` tells the constraint `G` names with `A1..Ak` appended, resolved against the constraints visible in the calling module; see [docs/reference/language.md §Dynamic tells](../docs/reference/language.md#dynamic-tells-telln). `tell` is a reserved name (`reservedSymbolSet`, `reservedDeclNames`, `reservedMacroHeadNames`), handled by the renamer at goal positions (`renameBodyGoal`): arity outside 1..`maxTellArity` is YCHR-20030, a `tell` in any other evaluating position YCHR-20029, a literal body control form (`,`, `;`, `true`, `=`, `is`, `tell`) YCHR-20031, and a goal written literally — a compound or atom whose head is not a reserved form, a host call or a function at any arity (`isLiteralTellGoal`) — is rewritten to the plain goal it denotes, so it is resolved, type-checked and compiled with no dispatch at all (and a literal macro use expands). Reserving the name also made a reserved name in a rule head reachable in practice; that used to fall through to Resolve's YCHR-16004 internal error for every reserved name (`quote` included), and `renameCon` now reports it as YCHR-20002. Everything else survives Resolve as a reserved `tell` compound, which Desugar turns into `D.BodyTellDynamic`, carrying the module the rule was written in (`R.Rule.moduleName`). That is the only new body-goal shape; the type checker types its expressions and checks them against nothing (`body_tell_dyn`).
  The compiler lowers it to the `TellTerm` statement, introducing fresh variables for its appended arguments as `BodyTell` does for its own, and builds the *tellables* table from `R.Program.nameVisibility` (`Resolve.buildNameVisibility`, the per-module rule `buildFunctionVisibility` already used, now shared as `buildDeclVisibility`, over constraints and functions together): for each module containing a dynamic tell, an entry per constraint it can name under its qualified functor, plus the bare functor (in both its encoded and its raw spelling, which differ for a non-ASCII name told as an atom) when no other constraint or function shares the name and arity — the renamer's choice for a goal in that module's source, so a term told dynamically resolves as it would have statically. One known difference remains: a term built by `=` or a function has its atoms and constructor heads canonicalized as data, so in a module that declares a data constructor with a constraint's name, the built term names the constructor and a dynamic tell of it misses where the literal one would not. A program with no dynamic tell carries an empty table, so it pays nothing at session start or library load. A query's dynamic tell does not use the table: `Run.executeBodyGoal` resolves it against every module's exports through `Runtime.Goal.tellGoalConstraint`, the resolver `solve/1` and `run_chr_session/1` already use, which is the `<query>` pseudo-module's visibility. Both runtimes implement `TellTerm` (`Interpreter.tellTerm`, `%tell-term` in `scheme/ychr/runtime.sls`) with the same failures: unbound goal (instantiation), non-term goal, not visible, and — new with the origin-less tier — ambiguous, when a bare name and arity the prelude's table holds has more than one provider. The Scheme runtime also special-cases the `<query>` scope: a query has no enclosing module, so `%tell-term` resolves that goal through the program's exports, mirroring `tellGoalConstraint`, rather than through the module-scoped tellables table. The tier exists because the prelude declares `tell_list/1` … `tell_list/10`, the list counterpart of `tell/N`: a rule compiled into the prelude is handed goals named by its caller and can name none of them itself, so the scoped lookup cannot be the only one. Only the prelude takes the tier, so a user module keeps resolving — and rejecting — exactly the names it can see, and `tell_dynamic`'s `ambiguous_twin` case pins that. The single-goal entry points (`ychr run -g`, `gen-driver`) still accept only a constraint goal.

- **Function inlining**: `:- inline name/arity, ...` marks a function declared in the same module as eligible for substitution at its call sites, in place of an ordinary `CallExpr` — a procedure call, a `PushFrame`, and parameter binding, all around what is often a single host call. This is a user hint, not a heuristic: eligibility (one equation, no guard — including an HNF-synthesized one, so every parameter must be a plain variable or `_` — no prelude, local, closed, and no cycle among `:- inline` functions, direct or transitive) is a hard compile error otherwise (YCHR-16023/16024, YCHR-30007–30010), chosen over automatic inlining because the two changes it makes a user-visible promise about — call-stack frames disappear, and argument evaluation order could in principle change — should be opt-in. It runs as its own pass, `YCHR.Internal.Desugar.Inline`, on the desugared AST (after HNF, lambda lifting and `lowerDisjunctions`): the VM, its serialization, and the Scheme backend are all unaware the pass exists, and both backends benefit from its output alike. Every `:- inline` function's body is first rewritten against every other, callees before callers, in a topological order over their call graph (`finalCandidates`) — sound because the cycle check has already proven the candidate call graph acyclic — and the result is then substituted at every call site the rest of the program and every function (including the `:- inline` ones themselves, so a chain collapses to one level) make to it.
  A call site keeps calling the function, silently, whenever the substitution could change what gets evaluated, when, or how often: an argument that is a variable, a literal, `_`, or a nullary constructor may always be substituted (there is nothing to duplicate or drop), but anything else only when its parameter occurs exactly once in the body, that occurrence is not inside a `quote/1` (where the compiler's `compileExpr` stops evaluating — substituting an unevaluated expression there would embed it as literal structure instead of the value a real call would have produced), and every such argument's single occurrence is in the same left-to-right order the call wrote them in. One narrower case needs its own rule: an `is` right-hand side that is syntactically a bare variable compiles through `EvalIs` (deep-deref, then walk and evaluate the result's compound subterms) rather than plain `EvalDeep`, so a substitution that would turn `R is f(Y)` into the bare `R is Y` is rejected at that position even when it would otherwise be safe everywhere else an expression denotes a value; a statement-position call (`BodyCall` / `FunCall`, result discarded) is substituted only when the candidate's body is itself a `HostExpr`, `CallExpr`, or `ApplyExpr` — the only shapes `BodyGoal` / `FunStmt` have a "call, discard the result" counterpart for. The function's own procedure is still compiled regardless of how many of its call sites inlined, since `fun name/arity`, `'$call'`, and `is`'s evaluables table all still need it to exist.
  The prelude adopts it for its arithmetic and comparison functions (`+ - * / div mod rem < > >= =< == \==`) and its type tests (`var`, `nonvar`, `integer`, `float`, `atom`, `boolean`, `string`, `ground`) — every one of them a single equation with no guard and no prelude, so each passes eligibility on its own. `not/1` and `max`/`min` are not listed: each has two equations (one per pattern), so neither qualifies. It also inlines `call/2` … `call/11`, so a `call(F, X)` inside `maplist`, `foldl` and the like becomes the `ApplyClosure` itself, without the extra procedure call. Candidates are keyed by name *and* arity (`FunKey`); keyed by name alone, the ten `call/N` collapsed into one entry and none of them was inlined. Measured 2026-11-06 against the parent commit, on a machine too loaded for medians (five interleaved `make bench` rounds had spreads up to 2x on both sides), so these are per-benchmark minimums: `sum_list_test` 16.6 → 14.7 µs, `search_label_alt` 2.25 → 2.02 ms, `search_deep` 53.8 → 49.5 ms, `lambda_test` 7.01 → 6.79 µs, `typecheck/pairs_library` 217 → 213 ms; benchmarks with no closure calls (`fib`, `leq`) do not move. Allocation, which load does not affect, on `ychr check typechecker/*.chr`: 18.03 GB → 17.90 GB (−0.7%), with wall time flat. So it is a small win where closures are called per list element and noise elsewhere.
  Measured 2026-10-09 by interleaving three rounds of a benchmark binary built from this change against one built from the parent commit (b415115), both on `make bench`'s `fib`, `guard`, `sum_list_test`, and `typecheck/pairs_library`. `fib` — arithmetic-recursive, so the heaviest user of the newly inlined operators — moves from a 374.4 µs median (371.8–377.2 µs) to 314.9 µs (314.6–318.3 µs), **−15.9%**, faster in 3 of 3 rounds; `guard` similarly from 3.880 µs (3.851–3.881 µs) to 3.274 µs (3.242–3.274 µs), **−15.6%**, 3 of 3; `typecheck/pairs_library` — whose solver leans on comparisons — from 126.4 ms (126.0–129.1 ms) to 120.5 ms (119.0–120.9 ms), **−4.7%**, 3 of 3, each side's own spread under 2.5%. `sum_list_test`, which barely touches arithmetic, is flat: 11.356 µs to 11.458 µs, +0.9%, inside this benchmark's documented run-to-run noise.

- **Macros** (`:- macro Head ---> [Goals].`, or `:- macro Name/N.` followed by top-level `Head ---> [Goals].` clauses): goal macros, a named abbreviation for a list of head constraints or body goals, pure term rewriting with no computation — the counterpart of `:- chr_expansion` in Sneyers et al., *Aggregates in CHR* (2007). A use is recognized by name and arity in goal positions only (a head conjunct, a body or disjunction-branch goal, a query goal) and replaced there before names are resolved; elsewhere a macro name is `MacroOutsideGoalPosition`, with `quote/1` and head/equation arguments exempt as opaque data. Every `_` in an argument becomes a fresh named variable, shared by every copy of that argument (`Macro.instantiateBody`, both macro kinds). See [docs/reference/macros.md](../docs/reference/macros.md) for the full specification. Declaration macros (`:- macro_decls`) are described below.
  The parser produces one `Parsed.MacroDef` (kind, name, arity, clauses) per macro: a one-line definition is a macro with one clause, and `Parser.groupMacroClauses` attaches each top-level clause (`ItemMacroClause`) to the `:- macro Name/N` declaration of the same key, wherever the clause is. A clause with no declaration is `UndeclaredMacroClause`, one for the key of a one-line definition becomes a second `MacroDef` that the renamer reports as `DuplicateMacro`, and `checkMacroClauseContiguity` mirrors the closed-function equation rule. A qualified head pattern with a variable part (`lib:F`) is the parser's unqualified `:` compound while a qualified argument written literally is a `Qualified` name, so `matchClause` matches the two part by part. A `MacroClause` keeps its head arguments as patterns and its body as the elements of the body list (`MalformedMacroBody` if it is not a proper list literal).
  Expansion is driven from the renamer itself (`YCHR.Internal.Rename`'s `renameBodyGoal` / `expandBodyUse` for bodies and query goals, `renameCon` / `expandHeadUse` for heads, `expandQueryGoalWith` for the single-goal entry points), at exactly the points that already decide whether a name is a goal position, rather than as a separate pass before Rename: the renamer's existing per-module visibility tables (mirrored for the macro namespace as `RenameCtx.macroDeclEnv` / `macroExportEnv` / `macroDefTable`, alongside `declEnv` / `exportEnv`, and a shared `RenameCtx.moduleImports` so the two namespaces' visibility functions don't each rebuild the per-module import list) already answer "is this name a macro, and whose," so a standalone pre-pass would duplicate them to no benefit. All three sites call one `expandMacroUse`, whose checks are `Macro.expandStep` (shared with declaration macros), which applies the depth limit (`MacroExpansionTooDeep`, 1000 nested uses), the size limit (`MacroExpansionTooLarge`: a budget of 100000 expansions per top-level use, kept in `Macro.MacroState` beside the freshening seed; after either limit, or after an expansion error in a nested use, the rest of that top-level use is abandoned silently so a branching recursion reports its error once), the repeat check (`MacroCycle`: the same macro reached again with arguments that are variants of each other, `Macro.isVariant`, after a cheap `termsSize` comparison), clause selection (`Macro.selectClause`: first clause whose head matches, by syntactic one-way matching on the arguments as written; `NoMatchingMacroClause` otherwise) and instantiation. The pure mechanics live in `YCHR.Internal.Rename.Macro`: `instantiateClause` is one pass over the selected body that substitutes the bound head variables (without descending into the arguments), freshens every other variable, and evaluates the construction primitives `'$compound'/2` and `'$atom'/1` innermost first (`MalformedMacroPrimitive` on a bad operand). A primitive that survives expansion, wherever it sits, is `MacroPrimitiveOutsideMacro` from `renameTerm`, `renameCon`, the head-pattern check or a reserved-name declaration. `RenameCtx.macroChain` (a list of `MacroUse`, innermost first) is threaded alongside, and every diagnostic raised while renaming expanded code carries it via `emitErrorIn` / `emitWarningIn`, rendered by `renderMacroChain` (via `Macro.renderExpansionChain`), which collapses runs of the same macro into one counted line and shows at most ten such lines plus one line counting the expansions left out; `Diagnostic` has a `context :: [Text]` field for this, rendered by `YCHR.Internal.Display.displayMsgWithSrcLoc` as indented lines after the message. Resolve, Desugar and the type checker have no per-goal provenance to extend this to, so the chain covers only expansion-time and Rename-time diagnostics on expanded code, not later phases.
  A use may expand to zero goals. A rule body or query whose goals all vanish becomes `true` (`orTrue`), as does a disjunction branch (`goalsToChain []`). In a head, `renameCon` returns `HeadItem`s, so that `renameHead` can tell a part emptied by expansion (`MacroEmptyHead`; a simpagation is never silently turned into a propagation) from one whose conjuncts were dropped after another error.
  Freshening — found and fixed before release, not a design choice left open — is keyed on a counter (`MacroState.nextSeed` in `YCHR.Internal.Rename.Macro`, threaded by a `StateT` layer of the renamer monad), not on the use site's `SourceLoc`. A `SourceLoc` (and the `PExpr` origin alongside it) is shared across a whole rule section — every goal of one body, every conjunct of one head carries the *section's* location, not its own (`YCHR.Internal.Parsed.Rule`) — so two uses of the same macro under one section, even plain siblings with no nesting involved, would instantiate their non-parameter variables to the identical fresh name and silently alias them: `:- macro inner(Y, R) ---> [helper(Y, Tmp), use(Tmp, R)].` used twice as `inner(X1, R1), inner(X2, R2)` in one body unified `R1` and `R2`'s two `Tmp`s together, a wrong-answer bug with no diagnostic. Caught by code review, confirmed by actually running the example above, and fixed by threading the counter (matching the gensym pattern `Desugar.hs`'s `freshVarName` and `Disjunction.hs`'s `__disj_N` counter already use in this codebase for the same kind of problem); pinned by the golden test `test/golden/macro_basic/fresh_var_scoping`.
  The single-goal entry points (`ychr run -g`, `gen-driver`, `YCHR.Run.runProgramWithGoal`, which parse a goal as exactly one `Constraint` rather than a conjunction) go through a separate, purely structural expansion loop, `YCHR.Internal.Rename.expandQueryGoalWith`: it does not call `renameTerm`, so a goal that was never a macro renames exactly once, at the same point it always did; one that fully collapses to a single goal is handed to the unchanged single-constraint path, and one that does not (several goals, or none) is rejected (`GoalRejection`'s `MacroNotSingleGoal`, YCHR-20013) with a hint toward the REPL or the multi-goal query API.
  **Declaration macros** (`:- macro_decls`) share `Parsed.MacroDef` with goal macros; `MacroDef.kind` (`GoalMacro` / `DeclMacro`) tells them apart, and the declaration sets the kind of its clauses. A declaration macro with a built-in directive's key (`Parser.builtinDirectives`) is `DeclMacroBuiltinDirective` (YCHR-15027). Uses are directives, so `YCHR.Internal.DeclMacro` expands them before conversion:
  - `compileModules` reads each user module's terms (`Parser.parseModuleTermsWith`), scans them for name, imports, exports and macros (`Parser.scanModuleTerms`, giving a `MacroScope`; libraries use their converted `Module`), then runs `expandAndConvert` per module.
  - A non-built-in directive must name a visible declaration macro (`UnknownDirective` 15024; `MacroKindMismatch` 20035 if it's a goal macro; `AmbiguousName` and the qualified-name errors otherwise).
  - Matching, limits and `Macro.instantiateBody` are shared with goal macros. Fresh variables use the `_decl_` prefix, so a goal macro inside a generated rule can't capture them.
  - Each element is checked for forbidden clauses (`MacroDeclsForbiddenClause` 15023, also checked on bodies as written), expanded if it's a nested use, or turned back into a p-expr (`termToPExpr`) at the outermost directive's location and passed to `Parser.convertSourceItems` with its `ExpansionStep` chain.
  - When a top-level use fails (limit hit, or any error in a nested use), the rest is skipped and its output dropped, so the error shows once.
  - Generated rules and equations keep the chain (`Rule.expansion`, `FunctionEquation.expansion`). The renamer puts it in `RenameCtx.declChain` and shows it after the goal-macro chain (`Macro.renderExpansionChain`). Conversion errors in generated clauses become `DeclMacroParseError`; all of these end up in `Error.DeclMacroErrors`.
  - `parseStdLib` expands library macros the same way, using each library's own imports.
  - In the renamer, `visibleMacroProviders` filters by kind, a goal-position name that only matches a declaration macro is `MacroKindMismatch` (`IsDeclMacro`), and `MacroNameCollision` only applies to goal macros.

- **Constraint-use checking** (`:- constraint_use fact(c/1), event(e/1), tell_only(t/1).`): a per-constraint policy on which rule-head positions — kept, removed, or neither — its occurrences may use. See [docs/reference/type-system.md §Constraint-use checking](../docs/reference/type-system.md#constraint-use-checking). The declaration is validated in Resolve (`checkConstraintUseDeclarations`: YCHR-16025 for a name/arity the module does not itself declare `:- chr_constraint`, YCHR-16026 for one named twice) and carried on `R.Program`/`D.Program` as `constraintUses`, a map holding only the non-`any` entries. The usage check is `YCHR.Internal.ConstraintUse.checkConstraintUse`, a pure walk over every rule head of the desugared program that reports one YCHR-45001 per offending occurrence. Like `YCHR.Internal.Exhaustiveness` it is an independent pass with its own error type and no dependency on the CHR-encoded checker. It is not run by `Compile.Pipeline` but next to the type checker by `YCHR.Internal.ProgramCheck.checkProgram`, which the CLI, the REPL, the playground and the golden harness call, so `--no-check` disables it with the rest of type checking. `library(search)` declares `alt/1` `tell_only`.

- **Aggregates** (`library(aggregates)`, `aggregate/4`, `argmin`/`argmax`/`takemin`/`takemax`): a rule-head conjunct that folds over every match of a goal. See [docs/reference/aggregates.md](../docs/reference/aggregates.md); its Implementation notes cover the compiler side (goal occurrences, the removal step, nested folds). The type checker types every position (type-system.md §Aggregates). Each plain aggregate's goal, `Element` and nested aggregates are checked at a level of their own inside the enclosing one — a level is a scope path, so sibling aggregates never share one — rigids record their level (`solver.chr` `rigid/3`), and checks carry theirs in their `ctx` (`diag.chr` `lvl/2`): evidence at level `k` pins only level-`k` rigids and merges them only into rigids of the same or an enclosing level, so what a goal match proves stays inside the aggregate. A shared variable gets an inner copy linked one way to the outer one (`solver.chr` `link_unify`); one inner rigid linked to two outer ones is YCHR-60015. A link to a known type is made right after the conjunct that matches the variable (`goal_conjs_check`), a merge after the whole goal, so a goal's own guards can pin its rigids first. After solving, `escape_check` reports an inner rigid still free in `E`, `R` or a bound name as YCHR-60014. A goal that can never match is the warning YCHR-20106. A selection's goal is checked twice: once like extra heads, once at a new level inside for the key's `'<'`/`'>'` check; like a head's, the bounds of its first check are ambient after it (`agg_check` returns the scope that follows the aggregate). `library(aggregates)` is typed accordingly: `count`, `collect`, `exists` and `\+` are polymorphic, `min`/`max` carry a `requiring` bound, and `fsum`/`fprod`/`favg` are the float folds (`sum`/`prod`/`avg` stay int-only). Pinned by the `aggregates_typed_*` goldens. The five aggregate-form keys (`aggregate/4` and the four selection names) and the goal guard `?/1` are reserved: a constraint, function or goal macro declared at one of them is YCHR-20043 (`Rename.ReservedAggregateName`); declaration macros and other arities stay legal, and so do data constructors at the aggregate-form keys. A data constructor at `?/1` is YCHR-20043 too, since an unqualified use of it would read as the guard. Pinned by the `aggregates_reserved_decl` and `aggregates_reserved_other_arity` goldens.

- **Labelled fields** (`point(x :: X, y :: Y)` in a `:- chr_type`, and `get_field/2`, `set_field/3`, `new_record/2`): see [docs/reference/language.md §Labelled fields](../docs/reference/language.md#labelled-fields). The parser stores a constructor's arguments as `ConFields` (`Positional` or `Labelled`, all or none) and adds the `::` operator (`xfx 200`). The renamer resolves a label against the constructors visible in the module (`RenameCtx.visibleConstructors`) and writes it as `m:ctor::lab`; `new_record` becomes the positional term there. Resolve turns `get_field`/`set_field` into calls of a getter and a setter it adds for every labelled argument (`YCHR.Internal.Fields`), each typed from the declaration, with one `panic` equation per other constructor of the type (no `_` catch-all, so an unbound argument still soft-fails a guard). Their names (`get_field(ctor__::lab)`) hold `__`, which no atom can, so they can't clash with a user function or with each other. So the type checker, the VM compiler and both backends see only ordinary functions. All accessors are generated, used or not, so a query can call them without query-time code generation.

- **Web playground**: the whole compiler — front end, VM compiler, the Haskell interpreter and the optional type checker — built to WebAssembly by MicroHs and Emscripten behind a static page with a program editor and a REPL (`playground/`, built by `make playground-wasm`; see [`docs/how-to/web-playground.md`](../docs/how-to/web-playground.md)). This is a *host* for the existing compiler, not the JavaScript backend listed as outstanding: no target code is generated, and the compiler runs as MicroHs-compiled WASM. The page reaches it through five `foreign export ccall` entry points (`ychr_pg_init`, `_compile`, `_query`, `_check`, `_free`) that take and return UTF-8 C strings carrying a `status\n\npayload` response envelope — the payload being the CLI's own text, ANSI colours included (plus a "Loaded N constraint(s)" line after a successful reload, which no CLI command prints). The logic behind them is `playground/YCHR/Playground.hs`, which is FFI- and browser-free and is also driven by a native harness (`playground/Main.hs`), so the bridge is tested without emscripten; `test/playground/` asserts the native harness and the WASM module against one shared expectation table. The module is built with `-sINVOKE_RUN=0`: JavaScript calls `mhs_init()` and then the exports, the flow MicroHs's own `tests/ForExp.hs` uses. Emscripten is the only way MicroHs can emit WASM (it shells out to a C compiler), and it is fetched into a gitignored `.emsdk/` rather than vendored. The standard library and the compiled checker are built into the module from the `make resources` output (`generated/`, the same modules the MicroHs `ychr` uses), so the page parses no library and compiles no checker. Type checking stays behind its own button because each press runs the checker in a fresh CHR session (about 4 s in WASM, about 5.5 s the first time); `Reload` and goals behave like `--no-check`, and compile with `includeStdlib = False` as the CLI does, so the checker sees the program rather than the standard library.

## Work Remaining

The following components have not yet been implemented:

- **Optimizations**: Implement the optimizations listed above, at the appropriate stage. Of the profiling-driven interpreter items under "Haskell Interpreter Performance", item 2 was kept while items 1 and 4 were tried and discarded on measurement; item 3's `CallExpr` half was kept, its `HostCall` half was tried twice and discarded on measurement (`MICROHS_PERFORMANCE.md` §7C.7), and the `evaluables`/`callables` keys behind `is` and `'$call'` are what remains open.
- **JavaScript backend**: Translate VM programs to JavaScript code.
- **JavaScript runtime**: Implement logical variables, compound terms, constraint store, propagation history, reactivation queue, and iterators in JavaScript.
- **Testing**: Test suite covering individual components and end-to-end execution of standard CHR programs (leq, Fibonacci, Dijkstra, RAM simulator, etc.).


## Golden Tests

Golden tests verify end-to-end correctness by compiling a CHR program, running one or more goals, and comparing the results against expected output files. Each test lives in its own directory under `test/golden/<name>/`.

A test directory contains:

- One or more `.chr` files. All `.chr` files in the directory are compiled together via `compileFiles`, so a test can exercise multi-file programs (imports, exports, cross-module visibility). Goals are module-qualified, so the harness does not need to designate a "main" file.
- Any number of cases, of the three kinds below.

**Positive cases** are pairs of `<case>.goal` and `<case>.expected` files. For each pair, the harness runs the goal via `runProgramWithGoal`, formats the resulting bindings with `prettyBindings`, and asserts equality with the `.expected` file (which uses `K = V` format, one binding per line, sorted alphabetically, `_`-prefixed variables omitted). A directory may contain any number of pairs.

**Compilation-negative cases** are bare `<case>.error` files (no matching `.goal`) containing a YCHR error code (e.g., `YCHR-20002`). For each one, the harness asserts that compilation (or type-checking) fails with a message containing that code. A directory of compilation-negative cases has no `.goal` files.

**Goal-negative cases** are pairs of `<case>.goal` and `<case>.error` files: compilation and program-level type-checking must succeed, and *preparing or running the goal* must throw an error whose message contains every non-empty line of the `.error` file. The first line is conventionally the `YCHR-NNNNN` code; later lines pin a phrase from the actual error text, since a code like `YCHR-60001` covers every runtime error. This is how one directory mixes passing and failing goals over the same program — see `test/golden/mode_boundness_guard/`.

Files with extensions outside `{.chr, .goal, .expected, .error}` are ignored, so per-test READMEs are fine. Subdirectories inside a test directory are ignored.

Discovery rules (enforced by `test/YCHR/GoldenTest.hs`):

- A directory must contain at least one `.chr` file, and at least one `.goal` or `.error` file.
- Every `.goal` must be paired with exactly one of `.expected` (positive) or `.error` (goal-negative); an unpaired `.goal` or `.expected` is an error.
- A directory containing any `.goal` file may not also contain a bare `.error`: it could not be told apart from a compilation-negative case.

Test IDs are nested: a test directory `strings/` with cases `concat_basic.goal` and `len_basic.goal` produces `Golden.strings.concat_basic` and `Golden.strings.len_basic` in tasty (and `test_scheme_golden[strings-concat_basic]`, `test_scheme_golden[strings-len_basic]` in pytest).

Golden tests run on both the Haskell interpreter (`cabal test`) and the Scheme backend (`python3 -m pytest test/scheme/`). The Scheme harness only runs positive cases. Run both with `make test`.

The Scheme harness compiles each test directory's `.chr` files once per session and reuses the emitted library for every case in that directory. Its per-case `gen-driver` call passes `--no-check`, because the compile call already type-checks the same files: type errors still fail the compile step, and compile- and goal-level warnings are still reported and still gated by `--Werror`.

To add a new golden test, create a directory under `test/golden/`, drop the `.chr`, `.goal`, and `.expected` files into it, and the test is picked up automatically.

### Scheme backend skip lists

Some tests pin behavior that the Scheme runtime does not (yet) match — typically because it keys its prelude host-call table by `(name, arity)` where the Haskell registry keys by name alone (so a host call at an arity no primitive provides reports a different error). The Scheme harness in `test/scheme/test_golden.py` provides two skip mechanisms so a divergent case does not block `make test`:

- `HASKELL_ONLY` — a set of test-directory names. Every case in those directories is skipped on the Scheme backend.
- `HASKELL_ONLY_CASES` — a set of `(test_dir, case_name)` pairs for finer control when only some cases in a directory diverge.

Both sets are intended as a compatibility bridge, not a permanent exclusion: an entry should be removed once the Scheme runtime is updated to match. Adding to either set requires a comment explaining why the case diverges.


## References

- Van Weert, P., Wuille, P., Schrijvers, T., & Demoen, B. "CHR for Imperative Host Languages." K.U.Leuven. (The primary reference for the compilation scheme and optimizations.)
- Duck, G.J., Stuckey, P.J., García de la Banda, M., & Holzbaur, C. "The refined operational semantics of Constraint Handling Rules." ICLP '04. (Defines ωr.)
- Schrijvers, T. "Analyses, optimizations and extensions of Constraint Handling Rules." PhD thesis, K.U.Leuven, 2005. (Comprehensive treatment of CHR compilation.)
- Frühwirth, T. "Constraint Handling Rules." Cambridge University Press, 2009. (Definitive CHR reference.)
