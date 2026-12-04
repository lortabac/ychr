# CHR Compiler for Dynamically-Typed Procedural Languages

## Project Overview

YCHR compiles Constraint Handling Rules (CHR) for dynamically-typed
procedural languages. The surface language is standard CHR with
Prolog-compatible syntax. The compiler is written in Haskell and
compiles CHR to an abstract VM, which is interpreted in Haskell or
compiled to Scheme.

The compilation scheme follows Van Weert, Wuille, Schrijvers, and
Demoen, "CHR for Imperative Host Languages" (K.U.Leuven): a basic scheme
based on the refined operational semantics (ωr) plus a catalogue of
optimizations.

Where to look for what:

- The language: [docs/reference/language.md](../docs/reference/language.md)
  and the other pages under `docs/reference/`.
- The VM (instructions, serialization, runtime contract):
  [docs/reference/vm.md](../docs/reference/vm.md).
- What is done and what is planned: [docs/roadmap.md](../docs/roadmap.md).
- Invariants the types don't enforce: [INVARIANTS.md](INVARIANTS.md).
- The Scheme runtime ABI and backend gaps:
  [SCHEME_BACKEND_GAPS.md](SCHEME_BACKEND_GAPS.md).

This page covers the architecture, the design decisions and the
implementation notes that have no better home.


## Architecture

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
  (planned)
```

### Frontend

- **P-Expr Parser** (`YCHR.Internal.PExpr`): a generic,
  operator-table-driven Prolog term parser. Reads source text into flat,
  dot-terminated, source-annotated terms.
- **DeclMacro** (`YCHR.Internal.DeclMacro`): expands `:- macro_decls`
  uses on those terms, so conversion only sees the generated clauses.
- **Parser** (`YCHR.Internal.Parser`): converts each term into the
  surface AST (`YCHR.Internal.Parsed`).
- **Collect** (`YCHR.Internal.Collect`): resolves the transitive
  library-import closure and rewrites every import into a uniform
  `CollectedModule`.
- **Rename** (`YCHR.Internal.Rename`): qualifies names. Goal macros
  (`:- macro`) expand here, at each goal position.
- **Resolve** (`YCHR.Internal.Resolve`): flattens modules into one
  program, validates declaration kinds, and turns each `Term` in
  expression position into a typed `Resolved.Expr` (`VarExpr`,
  `CtorExpr`, `CallExpr`, `ApplyExpr`, `FunRefExpr`, `LambdaExpr`,
  `HostExpr`, …). The call-vs-constructor decision is made once, here;
  later phases dispatch on `Expr` constructors. `Term` stays the value
  type for the surface, the DSL, pretty-printing, the runtime bridge and
  head/equation patterns.
- **Desugar** (`YCHR.Internal.Desugar`): produces the desugared AST
  (`YCHR.Internal.Desugared`), which is what the type checker sees.
- **TypeCheck** (optional): see [Type checker](#type-checker).
- `Compile.Pipeline` then runs lambda lifting (lambdas become top-level
  `__lambda_N` functions, free variables as extra parameters),
  disjunction lowering (`Desugar/Disjunction.hs`) and function inlining
  (`Desugar/Inline.hs`), in that order.

Goal arguments are renamed before they are evaluated, whether the goal
came from text or was built by the host (`YCHR.Convert`, `YCHR.DSL`).
`Run.prepareGoalTerm` runs `Rename.renameQueryArgsWith` over them, so a
bare reference to an exported data constructor becomes `Mod:name` and
matches the compiled head patterns. `runProgramWithGoalDSL` is the choke
point for host-built goals; `runGoalConstraint` takes goals already
prepared. The renaming environment is built once per program
(`CompiledProgram.queryRenameEnv`).

### CHR-to-VM Compiler

`YCHR.Internal.Compile`. See [Compilation Scheme](#compilation-scheme).

### Backends and runtimes

A backend translates the VM program to target code, which runs against a
target-specific runtime. The runtime provides logical variables,
compound terms, the constraint store, the propagation history, the
reactivation queue and recursion management. Logical variables and
compound terms are opaque to the VM.

- Haskell interpreter: `src/YCHR/Internal/Runtime/`.
- Scheme: `src/YCHR/Internal/Backend/Scheme.hs`, runtime in
  `scheme/ychr/`.

The compiler itself can also be hosted in a browser: MicroHs and
Emscripten build it to WebAssembly for the playground (`playground/`).
That generates no target code, so it is unrelated to the planned
JavaScript backend.


## Abstract VM

The VM is a small imperative language, a Haskell AST
(`src/YCHR/Internal/VM/Types.hs`). It is the complete interface between
compiler and runtime: the compiler never emits calls to runtime
functions by name. It has three kinds of callable:

1. **VM instructions** for everything the runtime provides (store,
   unification, terms, …).
2. **`CallExpr`**: calls to compiler-generated procedures.
3. **`HostCall`**: calls to host-language functions.

Expressions are split by kind in the types: `ValExpr`, `IdExpr`
(constraint identifiers) and `BoolExpr`.

[docs/reference/vm.md](../docs/reference/vm.md) is the specification:
every statement and expression, the program header (the evaluables,
callables and tellables dispatch tables, the inert types), the
s-expression format and the runtime contract. It uses the s-expression
names (`tell-term`); the Haskell constructors (`TellTerm`) are in
`VM/Types.hs` and the mapping in `VM/SExpr.hs`.


## Key Design Decisions

### Unification Semantics

- **`Unify` (tell)**: Prolog `=`. Binds variables, returns
  success/failure, pushes affected constraints onto the reactivation
  queue.
- **`Equal` (ask)**: Prolog `==`. No mutation. Two distinct unbound
  variables are not equal.

Guards use `Equal` and bodies use `Unify`, because a failing guard must
not leave half-done bindings.

### Reactivation Model

1. `Store` registers the constraint as an observer of every unbound
   variable reachable from its arguments, nested ones included.
2. When `Unify` binds a variable, the runtime pushes its live observers
   onto the reactivation queue and moves them onto the unbound variables
   of the new value.
3. The compiler emits `DrainReactivationQueue` to dispatch each queued
   constraint to its `activate_c` via `reactivate_dispatch`.

This is *Selective Constraint Reactivation* (paper §5.3). The blanket
`reactivate_all` of §5.1–5.2 is not generated.

### Delay Avoidance

Implemented for one case. A constraint type is
*inert* when its `activate_c` runs no occurrence procedure (no
occurrences, or only passive ones). The compiler lists the inert types
in the program header and neither runtime registers observers for them.
This is what keeps a deep search's rule-less choice points (`search:alt`)
off every variable's observer list.

### Recursion Optimizations Belong to Backends

The VM uses plain procedure calls. Each backend prevents stack overflow
in its own way (trampolining, TCO, an explicit stack).

The Scheme backend uses `call/cc` for early return only where a `Return`
is really non-local (trapped inside a `Foreach` or
`DrainReactivationQueue` body). Otherwise a procedure compiles to a
plain value-producing expression: `call/cc` on every call makes
non-tail recursion quadratic. `Break` and `Continue` get a `call/cc` at
the owning loop, only when the body names the label.

### Constraint Store Implementation

Indexing is delegated to the runtime. A `Foreach` gives a constraint
type and argument conditions; the runtime finds the matches.

The Haskell store (`src/YCHR/Internal/Runtime/Store.hs`) is a map from
constraint type to an append-only sequence of suspensions. A kill only
clears `alive`. When the dead outnumber the live, the next store of that
type swaps in a compacted sequence and drops the type's index.

Indexes (`YCHR.Internal.Runtime.Index`):

- `indexablePositions` (`YCHR.Internal.VM.Index`) reads the
  `(type, argument position)` pairs that some `Foreach` condition names.
  Only those are indexed.
- A suspension is filed under a ground key only if the argument was
  ground when stored. Otherwise it goes into the position's non-ground
  fallback set, which every lookup scans.
- The candidate list is a superset of the matches, in store order. The
  per-candidate condition check still decides.
- A type is indexed only once its bucket reaches `indexThreshold`.
- With several usable conditions, the loop is driven by the one with the
  fewest candidates.
- A condition is evaluated eagerly at loop entry only if it is total
  (`YCHR.Internal.VM.Index.nonRaising`).

The Scheme runtime does the same (`scheme/ychr/store.sls`), with the
index positions emitted into the generated library.


## Compilation Scheme

### Head Normal Form

All head arguments become distinct variables; implicit equalities become
explicit guards.

```
leq(X, X) <=> true.
```

becomes:

```
leq(X, X1) <=> equal(X, X1) | true.
```

Function equation patterns use the same machinery.

### Occurrence Numbering

Top-to-bottom, right-to-left, as in ωr. Removed occurrences are tried
before kept ones in the same rule.

### Generated Procedures

- **`tell_c`**: creates a suspension and calls `activate_c`. It does not
  store it (Late Storage, paper §5.3): `Store` is emitted before a
  non-empty rule body that keeps the active constraint, and at the end
  of `activate_c`. `Store` is idempotent.
- **`activate_c`**: tries the occurrence procedures in order and returns
  as soon as one reports the constraint dead (early drop).
- **`occurrence_c_j`**: the j-th occurrence of `c`. Returns `true` if the
  active constraint was dropped.
- **`reactivate_dispatch`**: one per program. Calls the `activate_c` of
  a suspension's type.

### Occurrence Procedure Structure

1. Iterate over partner candidates with `Foreach` and index conditions.
2. Read partner fields with `FieldArg` / `FieldType`.
3. Check that ids differ with `BNot (BIdEqual ...)`, only for partners
   whose types can coincide (ids are never reused).
4. Check the head equalities (`BEqual`), then the user guard, in
   separate `If`s.
5. Check the propagation history (`BNotInHistory`, propagation rules
   only).
6. Fire: `AddHistory`, `Kill` the removed constraints, run the body.
7. After the body, check `BAlive` for the active constraint (early drop)
   and the partners (backjumping, via `Continue`).

### Body Execution

- A CHR constraint becomes a `CallExpr` of its `tell_c`.
- A built-in tell (`Unify`) becomes the VM instruction followed by
  `DrainReactivationQueue`.
- A host statement becomes a `HostCall`.
- `=` does not evaluate its operands; they are lowered through
  `compileTerm . exprToTerm`.

### Optimization placement

Status is in the [roadmap](../docs/roadmap.md). This table says where
each optimization of the paper belongs.

| Optimization | Stage |
|--------------|-------|
| Loop-Invariant Code Motion | Compiler |
| Indexing | Runtime (via `Foreach` conditions) |
| Join Ordering | Compiler |
| Set Semantics | Compiler (may need VM support) |
| Early Drop | Compiler |
| Backjumping | Compiler (via `Continue`) |
| Non-Robust Iterators | Runtime |
| Late Storage | Compiler |
| Late Allocation | Compiler |
| Propagation History Maintenance | Runtime |
| Propagation History Elimination | Compiler |
| Guard Simplification | Compiler |
| Passive Occurrences | Compiler (see [passive-occurrences.md](passive-occurrences.md)) |
| Selective Constraint Reactivation | Runtime (observers) |
| Delay Avoidance | Compiler |
| Memory Reuse | Runtime / backend |
| Recursion Optimizations | Backend |


## Haskell Interpreter Performance

The interpreter does not run the VM AST. It runs its own AST where every
local is a per-procedure integer slot and every `CallExpr` target is
resolved to a procedure index (`YCHR.Internal.Interpreter.Slots`). The
phase is pure and total, derived lazily once per compiled program
(`CompiledProgram.slotProgram`). The environment is one mutable array
per call. The VM keeps names because the code-generating backends want
them. See `INVARIANTS.md` for the invariants.

Four profiling-driven items have been tried. Don't redo the discarded
ones without new evidence:

1. Interning names and keying the hot maps by id: **discarded**. It
   needed a second AST and did not move the benchmarks.
2. Slot-indexed locals: **kept** (the phase above).
3. Resolving call targets at compile time: `CallExpr` **kept**;
   `HostCall` tried twice and dropped (`MICROHS_PERFORMANCE.md` §7C.7);
   the `evaluables` / `callables` keys are open.
4. One traversal in the argument accessors (`getArg`, `suspArg`, …):
   **discarded**. Slower than `length` + `!!`, which inline.

Lessons: a `-fprof-auto` profile inhibits inlining, so use it for shares
and not for absolute costs. Profile shares have not predicted benchmark
results. Judge with `make bench` (`typecheck/pairs_library` stands in
for the type checker), interleaving rounds of the two builds on one
machine. The MicroHs side is in
[MICROHS_PERFORMANCE.md](MICROHS_PERFORMANCE.md).


## Implementation Notes

User-facing behaviour is in the reference docs. These notes only say
where things live and what is not obvious from the code.

### Public API

`YCHR` (`src/YCHR.hs`) re-exports the common compile-and-query surface.
The supported modules are `YCHR`, `YCHR.DSL`, `YCHR.Convert`, `YCHR.Run`,
`YCHR.Types` and the GHC-only `YCHR.Convert.Generic`. `YCHR.Internal.*`
is exposed only for the CLI, tests and benchmarks.

### Embedded resources

The library embeds nothing. It takes the parsed standard library
(`StdLib`, from `parseStdLib`) and the compiled type checker
(`SessionInput`) as inputs, so it has no Template Haskell dependency.

- GHC components that want a self-contained binary (the `ychr`
  executable, tests, benchmark, `stlc` example) compile `embed/`, which
  splices `libraries/*.chr` and `typechecker/*.chr`.
- MicroHs has no Template Haskell. Its `ychr` compiles
  `src/mhs/YCHR/Embedded.hs`, backed by modules that `make resources`
  generates into `generated/`.
- `YCHR.Internal.Resources` is the on-disk loader for embedders.

### Type checker

The checker is a CHR program under `typechecker/`. The Haskell side is
`src/YCHR/Internal/TypeCheck.hs` (entry points and diagnostic decoder)
plus `TypeCheck/{Encode,Render,Error,Compiled}.hs`.

| File | Role |
|------|------|
| `ast.chr` | The encoded AST. A matched pair with `Encode.hs`. |
| `diag.chr` | Diagnostic vocabulary, report constraints, warning suppression. |
| `env.chr` | Declaration environment. |
| `pure.chr` | Checks that need no solver. |
| `solver.chr` | Types, the meet table, overload resolution, bounds, guard evidence. |
| `skel.chr` | Slot skeletons and variable collection. |
| `walk.chr` | Declaration facts and the rule, equation and goal walks. |
| `main.chr` | The two entry points. |

- List traversals use `library(lists)` / `library(pairs)` higher-order
  functions instead of hand-rolled recursion. That costs speed and was
  chosen for readability.
- The class-function overload search is one `run_chr_session_ep/1` per
  equation over a `;` chain of attempts. The declaration facts are
  `copy_term`ed once per equation before they enter the search.
- The gensym counters are `library(state)` keys.

`YCHR.Internal.ProgramCheck` runs three checks, so `--no-check`
disables all of them: the type checker, exhaustiveness
(`YCHR.Internal.Exhaustiveness`, a Haskell pass, Maranget's algorithm)
and constraint use (`YCHR.Internal.ConstraintUse`, a Haskell pass).

### Search

`libraries/search.chr` plus `src/YCHR/Internal/Runtime/{Search,Trail}.hs`.
[search.md](../docs/reference/search.md) specifies the driver, the trail
and commits.

- `alt/1` is an ordinary constraint with no rules. The driver forks the
  session, runs to quiescence, takes the oldest live `alt` told since
  the fork and tells its alternatives in turn. Nothing is captured, so
  neither the VM nor the `Chr` monad knows about search.
- `choose/2`, `between/3`, `forall/3` and `find_n/3` are derived in CHR.
- `;` is lowered by `Desugar/Disjunction.hs`, after the type checker has
  seen each branch in place: every disjunct becomes its own constraint
  and the node becomes an `alt` tell.
- `SessionEnv.trail` is `Nothing` outside a search, so an ordinary
  program pays a field read and a branch per variable or flag write.
- `findChoice` scans from a per-branch cursor, and `enqueueObservers`
  drops dead ids. Together with `alt` being inert this makes a search
  path linear in its depth.
- `run_chr_session/1` is the same driver on a fresh session, with a
  runtime-error catch around it.
- The Scheme store is mutable, so there every store, index and history
  write is trailed instead of snapshotted.

### Keyed `'$call'` dispatch

A dynamic call compiles to `ApplyClosure`, resolved through the
*callables* table (`Compile.buildCallables`), keyed by
`CallableKey {functor, identity, arity}`. The functor in the key stops a
data term from dispatching. The declared arity is needed because one
identity can name several functions (`call/2`, `call/3`).
`maxCallArity = 10` is only the surface limit (YCHR-16022).

### Dynamic tells

The renamer rewrites a `tell` whose goal is written literally into the
plain goal. Everything else becomes `D.BodyTellDynamic` and then the
`TellTerm` statement. The *tellables* table is built from
`R.Program.nameVisibility`, one scope per module that tells dynamically,
so a program without dynamic tells has an empty table. The origin-less
second tier exists for the prelude's `tell_list/N`, which is handed
goals its own module cannot name. A query's dynamic tell does not use
the table; it resolves against every module's exports
(`Runtime.Goal.tellGoalConstraint`).

Known difference from a static tell: a term built by `=` or by a
function has its atoms and constructor heads canonicalized as data. In
a module that declares a data constructor with a constraint's name, the
built term names the constructor, so a dynamic tell of it misses.

### Function inlining

`YCHR.Internal.Desugar.Inline`, on the desugared AST. The VM and the
backends don't know it exists. Candidates are keyed by name and arity.
A call site silently keeps the call when substitution could change what
is evaluated, when, or how often. The function's own procedure is always
compiled, since `fun name/arity`, `'$call'` and `is` still need it.

### Macros

Specified in [macros.md](../docs/reference/macros.md), including the
pipeline placement.

- Goal macros expand inside the renamer (`expandMacroUse`), which
  already knows what a goal position is and which names are visible.
  The pure mechanics are in `YCHR.Internal.Rename.Macro`.
- Fresh variables are keyed on a counter (`MacroState.nextSeed`), not on
  the use site's `SourceLoc`: a location is shared by a whole rule
  section, so two sibling uses would alias their variables.
- Declaration macros share `Parsed.MacroDef` (`kind` tells them apart)
  and the matching, limits and instantiation code.

### Aggregates

See [aggregates.md](../docs/reference/aggregates.md), "Implementation
notes", for the compiler side, and type-system.md §Aggregates for the
typing.

### Labelled fields

The renamer resolves a label to `m:ctor::lab`, and `new_record` to the
positional term. Resolve generates a getter and a setter function per
labelled argument (`YCHR.Internal.Fields`), used or not, so later phases
and both backends see only ordinary functions.

### Scheme backend

`SCHEME_BACKEND_GAPS.md` holds the runtime ABI.

- A generated library exports a session thunk and, per exported
  constraint, the aliases `module:name/arity` and (when unique)
  `name/arity`.
- CHR lists are native Scheme lists. Other compounds are flat records.
- `ychr scheme-types` (`Backend/SchemeTypes.hs`) writes constructors,
  predicates and accessors for a module's types.
- `ychr repl --repl-backend=chez` keeps the query front end in Haskell.
  `Scheme.generateQuery` renders one expression per query and a
  persistent Chez process (`scheme/ychr/repl-server.scm`) evaluates it.

### Web playground

`playground/`, built by `make playground-wasm`. The page calls five
`foreign export ccall` entry points that take and return UTF-8 strings.
The logic is `playground/YCHR/Playground.hs`, which is FFI-free and also
driven by a native harness (`playground/Main.hs`); `test/playground/`
checks both against one expectation table. See
[web-playground.md](../docs/how-to/web-playground.md).


## Golden Tests

Golden tests compile a CHR program, run goals and compare the results
with expected output. Each test is a directory `test/golden/<name>/`
holding:

- One or more `.chr` files, compiled together. Goals are
  module-qualified, so there is no "main" file.
- Any number of cases, of three kinds.

**Positive cases** are `<case>.goal` + `<case>.expected`. The harness
runs the goal and compares the bindings (`K = V`, one per line, sorted,
`_`-prefixed variables omitted).

**Compilation-negative cases** are bare `<case>.error` files holding a
YCHR error code. Compilation or type checking must fail with a message
containing it. Such a directory has no `.goal` files.

**Goal-negative cases** are `<case>.goal` + `<case>.error`. The program
must compile and check, and preparing or running the goal must throw an
error containing every non-empty line of the `.error` file. The first
line is usually the code; later lines pin a phrase of the message.

Other extensions and subdirectories are ignored.

Discovery rules (`test/YCHR/GoldenTest.hs`):

- A directory needs at least one `.chr` file and at least one `.goal` or
  `.error` file.
- Every `.goal` is paired with exactly one of `.expected` or `.error`.
- A directory with a `.goal` may not hold a bare `.error`.

Test ids are nested: `Golden.strings.concat_basic` in tasty,
`test_scheme_golden[strings-concat_basic]` in pytest.

The tests run on the Haskell interpreter (`cabal test`) and on the
Scheme backend (`python3 -m pytest test/scheme/`, positive cases only).
`make test` runs both. The Scheme harness compiles each directory once
and passes `--no-check` to the per-case `gen-driver` call, since the
compile call already type-checked the files.

### Scheme backend skip lists

`test/scheme/test_golden.py` has two skip sets for cases the Scheme
runtime does not match yet:

- `HASKELL_ONLY`: test-directory names.
- `HASKELL_ONLY_CASES`: `(test_dir, case_name)` pairs.

Each entry needs a comment saying why, and should go once the Scheme
runtime catches up.


## References

- Van Weert, P., Wuille, P., Schrijvers, T., & Demoen, B. "CHR for Imperative Host Languages." K.U.Leuven. (The compilation scheme and optimizations.)
- Duck, G.J., Stuckey, P.J., García de la Banda, M., & Holzbaur, C. "The refined operational semantics of Constraint Handling Rules." ICLP '04. (Defines ωr.)
- Schrijvers, T. "Analyses, optimizations and extensions of Constraint Handling Rules." PhD thesis, K.U.Leuven, 2005.
- Frühwirth, T. "Constraint Handling Rules." Cambridge University Press, 2009.
