# YCHR Roadmap

YCHR is a work in progress. This page tracks what is implemented and
what is planned.

## Frontend

- [x] Parser (Prolog-compatible CHR syntax)
- [x] Renaming (module-qualified constraint names)
- [x] Resolution (module flattening, declaration-kind validation)
- [x] Desugaring
- [x] User-defined functions (pattern-matching equations with guards)
- [x] Lambdas and function references
- [x] Macros, goal and declaration (see [macros.md](reference/macros.md))
- [x] Labelled fields
- [x] Dynamic tells (`tell/N`, `tell_list/N`)

## Compiler

- [x] Head Normal Form transformation
- [x] Occurrence numbering
- [x] CHR-to-VM compilation (refined operational semantics)
- [x] VM serialization
- [x] Early drop
- [x] Backjumping
- [ ] Loop-invariant code motion
- [ ] Join ordering
- [x] Late storage
- [ ] Late allocation
- [ ] Guard simplification
- [ ] Set semantics
- [x] Passive occurrences (subsumption/symmetry; see
      [passive-occurrences.md](../dev-docs/passive-occurrences.md))
- [ ] Propagation history elimination
- [ ] Delay avoidance (done for inert constraint types only)
- [ ] Memory reuse
- [x] Keyed `'$call'` dispatch (a callables dispatch table plus a
      closure-apply VM construct, mirroring the evaluables table used
      by `EvalIs`)
- [x] Function inlining
- [ ] Rule unfolding (investigation: the correctness conditions of
      Tacchella, Gabbrielli, Meo, 2007, *Unfolding in CHR* are stated
      for the abstract semantics and need adaptation to the refined
      semantics — occurrence order and propagation history)

## Type checker

- [x] Gradual type system core (see [type-system.md](reference/type-system.md))
- [x] Bounded polymorphism
- [x] Exhaustiveness checking for functions over algebraic types
- [x] Guard-derived type evidence — rigid variables at function
      equations and rule-head occurrences, the `GuardMatch`,
      `GuardEqual` and refinement-predicate evidence forms, and the
      inaccessible-branch warning (`YCHR-20104`); see
      [type-system.md](reference/type-system.md)
- [x] Refinement-predicate declaration mechanism — the `refining`
      clause on a function signature; nothing in the checker keys off
      a function name any more
- [x] Constraint-use checking (`:- constraint_use`)
- [ ] Opt-in warning pass flagging doomed uses of `any`-typed values
      via refinement predicates (bug finding only; never errors)

## Backends

- [x] Haskell interpreter
- [x] Scheme backend
- [x] Scheme runtime
- [x] Scheme libraries for `chr_type`s (`ychr scheme-types`)
- [ ] JavaScript backend
- [ ] JavaScript runtime
- [ ] Native closure representation (represent closures as host
      closures behind the closure-apply VM construct, removing the
      dispatch-table lookup)

## Runtime

Haskell and Scheme, unless noted.

- [x] Logical variables with unification
- [x] Constraint store
- [x] Per-argument store indexes for `Foreach` index conditions —
      the paper's *Indexing* optimization, built on demand per
      constraint type; see
      [PROJECT.md](../dev-docs/PROJECT.md#constraint-store-implementation)
- [x] Propagation history
- [x] Reactivation queue
- [x] Selective constraint reactivation
- [x] Step limits (`--max-fires`, `--max-calls`; Haskell only)
- [x] Store introspection capabilities
- [ ] Meta-programming capabilities

## REPL

- [x] Prolog-style queries
- [x] Live sessions
- [x] Info queries (`:info`, which reports the declared type)
- [x] Tracing
- [x] Chez backend for queries (`--repl-backend=chez`)

## Web playground

The whole compiler — front end, VM compiler, interpreter and type
checker — compiled to WebAssembly by MicroHs and Emscripten, behind a
page with a program editor and a REPL. See the
[how-to](how-to/web-playground.md).

- [x] MicroHs/Emscripten build of the library and a bridge
      (`foreign export ccall` entry points returning text responses)
- [x] Editor + REPL page with Reload and Typecheck
- [x] Native harness and headless WASM test sharing one expectation table
- [ ] Live sessions (`:begin`) in the page
- [x] Standard library and compiled type checker built into the module
- [ ] Web Worker, so a long compile does not block the page
- [ ] Editor with syntax highlighting and in-place diagnostics

## Testing

- [x] Unit tests (parser, renamer, desugarer, runtime components)
- [x] Golden tests
- [x] End-to-end tests
- [ ] Comprehensive test suite

## Benchmarking

- [x] Interpreter benchmarks
- [x] Scheme runtime benchmarks (in-process, on both Guile 3 and Chez
      Scheme; see [BENCHMARKS.md](../dev-docs/BENCHMARKS.md))
- [ ] JavaScript runtime benchmarks
- [ ] Compiler benchmarks

## Extensions

- [x] Opt-in search (`library(search)`): choice points resolved at
      quiescence over the `alt/1` primitive, reached from a rule body
      through the disjunction operator `;` or through `choose/2`, with
      `between/3` labeling a closed integer interval one value at a
      time. Solutions are fetched with `solve/1`, `findall/2` or the
      iterator `fold_solutions/4`, over which `forall/3` and `find_n/3`
      are derived; `fail/0` abandons a branch, and `try_unify/2` is
      Prolog's `=`, which fails one rather than raising. Both
      runtimes; no VM changes. See the
      [search specification](reference/search.md).
- [x] Aggregates, as described in Sneyers, Van Weert, Schrijvers,
      Demoen, 2007. *Aggregates in CHR*: the core form, the predefined
      aggregates, selection aggregates, nested aggregates, goal
      occurrences, the removal step and their typing. See the
      [aggregates specification](reference/aggregates.md).
- [ ] Rule priorities

## Standard library

- [x] `lists`, `pairs`, `maybe`, `strings`, `files`, `state`, `meta`,
      `chr`, `aggregates`, `search` (see [`libraries/`](../libraries/))

## Tooling

- [ ] Formatter
- [ ] LSP server

## Development

- [ ] MicroHs compatibility. `mcabal build` builds the library and the
      `ychr` CLI, and the binary's commands run against resources
      decoded at build time by `make resources`; CI builds the same
      target on pushes to `master` and on pull requests, when the
      change can affect it (the `microhs` job), from
      the pinned environment `make mhs-install` provides, without
      running any tests. The divergences that remain are tracked in
      [dev-docs/MICROHS_GAPS.md](../dev-docs/MICROHS_GAPS.md), and the
      performance work in
      [dev-docs/MICROHS_PERFORMANCE.md](../dev-docs/MICROHS_PERFORMANCE.md).
