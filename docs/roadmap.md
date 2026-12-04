# YCHR Roadmap

YCHR is a work in progress. This page tracks what is implemented and
what is planned.

## Frontend

- [x] Parser
- [x] Renaming
- [x] Resolution
- [x] Desugaring
- [x] User-defined functions
- [x] Lambdas and function references
- [x] [Macros](reference/macros.md)
- [x] Labelled fields
- [x] Dynamic tells
- [x] Dynamic evaluation of terms

## Compiler

- [x] Head Normal Form transformation
- [x] Occurrence numbering
- [x] CHR-to-VM compilation
- [x] VM serialization
- [x] Early drop
- [x] Backjumping
- [ ] Loop-invariant code motion
- [ ] Join ordering
- [x] Late storage
- [ ] Late allocation
- [ ] Guard simplification
- [ ] Set semantics
- [x] Passive occurrences
- [ ] Propagation history elimination
- [ ] Delay avoidance (partial)
- [ ] Memory reuse
- [x] Keyed dispatch of dynamic calls
- [x] Function inlining
- [ ] Rule unfolding

## Type checker

See [type-system.md](reference/type-system.md).

- [x] Gradual type system
- [x] Bounded polymorphism
- [x] Exhaustiveness checking
- [x] Guard-derived type evidence
- [x] Refinement predicates
- [x] Constraint-use checking
- [ ] Opt-in warnings for doomed uses of `any`-typed values

## Backends

- [x] Haskell interpreter
- [x] Scheme backend
- [x] Scheme runtime
- [x] Scheme libraries for CHR types
- [ ] JavaScript backend
- [ ] JavaScript runtime
- [ ] Native closure representation

## Runtime

Haskell and Scheme, unless noted.

- [x] Logical variables with unification
- [x] Constraint store
- [x] Store indexes
- [x] Propagation history
- [x] Reactivation queue
- [x] Selective constraint reactivation
- [x] Step limits (Haskell only)
- [x] Store introspection

## REPL

- [x] Prolog-style queries
- [x] Live sessions
- [x] Info queries
- [x] Tracing
- [x] Chez backend for queries

## Web playground

The compiler built to WebAssembly, behind a page with an editor and a
REPL. See the [how-to](how-to/web-playground.md).

- [x] WebAssembly build
- [x] Editor and REPL page
- [x] Tests
- [x] Built-in standard library and type checker
- [ ] Live sessions
- [ ] Web Worker
- [ ] Syntax highlighting and in-place diagnostics

## Testing

- [x] Unit tests
- [x] Golden tests
- [x] End-to-end tests
- [ ] Comprehensive test suite

## Benchmarking

- [x] Interpreter benchmarks
- [x] Scheme runtime benchmarks
- [ ] JavaScript runtime benchmarks
- [ ] Compiler benchmarks

## Extensions

- [x] [Search](reference/search.md)
- [x] [Aggregates](reference/aggregates.md)
- [ ] Rule priorities

## Standard library

- [x] Bundled libraries (see [`libraries/`](../libraries/))

## Tooling

- [ ] Formatter
- [ ] LSP server

## Development

- [ ] MicroHs compatibility (builds; see
      [MICROHS_GAPS.md](../dev-docs/MICROHS_GAPS.md))
