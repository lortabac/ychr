# Project: YCHR

## Project description

An efficient CHR compiler with multiple backends.
See @dev-docs/PROJECT.md

## Resources

- `dev-docs/` contains contributor-oriented documentation:
  `PROJECT.md` (architecture and design), `STYLE.md`
  (Haskell style conventions), `CI.md` (what each CI job runs,
  what gates it and what it caches), and the paper this compiler
  is based on.
- `docs/` contains user-facing documentation: language
  reference, VM specification, type system specification,
  and roadmap.

## Reminders

After a task is completed:

- Format the Haskell code base with `make format` (ormolu over `src`,
  `embed`, `app`, `codegen`, `test`, `bench`, `examples` and
  `playground` — CI checks the same set).
- Run the test suites with `make test`.
- Ask a reviewer agent to review the changes.
- Make sure the documentation and the implementation are in sync.
- Run the benchmarks with `make bench`.
