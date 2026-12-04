# Haskell Style Guide

This guide documents the Haskell conventions used in YCHR. It mostly codifies
practices already universal in `src/`; treat the rules as defaults with
rationale, not as obligations. Deviating is fine when there's a reason — but
the reason should be explicit (a comment or a `Note`).

For project architecture, see `PROJECT.md`.

## Simplicity over cleverness

Prefer direct, easy-to-read code over abstractions that pay off only in
hypothetical futures. If DRY would make a piece of code substantially harder to
follow, accept some duplication. If achieving full type safety requires types
that obscure intent, give up some safety in exchange for clarity.

The yardstick is whether a reader new to the module can follow the code without
chasing several layers of indirection. Three similar lines side by side beat a
clever combinator that nobody will reach for again.

## Laziness is only an optimization

Laziness may skip work nobody needs, like a lazy `CompiledProgram` field
that only some callers force. Correctness must never depend on it: if
you made every field and binding strict, the program should still give
the same results, just slower. So don't let a thunk hide an error, a
loop that never ends, or a side effect. Decide what gets reported or run
in the callers, not by whether a thunk gets forced.

## Make invalid states unrepresentable

Shape data types so they encode the business logic and its invariants as
precisely as the type system allows. A constructor that cannot occur, a field
that is always `Just`, a list that is never empty — each is an invariant the
type system can carry for you instead of the reader. Prefer sum types over
booleans-plus-conventions, non-empty containers over "list, but never empty",
and dedicated variants over sentinel values.

This rule yields to *Simplicity over cleverness*. When a precise encoding
demands types that obscure intent — deep GADT machinery, type-level tricks,
phantom indices that every call site has to thread — give up the precision and
fall back to a looser type with a comment naming the invariant.

## Named, unique data types

Prefer `newtype` over naked types for identifiers and semantic scalars.
Examples in the codebase: `ConstraintType`, `RuleId`, `Name`, `Label`,
`OccurrenceNumber`, `HeadPosition`, `PartnerIndex`. The wrapping costs nothing
at runtime and turns a slip like passing a head position where an occurrence
number is expected into a type error.

Prefer records over tuples for product types. Field names act as inline
documentation, and adding a field later doesn't break call sites that pattern
match on shape. Tuples are reasonable for genuinely structural pairs (e.g., a
local zip), not for domain values.

## Records use bare field names

`OverloadedRecordDot`, `NoFieldSelectors`, and `DuplicateRecordFields` are
enabled globally in `ychr.cabal`. Field names are bare and unprefixed; access
is via `x.field`. Two records in the same module can share a field name;
that's the whole point of the extension trio.

Do not prefix field names with an abbreviation of the type (e.g. `cArgs`).

## No partial record selectors

A record field must be defined for every constructor of its type. Sharing a
field across only some alternatives of a sum makes its projection partial:
GHC's `-Wincomplete-record-selectors` (in `-Wall` from 9.14) flags the access
site, and the projection throws at run time on the alternatives that lack the
field. Give each alternative its own single-constructor record and match the
constructor before projecting from the payload, as
`YCHR.Internal.Parsed.Declaration` does. `-Wpartial-fields` catches the
definition itself, but the build does not enable it, so the rule is on the
author.

## Track effects with `transformers`

The runtime is a single concrete monad — `type Chr = ReaderT SessionEnv IO`
defined in `src/YCHR/Internal/Runtime/Monad.hs`. `SessionEnv` is a record of `IORef`s
(unification counter, constraint store, propagation history, reactivation
queue, call stack, procedure map) plus immutable session-level fields
(host-call registry, export maps). Everything that runs against a session
is `Chr a`. Because `Chr` is `MonadIO`, callers can freely interleave
`liftIO` for raw IO — file handles, IORefs not living in `SessionEnv`, etc.

For pure passes (diagnostics, fresh-name supply, accumulating output) use
plain transformers — `StateT`, `ReaderT`, `WriterT` from `Control.Monad.Trans.*`.
**Use the CPS variant** `Control.Monad.Trans.Writer.CPS` for `Writer` —
the strict and lazy variants leak space.

Multiple layers stack concretely (no mtl): e.g. the renamer stacks a
`StateT` (macro state) over two `Writer`s, one for warnings over one for
errors (`Rename` in `src/YCHR/Internal/Rename.hs`), with `emitWarningIn`
and `emitError` each lifting to their own layer.
Give the stack a type alias and one named helper per lift you need,
rather than sprinkling `lift`s at use sites.

If a function is genuinely pure, leave it pure — wrapping pure
computations in a monad for uniformity adds noise without payoff.

## Errors as data

Each compilation pass defines its own error ADT — `ParseValidationError`,
`RenameError`, `DesugarError`, `CompileError`, and so on. Failures are reported
through `Either` or the pass's `Writer` accumulator, never thrown as exceptions.
This keeps the type signature honest about what a pass can return and lets
callers handle errors structurally.

Reserve exceptions (and `error`) for genuinely unexpected runtime failures —
broken invariants, impossible cases — not for predictable user-facing
problems.

## Documentation

Every public definition gets a Haddock `-- |` comment explaining what it is
and, where non-obvious, why it exists. Comments should explain rationale and
constraints; don't restate what the type signature already says.

For decisions that span multiple definitions, use GHC-style notes:

```haskell
{- Note [Reactivation queue ordering]

The reactivation queue is FIFO so that constraints affected by the same
`Unify` are dispatched in the order they were registered as observers...
-}
```

Anchor a `Note [Title]` in one module and reference it from others:

```haskell
-- See Note [Reactivation queue ordering] in YCHR.Internal.Runtime.Reactivation.
```

This keeps long-form rationale in one place and avoids the same paragraph
drifting out of sync across modules.

Describe the present system only. We don't care about how it got to this point;
we only care about how it works now.
However you can add historical notes sparingly, to avoid reproposing failed or rejected attempts.

## Module hygiene

Every module has an explicit export list. Organize exports and internal
helpers with Haddock section comments (`-- * Types`, `-- * Operations`,
`-- * Internal`). The export list is the module's public contract; reading it
should answer "what does this module offer" without scrolling the body.

Use qualified imports for container and utility modules:

```haskell
import Data.IntMap.Strict qualified as IntMap
import Data.Sequence qualified as Seq
import Data.Text qualified as T
```

Open imports are reserved for modules whose names are part of the codebase's
shared vocabulary (the project's own AST modules, etc.).

## Mind compilation times

Avoid features that pay a large compile-time cost unless the payoff is clear.
`Generic` and `DeriveGeneric` are absent from `src/` for this reason (except
the opt-in `src/ghc/YCHR/Convert/Generic.hs`); reach
for explicit instances or small helper functions instead.

Avoid type families.

## Formatting

`ormolu` is the canonical formatter, with default settings. Run it before
committing:

```
make format
```

Keep lines to roughly 90 characters or fewer. `ormolu` does not enforce a
limit, but `make test-style` fails above 95. Break long expressions,
signatures, and
comments before they wrap. The only acceptable exception is an unusually long
literal (a URL, a fixture string, a generated identifier) that cannot be split
without harming readability.

## Natural language

Keep the style simple, concise and natural. No heavy AI style.
Imagine you are a lazy programmer who wants to minimize typing.
