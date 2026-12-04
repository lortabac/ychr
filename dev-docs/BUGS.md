# Known Bugs

Known correctness bugs that are not fixed yet. Entries are concrete
(file:line, code snippet, repro) so they can be picked up as standalone
tasks.

When an entry has an agreed fix plan, the owner's decisions are already
made: implement straight from the "Fix sketch" without re-asking what
to do. Line numbers are approximate (the file has moved since).

Remove an entry when its bug is fixed.

The `is` entry came out of the review of the `is` walker rewrite
(2026-11-28). The stale-text entry came out of the prose pass
(2026-12-04).


## `is` on a cyclic term does not terminate

**Documented claim.** None: `docs/reference/language.md:1036-1083` does
not say what `is` does with a cyclic value. `resolveValue` documents the
same limitation for its own walk
(`src/YCHR/Internal/Runtime/Search.hs:654-656`: "Does not terminate on a
cyclic term (unification has no occurs check), like `copyTerm` and
`collectVars`").

**Test.**

    :- module(cyc, [go/1, type(pair/2)]).
    :- chr_type pair(A, B) ---> pair(A, B).
    :- chr_constraint go/1.
    go(R) <=> X = pair(X, 1), R is X.

    ychr run --show-bindings -g 'cyc:go(R)' cyc.chr

**Expected.** Termination — the value cannot be walked, and `resolveValue`
says so for its own walk.

**Actual.** The run never returns: no answer, no error, killed by hand
after 20 s. Nothing bounds the depth.

**Notes.** Unification has no occurs check, so `X = pair(X, 1)` builds a
one-cell cycle, and both walkers recurse into the argument values without
a visited set (`src/YCHR/Internal/Runtime/Interpreter.hs:1214`
`deepEvalValue`, `scheme/ychr/runtime.sls:337` `deep-eval-value`).

The rewrite that taught the walker to rebuild constructor terms made this
reachable for every cycle. Before it, a cycle under an evaluable functor
hung too, but a constructor-headed one failed immediately with
`is: functor is not evaluable`, so the cheapest cycles — the ones with a
constructor at the top — used to be errors.

**Fix sketch.** Not decided. Either detect the cycle during the walk (a
visited set keyed by variable or term identity, or a depth cap that
raises the runtime's general error), or document the limitation in the
`is` section as `resolveValue` does in its own comment.


## Stale or wrong comments and docs

Small text problems, none changes behaviour. They can be fixed in one
go. In each case the code is right and the text is not, unless noted.

- `src/YCHR/Internal/Compile/Passive.hs:21-25` says the never-stored
  source is deferred "without Late Storage". Late Storage is
  implemented, as the note at line 250 of the same file says. Give the
  real reason, as `dev-docs/passive-occurrences.md` does: the analysis
  is not written yet.
- `src/YCHR/Internal/Backend/Scheme.hs:95-96` and
  `src/YCHR/Internal/Backend/SchemeDriver.hs:65` say the mangled
  `tell_*` procedures are not exported. `exportClause`
  (`Scheme.hs:142-145`) exports them for the Chez REPL.
- `src/YCHR/Internal/Runtime/Monad.hs:156` says the interpreter's locals
  live in its own `ReaderT` over an `IORef`. `InterpM`
  (`src/YCHR/Internal/Runtime/Interpreter.hs:227`) is a flat newtype
  over `Env -> Chr`, on purpose not a `ReaderT`, and the locals are in
  an array.
- `src/YCHR/Internal/VM/Types.hs:9-16`: the architecture sketch lists
  the JavaScript backend as if it existed. It is planned.
- `dev-docs/INVARIANTS.md:906`: the heading cites
  `Session.hs:122-151` for `withCHRExtra`, which is at line 179. Lines
  122-151 are `mkSessionInput`. Other line ranges in that file may have
  drifted too.
- `dev-docs/MICROHS_PERFORMANCE.md:662` says "the 0.15 s above"; the
  table row at line 650 says 0.14 s.
- `libraries/lists.chr:79-83` says `head/1`, `tail/1` and `nth/2` stay
  untyped because source cannot raise a runtime error. The prelude
  exports `panic/1` (`libraries/prelude.chr:314`). Either the reason is
  stale and the functions can be typed, or the comment needs the real
  reason.
- `typechecker/diag.chr:82` mentions "the old checker". Nothing else
  does. Say which diagnostics get `no_unit`.
- `docs/reference/type-system.md:2668-2672` (Soundness, property 2)
  says more precise types "can only add errors" and then that adding
  annotations "never breaks a working program". One of the two is
  wrong.
- `docs/how-to/web-playground.md:6-8`: "Nothing runs on a server — only
  the runtime libraries the page loads do, and both are plain files".
  "both" refers to nothing, and the sentence half-contradicts itself.
- `test/golden/string_ordering/test/golden/string_ordering_mixed/string_ordering_mixed.chr`
  is a stray nested copy: `test/golden/string_ordering_mixed/` exists
  and the harness ignores subdirectories. Delete it.
