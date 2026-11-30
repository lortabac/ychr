# Known Bugs

This document tracks known correctness bugs in the YCHR implementation
that have not yet been fixed. Entries are concrete (file:line, code
snippet, repro) so they can be picked up as standalone tasks.

Entries that carry an agreed fix plan have the owner's decisions already
made. A later session can implement straight from the "Fix sketch",
without re-asking what to do. Line numbers are approximate (the file has
moved since).

Remove entries from this file when the underlying bug is fixed.

The entry below came out of the review of the `is` walker rewrite
(2026-11-28).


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
