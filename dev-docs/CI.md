# Continuous integration

[`.github/workflows/ci.yml`](../.github/workflows/ci.yml) runs on every push to
`master` and on every pull request. Two things keep it quick: a job runs only
when the change can affect it, and every job restores caches instead of
building the world from scratch.

`make test` is still the whole local suite; nothing below is a way to test less
before merging.

## Which jobs run

The `changes` job diffs the branch against its base — the pull request's base
commit, or on a push the commit that was there before — and classifies each
changed path. Its outputs gate every other job:

| Changed | Jobs that run |
| --- | --- |
| `src/`, `app/`, `embed/`, `codegen/`, `generated/`, `libraries/`, `typechecker/`, any `*.hs`, `*.cabal`, `cabal.project` | all |
| `scheme/` | `test-scheme`, `test-cli`, `bench`, `lint` |
| `test/golden/`, the shared `test/conftest.py` | every suite job, `bench`, `package` |
| one suite's directory, say `test/repl/` | that suite's job, `lint`, `package` |
| `docs/`, `dev-docs/`, `*.md`, `LICENSE` | `lint`, `package` |
| `examples/` | `build`, `test-haskell`, `test-cli`, `lint`, `package` |
| `bench/scheme/` | `bench`, `lint`, `package` |
| `playground/` (the page, not its `.hs`) | `test-cli`, `lint`, `package` |
| `Makefile`, `tools/`, `.github/` | all |

The mapping is [`tools/ci-changed-paths.sh`](../tools/ci-changed-paths.sh), a
plain `sh` script with no dependencies, so it can be run by hand:

```sh
BASE=$(git rev-parse origin/master) HEAD=$(git rev-parse HEAD) \
  tools/ci-changed-paths.sh
```

Any path it does not recognise, any run whose base commit was not fetched (the
`changes` job asks for the full history with `fetch-depth: 0`, so this only
happens when a fetch fails), and any empty diff selects every job. A hole in
the mapping costs a slow run, never a skipped check, so the mapping is free to
be conservative.

`lint` shows up in most rows because the markdown link check walks every `.md`
in the tree and so notices a file any other change renamed. It is the cheapest
job by far.

## The jobs

- **`changes`** — the classifier above, and nothing else. All it needs is a
  checkout with the full history.
- **`lint`** — ormolu, plus the two suites that read the tree as text
  (`make test-static`: the markdown link check and the line-length rule).
  No compiler, no build.
- **`build`** — compile-only, on every GHC in the matrix. Keep the matrix in
  sync with `tested-with` in [`ychr.cabal`](../ychr.cabal).
- **`package`** — `cabal check`, then build, test and haddock the sdist.
- **`test-haskell`** — `make resources` and `make resources-check` (the codegen
  end-to-end check), then `make test-haskell`.
- **`test-scheme`** — `make test-scheme-all` on Guile 3.0.9 (`ubuntu-24.04`;
  `ubuntu-latest` ships 3.0.11, whose compiler segfaults on the Scheme store's
  index loop).
- **`test-cli`** — `make test-cli`: the REPL, the stlc example, the type
  checker and the playground harness.
- **`bench`** — `make bench GUILE=guile-3.0`, on the same pinned Guile.
- **`microhs`** — `make mhs-install`, then `make mhs-build`.

The suite jobs are grouped by the toolchain they need, and each group has a
`make` target, so a red job has a one-word equivalent locally: `make
test-scheme-all`, `make test-cli`, `make test-static`.

A new test suite is invisible to CI until it appears in one of those group
targets. That is the only place the list lives.

## Caches

Every job that compiles starts with
[`.github/actions/setup-toolchain`](../.github/actions/setup-toolchain/action.yml),
which installs GHC and cabal and restores four caches (`package` takes three
of them: its build happens in `/tmp`):

- the GHC installation (`~/.ghcup`), keyed by GHC version;
- the cabal store, keyed by the cabal files — compiled dependencies, so an
  unchanged dependency set is not rebuilt;
- the Hackage index, which is what `cabal update` downloads — skipped only on
  an exact key hit, i.e. while the cabal files are unchanged;
- `dist-newstyle`, keyed by job and commit with an open `restore-keys` prefix:
  a run restores the tree its own last run saved and saves the one it ends
  with. Cabal decides what to rebuild from content hashes rather than
  timestamps, so a restored tree of unchanged sources costs nothing — even a
  checkout that re-stamps every file gets `Up to date` — and only the
  components a commit touched reach the compiler at all. Inside such a
  component GHC's own check is timestamp-based, so it rebuilds whole.

`microhs` adds two of its own, `~/.mcabal` and `dist-mcabal`.

These are caches, never sources of truth. A stale or wrong entry costs time;
cabal and mcabal recheck what they were handed and rebuild whatever does not
match the working tree.

## Keeping it in sync

- the `build` matrix and `tested-with` in `ychr.cabal`;
- the `ghc` default in
  [`action.yml`](../.github/actions/setup-toolchain/action.yml), which is the
  primary compiler every other job uses, together with the `package` and
  `microhs` jobs' pinned versions and the `test-scheme`/`bench` `runs-on`;
- the ormolu `pattern` in the `lint` job, the `format` target in the
  [`Makefile`](../Makefile), and the reminder in [`AGENTS.md`](../AGENTS.md);
- the classifier's keys, the `changes` job's `outputs:` and each job's `if:`;
- a test suite, its group target in the Makefile, and the job that runs it.
