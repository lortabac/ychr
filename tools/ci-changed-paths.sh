#!/bin/sh
#
# Decide which CI jobs a change can affect.
#
# Every job in .github/workflows/ci.yml is gated on one of the outputs this
# script prints, so a change runs the checks it can break and nothing else.
# The default is always "everything": a path the mapping below does not know,
# a base commit that was not fetched, a diff git refuses to compute — each of
# those pick every job. That way a gap in the mapping costs a slow CI run,
# never a skipped check.
#
# Usage, which is how the `changes` job runs it:
#
#   BASE=<commit the change is measured against> HEAD=<commit> \
#     tools/ci-changed-paths.sh >> "$GITHUB_OUTPUT"
#
# BASE is the pull request's base commit or, on a push, the commit that was
# there before; HEAD is what is being tested. With neither set every job is
# selected, so a bare run in a checkout does the conservative thing.
#
# The keys printed are the `changes` job's outputs, one per line, `true` or
# `false`. Keep them in sync with that job's `outputs:` and the `if:` of the
# job each one gates.

set -eu

# The outputs, in the order the workflow's jobs appear.
KEYS="format build package haskell scheme cli static bench microhs"

selected=" "
all=no

base=${BASE:-}
head=${HEAD:-}

if [ -z "$base" ] || [ -z "$head" ]; then
  all=yes
elif ! git rev-parse --git-dir >/dev/null 2>&1; then
  all=yes
elif ! git cat-file -e "$base^{commit}" 2>/dev/null; then
  # The base is not in this clone. A shallow fetch is the usual reason.
  all=yes
fi

pick() {
  case " $selected " in
  *" $1 "*) ;;
  *) selected="$selected$1 " ;;
  esac
}

pick_all() {
  for key in $KEYS; do
    pick "$key"
  done
}

# Map one changed path to the jobs it can affect. The first matching case
# wins, so the narrow patterns come before the wide ones: a `.md` under
# `test/golden/` is test data, not documentation, and `bench/Main.hs` is
# matched by `*.hs` before it ever meets `bench/scheme/*`.
classify() {
  case $1 in
  # CI itself and the make targets every job runs. Nothing here is safe to
  # treat as unrelated.
  .github/* | Makefile | tools/*)
    pick_all
    ;;

  # The Haskell build. Anything that compiles or is compiled into the
  # package can affect any job, the MicroHs build included — it compiles
  # the same library and embeds the same `*.chr` resources.
  *.hs | *.cabal | cabal.project | src/* | app/* | embed/* | codegen/* | generated/*)
    pick_all
    ;;
  libraries/* | typechecker/*)
    pick_all
    ;;

  # Programs, expectations and fixtures the suites read. `static` rides along
  # because the link check walks every markdown file in the tree, so it also
  # notices one of these being renamed out from under a link.
  test/scheme/*)
    pick scheme
    pick static
    pick package
    ;;
  test/repl/* | test/stlc/* | test/typecheck/* | test/playground/*)
    pick cli
    pick static
    pick package
    ;;
  test/docs/* | test/style/*)
    pick static
    pick package
    ;;
  # Anything else under `test/` — the shared conftest, the golden data
  # `cabal test` and both benchmark suites read — can move any suite.
  test/*)
    pick haskell
    pick scheme
    pick cli
    pick static
    pick bench
    pick package
    ;;

  # The Scheme runtime. GHC compiles none of it and MicroHs none either, but
  # every generated program runs on it, and `test/repl/test_chez.py` points
  # YCHR_SCHEME_LIB_DIR at it. The link from dev-docs can rot with it, hence
  # `static`.
  scheme/*)
    pick scheme
    pick bench
    pick cli
    pick static
    ;;

  # The Scheme benchmark programs and harness. `dev-docs/BENCHMARKS.md` links
  # to both, and they ship in the sdist.
  bench/scheme/*)
    pick bench
    pick static
    pick package
    ;;

  # The playground page. Only the playground suite reads it, it ships in the
  # sdist, and `docs/how-to/web-playground.md` links to it. The bridge beside
  # it is Haskell, matched above.
  playground/*)
    pick cli
    pick static
    pick package
    ;;

  # The example programs: `stlc-typechecker` compiles them, the suites read
  # them, and `examples/stlc/*.hs` are component sources of the sdist.
  examples/*)
    pick build
    pick haskell
    pick cli
    pick static
    pick package
    ;;

  # Prose. The docs suite link-checks every markdown file; README.md and
  # CHANGELOG.md also ship in the sdist.
  docs/* | dev-docs/* | *.md | LICENSE)
    pick static
    pick package
    ;;

  # Unrecognised: assume it matters everywhere.
  *)
    all=yes
    ;;
  esac
}

if [ "$all" = yes ]; then
  pick_all
else
  files=$(git diff --name-only "$base" "$head") || all=yes
  # An empty diff is not "nothing to check": it means the two commits are the
  # same tree, so the base we were given does not describe this change. Select
  # everything rather than run nothing.
  [ -n "$files" ] || all=yes
  while IFS= read -r path; do
    [ -n "$path" ] || continue
    classify "$path"
  done <<EOF
$files
EOF
  [ "$all" = no ] || pick_all
fi

for key in $KEYS; do
  case " $selected " in
  *" $key "*) printf '%s=true\n' "$key" ;;
  *) printf '%s=false\n' "$key" ;;
  esac
done
