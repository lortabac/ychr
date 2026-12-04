# YCHR

A Constraint Handling Rules (CHR) compiler with multiple backends. The
surface language is standard CHR with Prolog-compatible syntax,
extended with Erlang-style user-defined functions. The compiler is
written in Haskell and lowers programs to a small abstract VM, which
can be interpreted directly or translated to Scheme.

The compilation algorithm follows Van Weert, Wuille, Schrijvers, and
Demoen (2008), *CHR for Imperative Host Languages*.

## Example

```prolog
:- module(order, [leq/2]).
:- chr_constraint leq/2.

reflexivity   @ leq(X, X) <=> true.
antisymmetry  @ leq(X, Y), leq(Y, X) <=> X = Y.
idempotence   @ leq(X, Y) \ leq(X, Y) <=> true.
transitivity  @ leq(X, Y), leq(Y, Z) ==> leq(X, Z).
```

```sh
$ ychr repl examples/leq.chr
ychr> leq(X, Y), leq(Y, X).
X = Y,
Y = X.
ychr>
```

## Status

Work in progress. The Haskell interpreter and Scheme backend are
working; the JavaScript backend and most of the optimization catalogue
from the paper are not yet implemented. See the
[roadmap](https://github.com/lortabac/ychr/blob/master/docs/roadmap.md)
for the full status.

## Install

Requires GHC 9.6+ and Cabal 3.4+.

```sh
cabal install ychr
```

To build from a checkout instead:

```sh
make build
make install
```

## Quick start

```sh
ychr repl file.chr                   # interactive REPL (Prolog-style queries)
ychr run -g 'constraint(args)' file  # run a single constraint as the goal
ychr check file.chr                  # type-check only
ychr compile -t scheme -d out file.chr
```

Every command but `check` takes `--no-check` to skip the optional type
checker (program and goal checks).

`make test` runs the test suites (it also needs `python3` with `pytest`,
and Guile 3) and `make bench` the benchmarks; see
[CI.md](https://github.com/lortabac/ychr/blob/master/dev-docs/CI.md) and
the [benchmarks guide](https://github.com/lortabac/ychr/blob/master/dev-docs/BENCHMARKS.md).

Compiling to Scheme emits code that imports the YCHR Scheme runtime
(`(ychr runtime)` and friends). That runtime lives in
[`scheme/`](https://github.com/lortabac/ychr/tree/master/scheme)
in this repository and is **not** shipped with the Hackage package, so
`-t scheme` currently requires a source checkout — see the
[Scheme REPL guide](https://github.com/lortabac/ychr/blob/master/docs/how-to/scheme-repl.md).

## Documentation

- **New to CHR?** Start with the
  [tutorials](https://github.com/lortabac/ychr/tree/master/docs/tutorials).
- **Already know CHR?** Go to the
  [language reference](https://github.com/lortabac/ychr/blob/master/docs/reference/language.md).

### More

- [Full index](https://github.com/lortabac/ychr/blob/master/docs/README.md)
  of the user docs.
- [How-to guides](https://github.com/lortabac/ychr/tree/master/docs/how-to):
  host functions, embedding in Haskell, the Scheme REPL, the web
  playground.
- [Reference](https://github.com/lortabac/ychr/tree/master/docs/reference):
  type system, macros, search, REPL, Haskell API, abstract VM.
- [What is CHR?](https://github.com/lortabac/ychr/blob/master/docs/explanation/what-is-chr.md)
- [Standard library](https://github.com/lortabac/ychr/tree/master/libraries)
- [Roadmap](https://github.com/lortabac/ychr/blob/master/docs/roadmap.md)
- [Contributor docs](https://github.com/lortabac/ychr/tree/master/dev-docs),
  starting with
  [PROJECT.md](https://github.com/lortabac/ychr/blob/master/dev-docs/PROJECT.md)
  (architecture and compilation scheme).

## License

BSD-3-Clause
