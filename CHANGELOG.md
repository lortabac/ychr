# Revision history for ychr

## Unreleased

- `library(meta)` has `print_store/1` and `write_store_to_list/1`, which
  report only the constraints a filter term unifies with
  (`print_store(c(_))`); a ground filter argument goes through the store
  index where the type is indexed.
- Web playground: a goal now prints the constraints left in the store
  after its bindings, and the offered `examples/` programs end with
  goals to try.
- New prelude functions `string_to_int/1` and `string_to_float/1`; text
  that is not a number literal is a runtime error.
- New `library(strings)` function `string_split/2`, which keeps the
  empty pieces; an empty separator is a runtime error.
- New bundled library `files`: `read_file/1` and `write_file/2` read and
  write a whole file as a UTF-8 string.
- A bare atom under `quote(...)` is no longer arity-checked, so
  `quote(box / 1)` works even when a constructor is called `box`.
- The MicroHs pin is now upstream `7e1f4f1f` (`mhs` 0.17.2.0), which
  makes the MicroHs `ychr` about 20–27 % faster on checker-heavy runs.
- `make mhs-build` now gives `mhs` a 2M stack (`MHS_STACK`), and the
  playground is linked with a 16 MB WASM stack.
- New `--max-fires N` and `--max-calls N` on `ychr run`, `ychr repl` and
  `:trace` stop a runaway query with a `YCHR-60001` error that reports
  the last 20 events and the rules that fired most.
- **Breaking:** `runGoalConstraint`, `runGoalConstraintWithStore`,
  `runPreparedGoal` and `runPreparedGoalWithStore` take a `Limits`
  first; pass `noLimits` for the old behaviour.
- `:trace` prints `fire` for every rule and `guard failed` or `guard
  delayed (unbound)` (the new `-e guard` kind), and `kill` names the
  constraint it removed; the VM's s-expression format is version 4.
- `is` on a variable bound to a compound whose functor names no function
  or host call now returns the compound with its arguments walked,
  instead of raising.
- `is` now calls a nullary function reached through a variable, so a
  name declared as one is no longer data under `is`: `X = nl, R is X`
  writes a newline and binds `'()'`.
- The `'$call'` arity check (YCHR-16022) now counts applied arguments,
  so `'$call'(F)` reports 0 and the range is 1 to 10.
- The exhaustiveness check (YCHR-20103) is now part of type checking, so
  `--no-check` turns it off, and `compileModules`/`compileFiles` no
  longer return `ExhaustivenessWarnings`.
- Web playground: the standard library and the compiled type checker are
  built into the WASM module (start-up ~2 s → ~0.01 s), so `make
  playground-wasm` now needs GHC and cabal.
- `ychr scheme-types`: names keep `-` and the other R6RS identifier
  characters (`make-vhc-core`, not `make-vhc__u2d__core`), and the
  schema is now version 2.
- Store: when a type's dead constraints outnumber its live ones, the
  next store of that type drops them; the Scheme runtime's
  `kill-constraint` now takes the session, `(kill-constraint s susp)`.
- Store index: a rule lookup with several ground conditions on indexed
  arguments now uses the one with the fewest candidates
  (`test/golden/bench_index_two_keys` with 40000 facts: 94 s → 1.3 s).
- Scheme backend: an indexed rule lookup reads the index in place
  instead of copying its candidates (`leq_closure` on Chez: −12% time).
- New prelude function `unifiable_with_occurs_check/2`: like
  `unifiable/2`, but `X` vs `f(X)` is `false`.
- Scheme backend: equal floats now unify (`X = 1.5, X = 1.5` used to
  fail).
- `ychr compile -t scheme` and `ychr gen-driver` take `--import SPEC`
  (repeatable), an R6RS import set added to the generated code.
- New labelled constructor fields (`point(x :: X, y :: Y)`), read and
  updated with `get_field/2` and `set_field/3` and built with
  `new_record/2`.
- **Breaking:** `get_field`, `set_field` and `new_record` are now
  reserved names, and `::` is a built-in operator (`xfx 200`).
- **Breaking:** the `library(pairs)` constructor is now `pair/2`; it
  used to be `kv/2`.
- A lambda bound with `=` no longer keeps a `quote(...)` wrapper in its
  value, so it prints like one bound with `is`.
- Under MicroHs, `ychr compile -d` into a path that cannot be created
  now names the directory that failed, as under GHC.
- **Breaking:** a type named `,` is now `YCHR-20016`, like `fun` and
  `->`.
- A qualified data constructor at the wrong arity (`a:foo(1, 2)` for
  `foo/1`) is now a constructor-arity error (`YCHR-20102` warning,
  `YCHR-60008`), not `YCHR-20009`.
- **Breaking:** a qualified data constructor as a head conjunct,
  aggregate goal or body goal is now `YCHR-20051`; it used to be
  accepted and do nothing.
- A `requiring` list with more than one bound must put each bound in
  parens; without them only the first bound used to be kept.
- **Breaking:** a `,` or `->` in a type outside a function type
  `fun(...) -> T end` is now `YCHR-15030`; this covers an
  unparenthesized signature list and types like `box((int, int))`.
- **Breaking:** `YCHR.DSL.extendClassType` now returns an
  `ExtendClassTypeDeclBody`; add it with the new
  `withClassTypeExtensions` instead of `declaring`.
- **Breaking:** a function or a `host:` call in a rule head is now
  YCHR-20050, and YCHR-16002 is gone; the check now looks at arity, so a
  constraint `f/1` next to a function `f/2` can be used in a head.
- **Breaking:** a bare data constructor is now ambiguous (YCHR-20012)
  when two visible modules declare it, even at different arities;
  qualify the use or rename the constructor. In the REPL this covers
  every auto-loaded library's constructors (`stop`, `continue`,
  `commit`, `just`, `nothing`).
- **Breaking:** function-equation guards are written with `when`, not
  `|`: `f(X) | X > 0 -> X.` is now `f(X) when X > 0 -> X.`, also in `:-
  extend_function` and `:- extend_class`. Rule guards keep `|`, the old
  form is YCHR-15031, and `when` is a new operator (priority 1105,
  `xfy`).
- NaN and the infinities now print as `+nan.0`, `+inf.0` and `(-inf.0)`
  on both backends and in the VM s-expression format.
- `:- inline` no longer rewrites the operands of `=` or the contents of
  `quote/1`: in a rule body `R = 1 + 2` now gives `prelude:(1 + 2)`, not
  `host:(1 + 2)`.
- The MicroHs-built `ychr` now renders `--help` and usage errors.
- New `ychr repl --repl-backend=chez` runs the queries in one persistent
  Chez Scheme process (GHC builds only, no `:trace`), found through
  `YCHR_SCHEME` and `YCHR_SCHEME_LIB_DIR`.
- The generated Scheme library also exports each exported constraint's
  `tell_*` procedure and `reactivate_dispatch`, and `(ychr pretty)`
  gains `pretty-query-result`.
- An aggregate form in a told constraint's argument or in an aggregate's
  `Element` is now `YCHR-20040`, and a goal macro name there is
  `YCHR-20025`; both used to pass as undeclared data constructors.
- A qualified macro name in a pattern is now data, like an unqualified
  one; it used to be `YCHR-20025`.
- A `'$call'(...)` in a told constraint's argument no longer warns
  `YCHR-20101`.
- The Scheme `(ychr repl)` `tell` now passes the same variable for a
  repeated symbol (`'R 'R`).
- The Scheme `gen-driver` driver and `(ychr repl)` `tell` now print
  query variables that are unified together but unbound as each other
  (`A = B`), not as `_`.
- A missing or unreadable input file is now `YCHR-50005` instead of an
  uncaught `IOException`, and an output file `ychr compile` can't write
  prints a message and exits 1.
- **Breaking:** `YCHR.Run.Error` has a new constructor, `FileReadError
  FilePath Text`, which `compileFiles` returns as a `Left`.
- `.chr` sources are read as UTF-8 whatever the locale.
- `:info` prints a `requiring` bound from another module qualified, and
  each bound of a multi-bound clause in parens.
- A definition head written `m:name` (a declaration, a type or
  constructor head, a top-level equation) is now `YCHR-15029`, even with
  the module's own name.
- `:- extend_function`, `:- extend_class` and `:- extend_class_type` can
  name their target qualified (`:- extend_class oc:sz(_) -> 0.`).
- **Breaking:** an extension whose target is not a function (a
  constraint, a qualified data constructor, a `host:` call) is now
  `YCHR-16027`; it used to be accepted and ignored.
- A qualified name `m:x` that `m` exports but your `use_module(m,
  [...])` list leaves out is now `YCHR-20044`, not
  `YCHR-20009`/`YCHR-20010`.
- A visible goal macro written qualified where a value goes is now
  `YCHR-20025`, not `YCHR-20009`.
- An aggregate form (`aggregate/4`, `argmin/2`, `argmax/2`, `takemin/2`,
  `takemax/2`) in a guard, an `is` right-hand side or a function or
  lambda body is now `YCHR-20040`, not `YCHR-30002`.
- A constraint, function or goal macro declared at one of those five
  names and arities, or a data constructor at `?/1`, is now
  `YCHR-20043`.
- A `?` guard in a rule head is now `YCHR-20042`, not `YCHR-20002`.
- **Breaking:** a `_` passed to a macro is now one variable, shared by
  every copy of that argument: with `both(X) ---> [k(X), j(X)]`,
  `count(both(_), N)` counts the pairs with equal arguments.
- A function call or a built-in form (`=`, `;`, `true`, …) in an
  aggregate goal is now `YCHR-20041`; a test missing its `?` used to
  count nothing, silently.
- **Breaking:** flags go after the subcommand (`ychr repl --quiet
  FILES...`, not `ychr --quiet repl`), and `ychr FILES...` with no
  subcommand takes no flags.
- A `requiring` bound can name a qualified function (`m:name(...) ->
  τ`).
- `run --show-bindings`, a `gen-driver` driver and the Scheme `tell`
  helper now hide `_`-prefixed variables, like the REPL.
- **Breaking:** a bare `:- use_module(M)` must name a module passed to
  the same compile call, or `prelude`; anything else is now
  `YCHR-10005`. Import bundled libraries with `use_module(library(M))`;
  in the DSL, `importing ["lists"]` becomes `` `library` "lists" ``.
- **Breaking:** `prelude` is now a reserved module name (`YCHR-16019`);
  a user module of that name used to replace the bundled prelude.
- The YCHR-20102 message now names every declared arity ("declared with
  1 or 3").
- **Breaking** (`YCHR.Internal.*`): the new error codes above add or
  change constructors of `ParseValidationError`, `ResolveError`,
  `RenameError`, `RenameWarning` and `CollectError`.
- **Breaking** (`YCHR.Internal.*`): record fields drop their type
  prefixes (`frameLabel` is now `label`), `TraceEvent` has positional
  constructors, and `runRepl` takes one `ReplOptions` record.
- **Breaking** (`YCHR.Internal.*`): many functions take or return
  records instead of tuples (`Converted`, `Renamed`, `SessionConfig`),
  and the new `ProgramCheck` runs the type and `constraint_use` checks.
- **Breaking:** the query pipeline in `YCHR.Run` returns records instead
  of pairs (`PreparedGoal`, `QueryTell`, and `PreparedQuery` with a new
  `warnings` field).
- **Breaking:** a constraint's type parameters only take determined
  types: telling a polymorphic constraint with a type parameter at a
  list, a `maybe` or a function type is YCHR-60016. Put the structure in
  the declaration instead: `stack(list(T))` rather than `stack(T)` used
  at a list.
- A list pattern, an `is_list/1` guard or a list-typed partner at a
  constraint's type parameter now makes the rule dead (YCHR-20104).
- A variable shared between two type-parameter positions of a function
  no longer ties the two parameters: `f(X, X) -> X` at `f(T, U) -> U` is
  an `InconsistentTypes` error.
- Aggregates are type-checked (new errors YCHR-60014 and YCHR-60015, new
  warning YCHR-20106 for a goal that can never match).
- `library(aggregates)`: `count`, `collect`, `exists` and `\+` are
  polymorphic, `min`/`max` work on any type `<`/`>` covers, and new
  `fsum`, `fprod` and `favg` fold over floats.
- **Breaking:** a program whose aggregates are mistyped no longer
  compiles unless `--no-check` is given.
- **Breaking:** `library(state)` drops its value-level key API
  (`new_state/2`, `get/2`, `put/2`, `modify/2`, `close_state/1`,
  `new_states/1`, `close_states/1`). Declare a stateful variable with
  `:- state(Key, Type).` (`Type` must be ground), which generates
  `new_Key`, `get_Key`, `put_Key`, `modify_Key` and `close_Key`.
- The recommended `library(state)` entry points are `run_state(K, V,
  quote(Goal))` and `run_states(KVs, quote(Goal))`; a key named there is
  a data constructor, so declare it with `:- chr_type`.
- Nested aggregates are implemented, and macros expand inside aggregate
  goals, so the predefined aggregates nest; an undefined nested
  aggregate drops the match.
- `library(aggregates)` defines `forall(G, C)` as `\+ (G, \+ C)`.
- A variable a nested aggregate shares only with a later conjunct of the
  enclosing goal is unbound (YCHR-40002); write that conjunct first.
- A nested `takemin`/`takemax` is an error (YCHR-40004).
- New selection aggregates: `argmin(X, G)` / `argmax(X, G)` select the
  first match of `G` with the smallest / largest `X`, and `takemin/2` /
  `takemax/2` also remove the selected constraints when the rule fires.
- A constraint directly inside `takemin`/`takemax` is a removed
  occurrence for `:- constraint_use`.
- A program that only uses selection forms does not need `maybe:just/1`
  (YCHR-40005).
- Scheme runtime fix: a constraint with an indexed position, stored
  while its store is below the index threshold, now registers as an
  observer of its variables; a rule could silently fail to fire.
- New prelude `tell_list/1` through `tell_list/10` tell `tell/N` for
  every goal of a list, appending the trailing arguments to each goal.
- **Breaking:** the s-expression VM format is version 3, and
  `deserialize` rejects older dumps.
- Aggregates are implemented for the core form and the predefined
  aggregates, kept or removed; a rule with a head aggregate fires at
  most once per combination of its regular heads.
- A rule fires whether its aggregate goal's constraints arrive before or
  after its regular heads, and a rule that removes a constraint an
  aggregate goal observes retries that goal before its own body runs.
- `library(aggregates)` provides the macros `count/2`, `sum/3`,
  `prod/3`, `min/3`, `max/3`, `avg/3`, `collect/3`, `exists/1` and
  `\+/1`, plus the prefix operators `?` and `\+`.
- An aggregate's `Result` is head-matched, and a `?` guard that cannot
  be decided makes the aggregate undefined, not a query abort.
- New errors: YCHR-40003 (a variable only an aggregate's goal binds is
  read by the guard or body) and YCHR-40005 (the program declares no
  `maybe:just/1`).
- A constraint in an aggregate goal counts as a kept occurrence for `:-
  constraint_use` (YCHR-45001 applies).
- **Breaking:** `aggregate/4`, `argmin/2`, `argmax/2`, `takemin/2` and
  `takemax/2` are reserved in head position, and `?/1` everywhere
  (YCHR-20042); rename constraints or functions that used those names.
- A rule with an aggregate is exempt from the passive-occurrence
  optimization.
- **Breaking** (`YCHR.Internal.*`): the aggregate work adds fields to
  `Desugared.Aggregate`, `Compile.Types.AggregatePlan`, `GoalOccurrence`
  and `Occurrence`, and `Compile.Names.aggregateProcName` takes a path.
- New declaration macros: `:- macro_decls Head ---> [Clauses].` or `:-
  macro_decls Name/N.` plus clauses, used as a directive `:-
  Name(Args).` or `:- M:Name(Args).`.
- New `--dump-splices` on `run`, `compile`, `check`, `gen-driver` and
  `repl` prints the clauses declaration macros spliced, to stderr.
- **Breaking:** unknown directives are now an error (YCHR-15024) instead
  of being ignored; delete foreign Prolog directives like `:- dynamic`.
- **Breaking:** `macro_decls` is a new prefix operator (priority 1180),
  and `Error` (`DeclMacroErrors`), `StdLibError`, `RenameError` and
  `ParseValidationError` have new constructors.
- A built-in directive with arguments of the wrong shape (`:-
  module(42).`) is now YCHR-15028 instead of being dropped.
- **Breaking:** a macro body is a list literal, `:- macro both(X) --->
  [a(X), b(X)].`; anything else is YCHR-15022, `[]` expands to no goals,
  and a required head part left empty is YCHR-20034.
- A macro can have several clauses: `:- macro Name/N.` followed by
  top-level `Head ---> [Goals].` clauses, which must be contiguous
  (YCHR-15026) and declared (YCHR-15025).
- Macro head arguments are patterns matched syntactically; the first
  matching clause is used, and a use no clause matches is YCHR-20032.
- Macros may recurse: `MacroCycle` fires only for a use reached again
  with identical arguments, chains deeper than 1000 are YCHR-20033, and
  more than 100000 expansions is YCHR-20038.
- New macro-body primitives `'$compound'(F, Args)` and `'$atom'(Parts)`
  build terms (`MalformedMacroPrimitive`, YCHR-20036); a primitive
  anywhere else is YCHR-20037.
- `UnusedMacroParameter` covers any head variable used once in its
  clause, except `_` and `_`-prefixed names.
- `GoalRejection.MacroExpandsToConjunction` is now `MacroNotSingleGoal`.
- The Scheme backend implements `library(search)`, and `library(meta)`'s
  `run_chr_session/1`, `run_chr_session_ep/1`, `print_store/0` and
  `write_store_to_list/0`.
- New prelude function `panic(string) -> any` aborts the run with a
  runtime error carrying the message; only `run_chr_session/1` catches
  it.
- New prelude operator `\==`, the negation of `==` (fixity 700, `xfx`),
  with `(.\==)` in the DSL; the source printer now escapes a backslash,
  newline and tab in a single-quoted atom.
- The Haskell interpreter keeps per-call locals in one mutable array,
  resolves call targets at lowering and keeps procedures in a
  `Data.Array` (`typecheck/pairs_library` −3.0 %, −2.1 %, −1.61 %).
- New `YCHR.Internal.VM.Closure` checks that every `CallExpr`,
  `evaluables` and `callables` target names one of the program's own
  procedures.
- **Breaking:** version 2 of the s-expression VM format quotes the
  strings of `push-frame`, so a dump with a rule or a user function
  reads back; version 1 dumps are rejected.
- The `ychr` executable builds and runs under MicroHs, with its
  resources compiled in: run `make resources` before `mcabal build`, or
  use `make mhs-build`.
- `read_term_from_string/1` now parses with the program's operator table
  on both backends, so `"1 + 1"` reads where it used to fail with
  `YCHR-60001`.
- The Scheme `(ychr pretty)` now prints operators infix, prefix and
  postfix, and `generateScheme` takes the operator table as a third
  argument.
- `read_term_from_string/1` now resolves `fun name/arity` to a
  first-class function reference; an unknown or ambiguous name is a
  runtime error.
- `'$call'` also accepts a `fun('/'(name, arity))` term built at run
  time.
- New web playground: the compiler built to WebAssembly by MicroHs and
  Emscripten behind a static page with an editor and a REPL (`make
  playground-emsdk`, `make playground-wasm`, `make playground-serve`).
- The parsed AST's `Declaration` has no partial record fields any more,
  and `YCHR.DSL.declaring` no longer crashes the renamer when handed an
  operator declaration.
- The Scheme backend no longer wraps every procedure in `call/cc`, only
  a `Return` inside a `Foreach` or `DrainReactivationQueue` body
  (`fib(20)` on Guile: 531 → 128 ms).
- The Scheme backend now indexes the store like the Haskell runtime
  (`leq_closure` on Guile: −65%).
- The Haskell interpreter now runs its own AST, where every local is an
  integer slot (`typecheck/pairs_library` −13.1%). **Breaking:**
  `CompiledProgram` and `SessionInput` no longer carry `procIndex`.
- The Haskell runtime now indexes the store: a `Foreach` condition on an
  indexed argument reads a key bucket instead of scanning the whole type
  (`leq_closure` −50%).
- **Breaking:** the serialized VM program carries a format version, and
  `deserialize` rejects any other version or none.
- **Breaking:** `'$call'` compiles to the new `ApplyClosure` VM
  construct and a `callables` table instead of per-arity `call_N`
  dispatcher procedures (`typecheck/pairs_library` −13%).
- **Breaking:** for the same change, `YCHR.Run.PreparedQuery` gains
  `extraCallables`, and the Scheme runtime gains `register-callable!`,
  `%apply-closure` and a `callables` session field.
- New `--no-check` on `run`, `compile`, `gen-driver` and `repl` skips
  the type checker; `ychr check` does not accept it.
- New `YCHR.Run.prepareQueryUnchecked`: `prepareQuery` without the type
  check.
- **Breaking:** the library no longer embeds anything at compile time.
  Entry points that compile (`compileFiles`, `runQuery`, `runDSL`, …)
  take a `StdLib` (from `parseStdLib`) first, and those that type-check
  (`typeCheckProgram`, `prepareQuery`, …) a `SessionInput` (from
  `compileTypeCheckerModules`).
- Fix: a build with `profiling: true` in `cabal.project.local` now
  links.
- **Breaking:** the wildcard is gone from the runtime (`VWildcard` in
  `YCHR.Run.Value`, `*wildcard*` and `wildcard?` in the Scheme runtime);
  `read_term_from_string("_")` now gives a fresh logical variable.
- Fix: an anonymous `_` outside a rule head or equation pattern is now a
  fresh logical variable per occurrence, so a constraint told with it is
  reactivated when the variable is bound.
- Fix: `ychr repl` no longer aborts when the history file is unusable;
  it starts with history disabled.
- Fix: `ychr gen-driver` no longer compiles a `host:` call in a goal
  argument to an undefined `host__<name>` identifier.
- First-class application now covers arities 1 through 10: the prelude
  adds `call/4` … `call/11` (a module that declares its own now gets
  `YCHR-20001`), and a `'$call'` outside the range is `YCHR-16022`.
- New `refining` clause: a closed function `name(any) -> bool` can name
  the type a successful call proves of its argument, which a guard gets
  as evidence (`:- function is_list(any) -> bool refining list(A).`).
- The refined type must be a base type or a type constructor applied to
  distinct type variables; new errors `YCHR-16021` (a bad `refining`
  clause) and `YCHR-15020` (one on a `:- chr_constraint`).
- `library(lists)` exports `is_list/1` and `library(maybe)` exports
  `is_maybe/1`; a module that imports one of them and declares a
  function of the same name must rename it.
- `refining` is now an operator word (`xfx`, priority 1140); a typed
  constraint declaration at arity 2 named `refining` must now be written
  `:- chr_constraint refining/2`.
- New opt-in `library(search)`: explore alternative bindings and undo
  the ones that do not work out.
- The search primitive is `alt/1`, a constraint with no rules: at
  quiescence the driver takes the oldest live one and tries its goals in
  list order, undoing the branch between attempts.
- `;` is surface syntax for an `alt` (`xfy`, priority 1100) in a rule
  body, once the module imports `library(search)`; in `p, (a ; b), q`
  the goal `q` is told before a branch is picked.
- `choose(X, Alts)` labels a variable, and `between(Low, High, X)`
  labels one over the closed integer interval `[Low, High]`, ascending.
- Solutions are fetched with `solve/1` (first solution, bindings kept),
  `findall/2` (all of them, everything undone) or `fold_solutions/4`;
  `forall/3` and `find_n/3` are derived from the fold.
- `fail/0` abandons a branch, and `try_unify/2` unifies or fails instead
  of raising.
- New error codes: `YCHR-20021` (`;` without importing
  `library(search)`), `YCHR-20022` (`;` outside a rule body) and
  `YCHR-30006` (`;` at the top level of a query).
- A `quote/1` argument in a tell position may now introduce a fresh
  variable, as an `=` operand may.
- The type checker resolves overloaded class-function signatures with
  `library(search)`; a runtime error inside an attempt now aborts the
  check.
- VM program header: a new optional `inert-types` entry lists the
  constraint types a runtime may skip registering as observers.
- A search path is now linear in its depth instead of quadratic (ten
  thousand choice points: about 15 s to under 0.2 s).
- `run_chr_session/1` is now the search driver, with a runtime error in
  the goal reported as `false`: a `false` result is fully rolled back,
  and a choice point the goal tells is explored.
- Soundness fix: `GuardEqual` evidence pins a type's outermost
  constructor but not its parameters, so programs that exploited the
  hole now fail to check (typically `YCHR-60001`).
- Some `YCHR-20104` warnings no longer fire, because the rules they
  marked dead can fire (`box(int)` vs `box(bool)`).
- **Breaking:** a data-constructor name may no longer pun on a function
  name, at any arity: both in one module is `YCHR-16020`, and a bare
  reference to a constructor of one module that is a function of another
  is `YCHR-20020`; qualify it.
- A constructor may not be referred to bare under a name the prelude
  declares as a function, so the STLC example's `var/1` is now `evar/1`.
- `any` never binds a type variable: a variable is typed `any` only when
  its declaration positions say so, judged over all sources at once, so
  head order no longer matters.
- `R is e` types its right-hand side by evaluation, and the operands of
  `=` are typed structurally, so `Sum = 1 + 1` no longer types `Sum` as
  `int`; use `is`.
- Equation bodies of untyped functions are now type-checked, so
  ill-typed bodies may now be rejected (YCHR-60006) where they failed
  only at runtime.
- A polymorphic declaration's own type variables are now opaque inside
  its implementation: an overloaded operation at your own type variable
  needs a `requiring` clause, and two head occurrences of `leq(T, T)` no
  longer assume the same `T`.
- Guard-derived type evidence: a type predicate (`integer(X)`), a
  constructor pattern, or a repeated or literal head argument in a guard
  gives its typing fact to the positions that run after it.
- New warning YCHR-20104 (inaccessible branch): a rule or equation whose
  guard contradicts a known type can never fire.
- Overload resolution and `requiring` discharge now stay pending and
  retry as inference adds information; each equation of a `:- class`
  must fit at least one declared signature.
- New declaration errors: `YCHR-15018`/`YCHR-15019` (a non-variable or
  repeated type parameter), `YCHR-20016` (a reserved type name),
  `YCHR-20017`/`YCHR-20018` (a duplicate or shadowing type declaration),
  `YCHR-60013` (a type constructor at the wrong arity).
- Arity-overloaded constraints and functions are keyed by name and arity
  in the checker, so a `c/1` declaration no longer shadows `c/2`.
- Lambda parameters shadow same-named enclosing variables in the
  checker, as at runtime.
- **Breaking:** `Warning` (from `YCHR.Run`) gained a `TypeCheckWarnings`
  constructor.
- A declared `any` nested inside a type (`list(any)`) now merges across
  a shared variable in either head order, so some programs may now
  report a type error.
- A type that contains itself (`p(bx(W)) <=> W = bx(W)`, the goal
  `p([X|X])`) no longer hangs the compiler.
- Rule guards now tolerate under-instantiation: a guard that needs the
  value of an unbound variable is false instead of aborting the query,
  and the rule is retried when the variable is bound.
- This applies to rule guards only: an `is` right-hand side, a rule
  body, a top-level goal and a function's equation guard still fail
  hard.
- Instantiation failures are now worded "… is not sufficiently
  instantiated (unbound variable)", also in the strict host primitives.
- A host function whose argument marshalling reports `UnboundValue`
  makes a guard delay too; decoding the argument as `Term` opts out.
- A guard whose value is an unbound variable delays; a bound non-boolean
  is still the error "guard did not evaluate to a boolean".
- The boundness-guard idiom (`integer(N), N > 0 | …`) is no longer
  required.
- New VM boolean form `bsoft-guard`; backends must implement it.
- Scheme backend: `list_to_compound` now rejects an improper tail and a
  non-atom head, and `write` and `writeln` now require a string.
- `library(meta)` gains `name_base/1`, the local part of a name atom
  (`mod:foo` → `foo`).
- `<`, `>`, `=<` and `>=` gain a `(string, string) -> bool` signature
  (lexicographic by code point), so `max/2` and `min/2` work on strings
  too.
- New bundled empty `library(chr)`, so a Prolog module carrying `:-
  use_module(library(chr)).` compiles.
- `library(lists)` gains `range/2`: `range(From, To)` is the closed
  integer interval, and `[]` when `From > To`.
- New REPL meta-command `:time GOAL` prints `Time: <seconds>s` (CPU time
  of the query's execution) before the bindings.
- `YCHR.Run` gains `resolveQueryGoals` and the `ResolvedQuery` record it
  returns: `prepareQuery` short of type-checking.
- Haskell runtime: binding `X` to a term now moves the observers of `X`
  onto the term's variables, so a constraint waiting on `X` wakes when
  one of them is bound later.
- `is` now evaluates a term built from a `host:` call (`T = host:'+'(1,
  1), R is T`) and the arguments of a declared call, leaving constructor
  arguments as data.
- `write/1` and `writeln/1` return the unit atom on both backends.
- The Scheme backend implements `write_term_to_string/1` from
  `library(meta)`.
- The Scheme backend's `print/1` now uses the pretty-printer and returns
  the unit atom, and a module importing `library(meta)` now loads on a
  strict R6RS implementation such as Chez.
- The Scheme backend's pretty-printer now quotes atoms exactly as the
  interpreter's does.
- The Scheme backend implements `read_term_from_string/1` from
  `library(meta)`.
- New Scheme benchmark suite: `make bench` runs the interpreter
  benchmarks and then the Scheme suite, `make bench-scheme-chez` runs it
  under Chez Scheme and `make bench-scheme-all` runs both.
- GHC 9.14.1 is supported; the `base` bound moves to `<4.23` and
  `template-haskell` to `<2.25`.
- CI gains a MicroHs job, and the new `make mhs-install` installs a
  pinned MicroHs toolchain and package set.

## 0.1.0.0 -- 2026-08-02

First release. See the
[README](https://github.com/lortabac/ychr#readme) for an overview and
[`docs/`](https://github.com/lortabac/ychr/tree/master/docs) for the
documentation.
