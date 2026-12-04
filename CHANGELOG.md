# Revision history for ychr

## Unreleased

- Web playground: a goal now prints the constraints left in the store
  after its bindings, like `ychr repl --show-store`. The example
  programs under `examples/` that the page offers end with a comment
  block of goals to try.

- New prelude functions: `string_to_int/1` and `string_to_float/1` read a
  number back out of a string. The accepted text is a literal's shape
  (`-?<digits>`, or `-?<digits>.<digits>`) and nothing else; anything
  else is a runtime error. The interpreter and the Scheme backend accept
  the same set. See
  [docs/reference/language.md](docs/reference/language.md#numbers-from-strings).

- New function in `library(strings)`: `string_split/2` cuts a string at
  every occurrence of a separator and returns the pieces, keeping the
  empty ones. An empty separator is a runtime error. The interpreter and
  the Scheme backend split the same way. See
  [docs/reference/language.md](docs/reference/language.md#strings-librarystrings).

- New bundled library `files`: `read_file/1` reads a whole file into a
  string and `write_file/2` writes a string to a file (created or
  truncated). Both are UTF-8 and work on the interpreter and the Scheme
  backend. See
  [docs/reference/language.md](docs/reference/language.md#files-libraryfiles).

A bare atom under `quote(...)` is a name, not a constructor applied to
nothing, so it is no longer arity-checked: `quote(box / 1)` and
`quote(type(box / 1))` build the data they say even when a constructor
is called `box`. Applying a constructor to the wrong number of
arguments inside `quote` is still YCHR-60008.

The MicroHs pin moves to upstream `7e1f4f1f` (`mhs` 0.17.2.0), which
has the `fromIntegral` fix (#578) and drops `Int` overflow checks. The
MicroHs `ychr` is about 20–27 % faster on checker-heavy runs:
`check typechecker/*.chr` 211.7 s → 154.3 s, `check
pairs_library.chr` 8.2 s → 6.5 s (MICROHS_PERFORMANCE.md §2.3; the
0.17.1 times there are from a slower day than §2.2's).

The MicroHs pin moves to upstream `6f0f606b` (`mhs` 0.17.1.0). The
MicroHs `ychr` is faster, by about 20% on the long runs: `check typechecker/*.chr`
222.7 s → 175.1 s, `compile -t vm typechecker/*.chr` 9.2 s → 6.7 s
(MICROHS_PERFORMANCE.md §2.2). `make mhs-build` now gives `mhs` a 2M
stack (`MHS_STACK`), which this version needs to compile the library,
and the playground is linked with a 16 MB WASM stack.

- `--max-fires N` and `--max-calls N` stop a query that runs away — a
  propagation rule that loops, or a function that recurses for ever —
  with one `YCHR-60001` error instead of a hang. The error carries the
  report that names the loop: the last 20 events and the rules that
  fired most. Both flags exist on `ychr run` and `ychr repl`, where they
  apply to every interpreter query (one-shot, `:time`, `:trace` and live
  sessions, which the error aborts), and `:trace` takes the same two
  options to override them for one query. The counting rides the trace
  hook, so it costs a query nothing until a limit is asked for, and the
  Scheme backend is unaffected. See
  [docs/reference/repl.md](docs/reference/repl.md#step-limits).

- **Breaking:** the library's goal runners — `runGoalConstraint`,
  `runGoalConstraintWithStore`, `runPreparedGoal` and
  `runPreparedGoalWithStore` — take the `Limits` first, where `noLimits`
  is the old behaviour. `YCHR.Run` re-exports `Limits`, `noLimits`,
  `LimitsReached` and `withStepLimits`, which installs a limit on a
  session a caller drives itself. The exit is a `LimitsReached`
  exception, deliberately not a `RuntimeErrorThrown`:
  `run_chr_session/1` catches those and answers `false`, which would
  swallow the report.

- `:trace` reports the two missing steps of a rule's life. Every rule
  now prints `fire` when it fires, not only a propagation rule: a
  simplification or simpagation has no history entry, and its firing
  used to be a `kill`/`store` with nothing to say what produced it. A
  rejected guard prints `guard failed` (a head that does not match
  prints nothing), and a guard that reaches a
  variable nothing has bound yet prints `guard delayed (unbound)` — the
  answer to "why does this rule not fire yet". Both are the new `-e
  guard` kind. `kill` names the constraint it removed (`kill c#3:
  leq(1, 2)`) instead of a bare id. The compiler pays for this with two
  no-op statements, `TraceFire` and `TraceGuard`, which the Scheme
  backend drops from the code it generates. A head equality that is not
  an index condition is now tested in an `if` of its own, outside the
  guard, in both backends. The events also carry the occurrence —
  rule, number, source location — so a tool reading them does not have
  to reconstruct it; the VM's s-expression format is version 4.

- `is` on a variable bound to a compound no longer raises: a compound
  whose functor names no function or host call is a value, rebuilt with
  its arguments walked, so `T = pair(1, 2), R is T` is `pair(1, 2)`
  where it used to be `is: functor is not evaluable: pair/2`, and
  `T = copy_term(pair(1 + 1, 2)), R is T` is `pair(2, 2)`. The
  not-evaluable error is gone on both backends; the `(name, arity)`
  arity split in `SCHEME_BACKEND_GAPS.md` stays.

- `is` reaches a nullary function through a variable. A zero-arity
  compound is an atom at run time, and the atom keeps the function's
  qualified name — an `evaluables` key at arity 0 — so the walk calls
  it: `R is zero` and `X = zero, R is X` now both answer 42, and
  `X = pair(zero, 1), R is X` answers `pair(42, 1)`. A name a nullary
  function is declared with therefore stops being printable data under
  `is`, the prelude's `nl/0` among them: `X = nl, R is X` writes a
  newline and binds `'()'`. `quote(...)` keeps an unqualified name's
  bare spelling, which no function is registered under, so
  `X = quote(zero), R is X` stays `quote(zero)`; a qualified one keeps
  its mangled spelling and is called. A nullary `host:` call stays out
  of reach for the same reason it always was (the stored atom is
  mangled, the registry key is not), and only the `evaluables` table is
  consulted, so a bare host name like `copy_term` stays data.
  `X = zero` still warns YCHR-20101 — no type declares `zero` a
  constructor.

- The `'$call'` arity check (YCHR-16022) now says "applied arguments":
  the count starts after the callable, so `'$call'(F)` reports 0 and
  the range is 1 to 10. The language and type-system references say
  the same.

- The exhaustiveness check (YCHR-20103) is now part of type checking,
  so `--no-check` turns it off. `compileModules`/`compileFiles` no
  longer return `ExhaustivenessWarnings`. In the REPL it's in the
  type-check report, so `--Werror` doesn't make it fatal there.

- Web playground: the standard library and the compiled type checker
  are built into the WASM module (the `make resources` output), not
  parsed and compiled in the browser. Start-up goes from ~2 s to
  ~0.01 s and the first Typecheck from ~11 s to ~5.5 s (Node).
  `make playground-wasm` now runs `make resources`, so it needs GHC and
  cabal and takes about six minutes; the bundle has no `ychr-pg.data`;
  `ychr_pg_init` takes no argument.

- `ychr scheme-types`: names keep `-` and the other R6RS identifier
  characters, so `vhc-core` gives `make-vhc-core`, not
  `make-vhc__u2d__core`; the module `a-b` gives `(ychr types a-b)`.
  `:`, `/` and non-ASCII are still escaped. The schema is now version
  2 and lists every exported name in `(scheme …)` entries, so tools
  don't have to compute them. See scheme-types.md.

- Store: dead constraints no longer pile up. When a type's dead
  constraints outnumber its live ones, the next store of that type
  drops them (not during a search). So a rule that scans a type with
  no index no longer walks every constraint of that type ever stored.
  Both backends. The
  Scheme runtime's `kill-constraint` now takes the session:
  `(kill-constraint s susp)`.

- Store index: a rule lookup with several ground conditions on indexed
  arguments now uses the one with the fewest candidates, not the first.
  `fact(O, N, V) \ get(O, N, R)` with every fact sharing `O` was
  quadratic in the number of facts; it is now linear (`ychr run` on
  `test/golden/bench_index_two_keys` with 40000 facts: 94 s → 1.3 s).
  Both backends.

- Scheme backend: an indexed rule lookup no longer copies its
  candidates into a new vector; the loop reads the index in place
  (`leq_closure` on Chez: −12% time, −26% allocation). The Haskell
  interpreter no longer builds a merged set either.

- New prelude function `unifiable_with_occurs_check/2`: like
  `unifiable/2`, but `X` vs `f(X)` is `false`. It binds nothing and
  never raises, so `unifiable_with_occurs_check(A, B) | A = B` is a
  unification that fails cleanly and never builds a cyclic term. See
  language.md §Testing unification first.

- Scheme backend: equal floats now unify. `X = 1.5, X = 1.5` used to
  fail, and `unifiable(1.5, 1.5)` was `false`.

- `ychr compile -t scheme` and `ychr gen-driver` take `--import SPEC`
  (repeatable), an R6RS import set added to the generated code. A
  `host:` call to your own Scheme procedure now loads on Chez. See
  call-host-functions.md §On the Scheme backend.

- Labelled constructor fields: `:- chr_type point(X, Y) ---> point(x :: X, y :: Y).`,
  read and updated with `get_field/2` and `set_field/3`, built with
  `new_record/2`. See language.md §Labelled fields.
  **Breaking:** `get_field`, `set_field` and `new_record` are now
  reserved names, and `::` is a built-in operator (`xfx 200`).

- **Breaking:** the `library(pairs)` constructor is now `pair/2`, the
  same name as its type. It used to be `kv/2`.

- A lambda bound with `=` (`F = fun(X) -> X + 1 end`) no longer keeps
  a `quote(...)` wrapper in its value. It now prints the same as
  one bound with `is`.

The MicroHs pin moves to upstream `c98846b1`. It parses a record
update after a field selection and gives `Data.List.elem` its
`infix 4` fixity, so the workarounds for both are gone. Under MicroHs,
`ychr compile -d` into a path that cannot be created now names the
directory that failed, as under GHC.

- **Breaking:** a type named `,` (`:- chr_type ','(A, B) ---> foo.`)
  is now `YCHR-20016`, like `fun` and `->`. It used to be accepted,
  but `','(int, int)` in a type is `YCHR-15030`, so it was unusable.

A qualified data constructor at the wrong arity, like `a:foo(1, 2)`
for `foo/1`, is now a constructor-arity error (`YCHR-20102` warning,
`YCHR-60008`), not `YCHR-20009` "does not export 'foo/2'". Bare and
qualified uses now agree.

- **Breaking:** a qualified data constructor as a head conjunct,
  aggregate goal or body goal (`go(X) <=> a:foo(1), ...`) is now
  `YCHR-20051` (`ConstructorAsGoal`). It used to be accepted: the head
  never matched and the body goal did nothing.

A `requiring` list with more than one bound must put each bound in
parens. `requiring '>'(T, T) -> bool, '<'(T, T) -> bool` used to keep
only the first bound, with a junk return type, and the function's own
body then failed to type-check.

- **Breaking:** a `,` or `->` inside a type that is not a function type
  `fun(...) -> T end` is now `YCHR-15030` (`CommaOrArrowInType`). This
  covers an unparenthesized signature list in `:- function`,
  `:- open_function`, `:- class`, `:- open_class` and
  `:- extend_class_type` (the first two used to give YCHR-16011), and
  types like `c((int -> int))` or `box((int, int))`, which used to be
  accepted silently.

- **Breaking:** `YCHR.Internal.Parser.ParseValidationError` has a new
  constructor, `CommaOrArrowInType`.

Breaking: `YCHR.DSL.extendClassType` now returns an
`ExtendClassTypeDeclBody`, added with the new `withClassTypeExtensions`.
Passed to `declaring`, it used to be read as a declaration of the
name in the extending module: extending a closed function gave
YCHR-20001 instead of YCHR-16005, and an unknown target gave no error
at all instead of YCHR-20002. `Declaration` loses its
`ExtendClassTypeDecl` constructor, `Module.extensionTypes` is now
`[Ann ExtendClassTypeDeclBody]`, and the body's `argTypes` and
`returnType` are no longer `Maybe`.

Breaking: a function in a rule head is now YCHR-20050 (`FunctionInHead`,
a rename error), and YCHR-16002 (`FunctionInRuleHead`) is gone. The old
check ignored arity, so a constraint `f/1` next to a function `f/2`
could not be used in a head; it now can. A `host:` call in a head used
to be accepted silently and compiled into a rule that never fired; it
is now YCHR-20050 too. Every offending head conjunct is reported, not
just the first rule per name. A name that is both a constraint and a
function at the same arity in one module is only YCHR-16016 now, also
when an aggregate goal uses it (that used to add YCHR-20041).

Breaking: a bare data constructor is now ambiguous (YCHR-20012) when
two visible modules declare it, even at different arities. With
`a:foo/1` and `b:foo/3` visible, `foo(1, 2)` used to pick neither and
only warn (YCHR-20102); the type checker missed the wrong arity. This
also covers a module's own constructor against an imported one: a
module that imports `library(search)` and declares its own `stop`
atom now gets YCHR-20012 for a bare `stop`, since `search:stop/1` is
visible. The REPL sees every auto-loaded library, so there a bare
`stop`, `continue`, `commit`, `just`, `nothing` or `kv` in a query now
names the library's constructor (or is ambiguous with your own).
Qualify the use or rename the constructor. A bare constructor
with one declaring module now always resolves to it, so a wrong-arity
use is the type error YCHR-60008. A constructor from a module that is
not imported no longer takes part in arity checking.

Breaking: function-equation guards are written with `when`, as in
Erlang, not `|`. `f(X) | X > 0 -> X.` is now `f(X) when X > 0 -> X.`;
the same holds for `:- extend_function` and `:- extend_class`. Rule
guards (`H <=> G | B`) keep `|`. `when` is a new operator at priority
1105, `xfy`, like `|`. The old form is a parse error, YCHR-15031.

NaN and the infinities now print as `+nan.0`, `+inf.0` and `(-inf.0)`
on both backends. The interpreter printed `NaN.0`, `Infinity.0` and
`(-Infinity.0)`. The VM s-expression format writes and reads the same
three spellings; it used to write `Infinity.0`, which it could not read.

`:- inline` no longer rewrites the operands of `=`. In a rule body,
`R = 1 + 2` gave `R = host:(1 + 2)`, because the inlined `+` was
replaced by its `host:+` body. It now gives `R = prelude:(1 + 2)`, the
same as in a query: `=` does not evaluate its operands. The same holds
inside `quote/1`, which also covers a lambda's printed body:
`F is id(fun(X) -> X + 1 end)` with an inline `id` gave
`fun(X) -> host:(X + 1) end`.

The MicroHs pin moves to upstream `d756fa92` (`mhs` 0.16.12.0). Its
`Data.Text` now has `breakOn`, `breakOnEnd`, `concatMap` and `last`, so
the `Data.Text.Shim` module and its test are gone and the code uses
`Data.Text` directly. `Data.Text.replicate 0` returns `""` there now,
so the MicroHs-built `ychr` renders `--help` and usage errors.

`ychr repl` accepts `--repl-backend=interpreter|chez`. The default keeps
the existing Haskell interpreter. `chez` starts one persistent Chez
Scheme process with the `scheme` command and runs the queries there:
Haskell still parses, renames, type-checks and prepares each query, then
sends one generated Scheme expression. The constraint store, rules,
functions, search and live-session state stay in Chez. `YCHR_SCHEME`
overrides the executable name and `YCHR_SCHEME_LIB_DIR` points at a
checkout's `scheme/` runtime; the installed package does not ship it.
The backend is GHC-only (MicroHs has no process/pipe support and reports
that the backend is unavailable). `:trace` is not implemented on Chez,
`:time` is measured in the Chez process, and `:recompile` restarts it.

The generated Scheme library now also exports each exported constraint's
mangled `tell_*` procedure and `reactivate_dispatch`, because the REPL's
query code runs outside the library. `(ychr pretty)` gains
`pretty-query-result`. The Scheme runtime's `%tell-term` resolves the
compiler's `<query>` scope through the program's exports, matching the
Haskell dynamic-tell query path.

An aggregate form (`argmin(...)`, `aggregate(...)`, ...) in a told
constraint's argument (rule body, `tell/N`, query goal) or in an
aggregate's `Element` is now `YCHR-20040`, and a goal macro name there
is `YCHR-20025`. They used to pass as undeclared data constructors.

A qualified macro name in a pattern (a head argument like
`h(lib:both(1, 2))`, an `=` operand, the `is` left-hand side or an
aggregate's `Result`) is now data, like an unqualified one. It used to
be `YCHR-20025`.

A `'$call'(...)` in a told constraint's argument no longer warns
`YCHR-20101`.

The Scheme `(ychr repl)` `tell` now passes the same variable for a
repeated symbol (`'R 'R`); it used to make two and print `R` twice. A
bare `'_` still gets a fresh variable each time.

The Scheme `gen-driver` driver and `(ychr repl)` `tell` now print query
variables that are unified together but still unbound as each other
(`A = B`, `B = A`), as `ychr run --show-bindings` does. They used to
print `_`.

A missing or unreadable input file is now `YCHR-50005`, reported like
any other compile error, instead of an uncaught `IOException`.
`:recompile` keeps the previous program loaded when this happens, and
an output file `ychr compile` can't write now prints a message and
exits 1 instead of an uncaught `IOException`.

- **Breaking:** `YCHR.Run.Error` has a new constructor, `FileReadError
  FilePath Text`. `compileFiles` returns it as a `Left` instead of
  throwing.

`.chr` sources are read as UTF-8 whatever the locale. A valid UTF-8
file used to fail under `LC_ALL=C`; invalid bytes are now "Not valid
UTF-8".

`:info` prints a `requiring` bound from another module qualified
(`lib:gt(T, T) -> bool`). It used to drop the module.

`:info` prints each bound of a multi-bound `requiring` clause in
parens (`requiring (g(T) -> T), (k(U) -> U)`), so the output parses
back.

A definition head written `m:name` (a declaration, a type or
constructor head, a top-level equation) is now `YCHR-15029`
(`QualifiedDefinitionName`), even with the module's own name. Some
forms used to be read silently as a definition of `:/2`; others gave a
misleading error.

- **Breaking:** `YCHR.Internal.Parser.ParseValidationError` has a new
  constructor, `QualifiedDefinitionName Text Text`.

`:- extend_function`, `:- extend_class` and `:- extend_class_type` can
name their target qualified (`:- extend_class oc:sz(_) -> 0.`). It
used to be `YCHR-20002` (`Unknown name ':/2'`).

- **Breaking:** an extension whose target is not a function (a
  constraint, a qualified data constructor, a `host:` call) is now
  `YCHR-16027` (`ExtensionTargetNotFunction`).
  `:- extend_function c(X) -> 0.` with `c` an imported constraint
  used to be accepted and ignored.
- **Breaking:** `YCHR.Internal.Resolve.ResolveError` has a new
  constructor, `ExtensionTargetNotFunction ExtensionDirective Name`.
- **Breaking:** `ExtendClassTypeDeclBody.name` is now a `Name` (the
  target as written) instead of `Text`. `YCHR.DSL.extendClassType`
  still takes `Text`.

A qualified name `m:x` that `m` exports but your
`use_module(m, [...])` list leaves out is now `YCHR-20044`
(`ExcludedByImportList`), not `YCHR-20009`/`YCHR-20010`. Same for
constraints, functions, macros and data constructors.

A visible goal macro written qualified where a value goes
(`item(m:mac(1))`, a `requiring` bound) is now `YCHR-20025`, not
`YCHR-20009`.

- **Breaking:** `YCHR.Internal.Rename.RenameError` has a new
  constructor, `ExcludedByImportList Text Text Int`.

An aggregate form (`aggregate/4`, `argmin/2`, `argmax/2`, `takemin/2`,
`takemax/2`) in a guard, an `is` right-hand side, a function or lambda
body, or nested in another expression is now `YCHR-20040`
(`AggregateOutsideHead`), not `YCHR-30002` or a `YCHR-20101` warning.
A visible data constructor of the same name and arity is still read
as data. Constraint arguments are not checked yet.

A constraint, function or goal macro declared at `aggregate/4`,
`argmin/2`, `argmax/2`, `takemin/2` or `takemax/2` is now
`YCHR-20043` (`ReservedAggregateName`), not silently accepted and
then ignored. Other arities, data constructors, and declaration
macros still work.

A data constructor at `?/1` (the aggregate goal guard) is now
`YCHR-20043` too. Before, the declaration was accepted, but every
unqualified use of it was read as the guard (`YCHR-20042`), so only a
qualified `m:'?'(X)` could build it.

- **Breaking:** `YCHR.Internal.Rename.RenameError` has a new
  constructor, `ReservedAggregateName Text Int`.

A `?` guard in a rule head (kept or removed part, or from a macro) is
now `YCHR-20042` (`GuardOutsideAggregateGoal`), not `YCHR-20002`.

- **Breaking:** a `_` passed to a macro is now one variable, shared by
  every copy of that argument. With `both(X) ---> [k(X), j(X)]`,
  `count(both(_), N)` now counts the pairs with equal arguments, like
  `both(Z)`. Same for declaration macros: `:- state(k, _).` is a type
  variable and fails like `:- state(k, T).` (`YCHR-60001`, was
  `YCHR-15009`).

A function call or a built-in form (`=`, `;`, `true`, …) in an
aggregate goal is now `YCHR-20041`. A test missing its `?`
(`count((k(Y), X == Y), N)`) used to count nothing, silently.

- **Breaking:** `YCHR.Internal.Rename.RenameError`'s
  `MalformedAggregateGoal` carries a new `BadConjunct` (with
  `NonGoalKind`) instead of the aggregate's name and arities.

`ychr FILES...` (no subcommand) no longer takes flags.

- **Breaking:** put flags after the subcommand:
  `ychr repl --quiet FILES...`. `ychr --quiet repl` used to read
  `repl` as a file and crash; it's now a usage error.

A `requiring` bound can name a qualified function (`m:name(...) ->
τ`). The YCHR-16009 message says when the name is a constraint or a
data constructor.

- **Breaking:** `YCHR.Internal.Resolve.ResolveError`'s
  `UnknownBoundFunction` carries the bound's `Name` (instead of its
  already-flattened `Text`) plus a new `BoundTargetKind` saying what
  the name resolves to instead of a function.

`run --show-bindings`, a `gen-driver` driver, and the Scheme `tell`
helper now hide `_`-prefixed variables, like the REPL already did.

- **Breaking:** `YCHR.Internal.Pretty.prettyBindings` drops
  `_`-prefixed names too (new `isHiddenBindingName`), so
  `--show-bindings` output changes. `YCHR.Run` result maps still hold
  every variable.

An unknown bare `use_module(M)` is now an error.

- **Breaking:** a bare `:- use_module(M)` must name a module passed to
  the same compile call, or `prelude`. Anything else is now
  `YCHR-10005` (`CollectError`'s new `UnknownModuleImport`, with a
  `BareImportHint`). A typo or `host` used to be ignored; a bundled
  library name like `lists` worked only when the library was already
  loaded (always true in the REPL and DSL). Import bundled libraries
  with `use_module(library(M))`; in the DSL, `importing ["lists"]`
  becomes `` `library` "lists" ``.

A user module can no longer be named `prelude`.

- **Breaking:** `prelude` is now a reserved module name (`YCHR-16019`,
  alongside `host`). A user module named `prelude` used to compile and
  silently replace the bundled prelude, with a `use_module` import list
  on it misreported as `YCHR-20019` (a hint meant for the real prelude).
  Other bundled library names can still be shadowed. `ychr check
  libraries/prelude.chr` now fails too, since a file on the command
  line is a user module.

The constructor-arity warning now names every declared arity.

- **Breaking:** `YCHR.Internal.Rename.RenameWarning`'s
  `DataConstructorArityMismatch` has a third field, the declared
  arities (`NonEmpty Int`, sorted, no duplicates). The YCHR-20102
  message names them ("declared with 1 or 3") instead of "a different
  arity".

Internal record fields drop their type prefixes.

- **Breaking:** in `YCHR.Internal.Compile.Types`, `AggregatePlan`'s
  `plan*` fields lose the prefix (`planIndex` is now `position`),
  `GoalOccurrence`'s `goalIndex`, `goalActiveIndex`, `goalAll`,
  `goalEnclosing` and `goalLevelShared` are now `aggregateIndex`,
  `activeIndex`, `conjuncts`, `enclosing` and `levelShared`, and
  `ResultMatch`'s `resultTests`/`resultBinds` are `tests`/`binds`.
- **Breaking:** `YCHR.Internal.VM.StackFrame` (the payload of
  `Error`'s `RuntimeError`) has fields `label`, `sourceLoc` and
  `sourceCode` instead of `frameLabel`, `frameSourceLoc` and
  `frameSourceCode`.
- **Breaking:** `YCHR.Internal.Compile.Pipeline.ModuleSplices` has
  fields `moduleName`, `file` and `items` instead of `spliceModule`,
  `spliceFile` and `spliceItems`.
- **Breaking:** `YCHR.Internal.Diagnostic.Diagnostic` has fields
  `label`, `annotation` and `context` instead of `diagLabel`,
  `diagAnnotation` and `diagContext`.
- **Breaking:** `YCHR.Internal.Runtime.Trace.TraceEvent` (what a
  `withTraceHandler` handler gets) has positional constructors and no
  field names. The fields were partial.
- **Breaking:** `YCHR.Internal.Runtime.Index.PosIndex` has fields
  `buckets` and `rest`, and `YCHR.Internal.Constructors.ConEnv` has
  `constructors` and `aliases`.
- **Breaking:** `YCHR.Internal.Repl.runRepl` takes one `ReplOptions`
  record instead of positional arguments.
- **Breaking:** the query-pipeline part of `YCHR.Run` (not covered by
  the PVP) returns records instead of pairs. `prepareGoal` and
  `prepareGoalTerm` return a `PreparedGoal` (`constraint`, `warnings`),
  `resolveQueryTellOrThrow` returns a `QueryTell` (`name`, `args`), and
  `prepareQuery` and `prepareQueryUnchecked` return a `PreparedQuery`
  whose new `warnings` field holds what used to be the pair's second
  half.

Internal modules use records instead of tuples and long argument
lists. All of these are **Breaking** for code importing
`YCHR.Internal.*`:

- Front end:
  - `Parser.parseModule`, `parseModuleWith` and `parseRule` return
    `Converted {value, errors}`.
  - `convertSourceItems` is a `Writer [ChainedError]`.
  - `OpDecl` moved to `PExpr` (`Parsed` re-exports it).
  - `PExpr.mergeOps`, `opTableEntries` and the `OpTable` name maps use
    `OpDecl`.
  - `parseLeadingTerms` returns `LeadingTerms`.
  - `Parser.builtinDirectives` is a `Set UnqualifiedIdentifier`.
- Renamer:
  - `Rename.renameProgram`, `renameQueryArgsWith` and
    `renameQueryGoalsWith` return `Renamed {result, warnings}`.
  - `Rename.Types` envs are keyed by `UnqualifiedIdentifier`, and
    `Rename.Types.importListPermits` replaces
    `Rename.Macro.importListPermitsMacro`.
  - `Rename.Macro` exports the expansion step shared with declaration
    macros (`expandStep`, `MacroUse`, `MacroState`).
  - `selectClause` returns a `ClauseMatch`, which `instantiateClause`
    and `instantiateBody` take.
  - `primitivesIn` returns `[Identifier]` and `qualifiedRefsIn`
    `[UnqualifiedIdentifier]`.
  - `DeclMacroEnv` and `MacroScope` use identifier records and
    `CollectedImport`.
- Resolve and desugar:
  - Function signatures are `[FunSignature]`.
  - `nameVisibility` and `FunVisibility` are keyed by
    `UnqualifiedIdentifier`.
  - `liftAllLambdas`, `liftQueryLambdas` (now returning `LiftedQuery`)
    and `inlineFunctions` return `Either`.
  - `Constructors.lookupCon`, `buildConMap` and `ConEnv.constructors`
    give the `DataConstructor` only.
- Compiler and VM:
  - `VM.Program.evaluables`, `callables` and `tellables` are lists of
    `Evaluable`, `Callable` and `Tellable` (`{key, procName}`) records
    instead of pairs; the `build*` and `VM.Closure.dangling*` functions
    follow.
  - `Foreach` conditions are `IndexCondition` records, moved from
    `Compile.Types` to `VM.Types`; the slot AST's `SForeach` carries
    `SIndexCondition`s.
  - `ResultMatch.binds` is `[ResultBind]`.
  - `AggregatePlan.nested` is `[AggregatePlan]`.
  - The s-expression format is unchanged.
- Runtime:
  - `initSessionEnv` takes a `SessionConfig` (`emptySessionConfig`,
    `programSessionConfig`).
  - The propagation history is a `Set Runtime.Monad.HistoryKey`.
  - `Index.insertConstraints` takes `IndexEntry`s.
  - `Runtime.Goal.goalConstraints`, `altGoalConstraints` and
    `tellGoalConstraint` return `ResolvedTell`.
  - `Store.getAllStoredConstraints` returns `StoredGroup`s.
  - `Registry.collectVars` takes a list of values and returns their
    variables.
  - `Interpreter.suspensionView` is gone.
- Display and type checking:
  - `Display.displayMsgWithSrcLoc` takes a `MsgBlock`.
  - `Pretty.prettyFunctionDecl` takes the desugared function.
  - `DuplicateConstructor` carries `ConstructorDecl`s.
  - The new `YCHR.Internal.ProgramCheck` runs the type checker and the
    `constraint_use` check together.

A constraint's type parameters only take *determined* types
([docs/reference/type-system.md](docs/reference/type-system.md#determined-types)).
This closes a hole in the multi-head merge: with `leq(T, T)`, the tells
`leq([1], [])` and `leq([], ["a"])` used to be accepted, and transitivity
then stored `leq([1], ["a"])`.

- **Breaking:** telling a polymorphic constraint with a type parameter at
  a list, a `maybe`, a function type or another type whose values fit
  several instances is an error (`UndeterminedInstance`, YCHR-60016).
  Put the structure in the declaration instead: `stack(list(T))` rather
  than `stack(T)` used at a list. `box(int)`, `pair(int, int)` and other
  types whose constructors keep their parameters are still fine.
- A list pattern, an `is_list/1` guard or a list-typed partner at a
  constraint's type parameter now makes the rule dead (YCHR-20104), since
  the parameter can never be a list.
- A variable shared between two type-parameter positions of a *function*
  no longer ties the two parameters: `f(X, X) -> X` at `f(T, U) -> U` is
  an `InconsistentTypes` error.

Aggregates are type-checked
([docs/reference/type-system.md](docs/reference/type-system.md#aggregates)).

- `Agg` is typed as `aggregator(W, E, R)`, `Element` as `E` and `Result`
  as `R`. A selection's key must be comparable with `<` (`argmin`,
  `takemin`) or `>` (`argmax`, `takemax`).
- What a goal match proves stays inside its aggregate. A type chosen per
  match that reaches the rule is an error (`AggregateTypeEscapes`,
  YCHR-60014), and so is a goal that ties one type to two outer ones
  (`AggregateLinkConflict`, YCHR-60015). A goal that can never match is
  a warning (`AggregateGoalInaccessible`, YCHR-20106).
- `library(aggregates)`: `count`, `collect`, `exists` and `\+` are
  polymorphic, and `min`/`max` work on any type `<`/`>` covers. New
  `fsum`, `fprod` and `favg` fold over floats; `sum`, `prod` and `avg`
  stay int-only.
- **Breaking:** a program whose aggregates are mistyped no longer
  compiles unless `--no-check` is given. `min_spec`/`max_spec` and
  `min_inc`/`max_inc` now carry a `requiring` bound.
- **Breaking:** `YCHR.Internal.Desugared.Aggregate` has new `aggShared`,
  `aggLocals`, `aggBinds` and `aggResult` fields, and
  `YCHR.Internal.Compile.Aggregate` no longer exports
  `aggregateGoalLocals`.

`library(state)` is now a declaration macro plus a runner, and state
values are typed.

- **Breaking:** `library(state)` no longer declares a value-level key API:
  `new_state/2`, `get/2`, `put/2`, `modify/2`, `close_state/1`,
  `new_states/1`, `close_states/1` and `run_state/3`/`run_states/2` in
  their old form are gone. A stateful variable is declared with
  `:- state(Key, Type).`, which expands to a private `state_Key(Type)`
  holder plus `new_Key`, `get_Key`, `put_Key`, `modify_Key` and
  `close_Key`, each typed at `Type`. A mismatch in a request written
  directly in a rule is a compile error, and `Type` must be ground. Keys
  are compile-time atoms, so there is no runtime key and no dedicated
  unground-key error (an unbound key fails the runner's dispatcher), and
  no bulk `new_states`/`close_states`.
- `new_Key` and `close_Key` are the low-level API. The recommended entry
  points are `run_state(K, V, quote(Goal))` and
  `run_states(KVs, quote(Goal))`, which create the listed keys, run the
  goal in a fork of the calling session and return the final value(s), as
  on master. A key named in the runner is a data constructor
  (`kv(k, 1)`), so declare it with `:- chr_type`, and the generated names
  must stay unique across the program. A dynamically told goal is not
  type-checked. See
  [docs/reference/state.md](docs/reference/state.md).

Nested aggregates are implemented on both backends, and macros expand
inside aggregate goals, so the predefined aggregates nest
([docs/reference/aggregates.md](docs/reference/aggregates.md#aggregate-goals)).

- An aggregate inside an aggregate goal is computed in place for each
  partial match. If it is undefined, that match is dropped; otherwise its
  result is visible to the conjuncts after it and to the element.
- `library(aggregates)` defines `forall(G, C)` as `\+ (G, \+ C)`.
- A variable a nested aggregate shares only with a later conjunct of the
  enclosing goal is an unbound variable (YCHR-40002): write that conjunct
  first.
- A nested `takemin`/`takemax` is an error (`AggregateNestedTake`,
  YCHR-40004).
- **Breaking:** `YCHR.Internal.Compile.Types.AggregatePlan` has new
  `path` and `nested` fields, `GoalOccurrence` a new
  `levelShared` field, and `Compile.Names.aggregateProcName` takes
  a path (`[Int]`) instead of an index.

The selection aggregates `argmin/2`, `argmax/2`, `takemin/2` and
`takemax/2` are implemented on both backends
([docs/reference/aggregates.md](docs/reference/aggregates.md#selection-aggregates)).

- `argmin(X, G)` / `argmax(X, G)` select the first match of `G`, in goal
  order, with the smallest / largest `X` (prelude `<` / `>`). The goal's
  variables are visible to the guard, the body and later aggregates. No
  match means the rule does not apply; an unbound key makes the selection
  undefined.
- `takemin` / `takemax` also remove the selected constraints when the
  rule fires. The removal step takes them after the removed heads.
- A constraint directly inside `takemin`/`takemax` is a removed
  occurrence for `:- constraint_use`.
- A program that only uses selection forms does not need
  `maybe:just/1` (YCHR-40005).
- **Breaking:** `YCHR.Internal.Compile.Types.AggregatePlan` has a new
  `kind` field.
- Scheme runtime: a constraint whose type has an indexed position, stored
  while its store is still below the index threshold, now registers as an
  observer of its variables. Binding one of them used to not reactivate
  it, so a rule could silently fail to fire.

The prelude tells a list of goals, and the s-expression VM format is now
version 3.

- `tell_list/1` through `tell_list/10` in the prelude tell
  `tell/N` for every goal of a list, appending the trailing arguments to
  each goal exactly as `tell/N` does: `tell_list(Gs, X)` replaces the
  usual hand-written `run/2`. `tell_list/1` appends nothing, so its
  elements carry all their own arguments; a symbolic goal is written
  `quote(...)`. A goal is named by the *caller*, so a dynamic tell in the
  prelude resolves a bare goal name against the program as a whole — the
  one scope where a tell may name what its own module cannot see. Both
  run-time spellings of a non-ASCII name reach the tier, as they always
  reached the scoped table. Two exported constraints of the same bare
  name and arity are reported as ambiguous rather than resolved; a name a
  module keeps to itself is absent from the table and stays private.
- The `tellables-unqualified` reader splits a tell procedure's name
  without `Data.Text.breakOn` or `splitAt`, neither of which MicroHs's
  `Data.Text` exports, so the MicroHs build stays green; the ambiguity
  message it builds is unchanged.
- **Breaking:** the s-expression VM format is version 3. A program's
  header gains `(tellables-unqualified ...)`, the origin-less tier of the
  dynamic `tell/N` dispatch the prelude's rules resolve through.
  `deserialize` accepts only version 3; a version-2 dump is rejected at
  the version gate, as version 1 already was.

Aggregates are implemented for the core form and the predefined
aggregates ([docs/reference/aggregates.md](docs/reference/aggregates.md)).
A rule with a head aggregate fires at most once per combination of its
regular heads, and an aggregate may be written kept or removed.

- Goal occurrences: every CHR constraint conjunct of an aggregate goal
  is an occurrence of its type, tried when a constraint of that type is
  activated. A rule therefore fires whether its goal's constraints
  arrive before or after its regular heads.
- The removal step: a rule that removes a constraint which some
  aggregate goal observes retries those goal occurrences before its own
  body runs, so `\+`, `min` and `max` notice a constraint going away.
  Nothing is added to the runtime's `Kill`.
- `library(aggregates)` provides the aggregator constructor and the
  macros `count/2`, `sum/3`, `prod/3`, `min/3`, `max/3`, `avg/3`,
  `collect/3`, `exists/1` and `\+/1`, plus the prefix operators
  `?` and `\+`.
- The aggregate's `Result` is head-matched: a literal, a compound shape
  or a repeated variable is a test, and a variable the pattern has not
  bound yet is bound. A failed match makes the rule inapplicable. A `?`
  guard that cannot be decided makes the aggregate undefined (soft
  failure), not a query abort.
- New errors: `AggregateLocalEscapes` (YCHR-40003, a variable only an
  aggregate's goal binds is read by the guard or body),
  `AggregateNestedTake` (YCHR-40004, see nested aggregates above) and
  `AggregateResultNotMaybe` (YCHR-40005, the program declares no
  `maybe:just/1`).
- A constraint in an aggregate goal counts as a kept occurrence for
  `:- constraint_use` (YCHR-45001 applies).
- **Breaking:** the aggregate functors `aggregate/4`, `argmin/2`,
  `argmax/2`, `takemin/2` and `takemax/2` are reserved in head position
  (recognized before macro expansion, regardless of imports), and
  `?/1` is reserved everywhere: `'?'(G)` outside an aggregate goal is
  now `GuardOutsideAggregateGoal` (YCHR-20042) instead of an ordinary
  compound. A program that used those names as constraints or
  functions needs renaming.
- **Breaking:** `YCHR.Internal.Compile.Types.Occurrence` has a new
  `goalOcc` field.
- Not implemented yet: the aggregator typing (an aggregate's positions
  are not type-checked). A rule with an aggregate is exempt from the
  passive-occurrence optimization.

Goal macros follow the revised macro specification
([docs/reference/macros.md](docs/reference/macros.md)), and declaration
macros (`:- macro_decls`) are implemented.

- Declaration macros: `:- macro_decls Head ---> [Clauses].` or
  `:- macro_decls Name/N.` plus clauses. A use is a directive,
  `:- Name(Args).` or `:- M:Name(Args).`, and expands to top-level
  clauses. New errors: `MacroDeclsForbiddenClause` (YCHR-15023, no
  `:- module`, `:- use_module` or macro definitions in the output),
  `DeclMacroBuiltinDirective` (YCHR-15027, a declaration macro can't
  take a built-in directive's name and arity) and `MacroKindMismatch`
  (YCHR-20035, wrong kind of macro). Errors on generated code show the
  macro chain. Library macros are expanded when the stdlib is parsed.
- `--dump-splices` on `run`, `compile`, `check`, `gen-driver` and `repl`
  prints the clauses declaration macros spliced, to stderr. Goal macros
  are not dumped. `CompiledProgram` and `ExpandedModule` gain a
  `splices` field, and `runRepl` a `dumpSplices` argument.
- **Breaking:** unknown directives are now an error
  (`UnknownDirective`, YCHR-15024) instead of being ignored. Delete
  foreign Prolog directives like `:- dynamic`.
- **Breaking:** `macro_decls` is a new prefix operator (priority 1180).
  Parsed `Rule` and `FunctionEquation` have a new `expansion` field and
  `MacroDef` a new `kind` field. New constructors: `Error.DeclMacroErrors`,
  `StdLibError.StdLibExpansionError`, `RenameError.MacroKindMismatch`,
  and `ParseValidationError`'s `DeclMacroBuiltinDirective` and
  `MalformedDirective`, so exhaustive matches need updating.
- A built-in directive with arguments of the wrong shape (e.g.
  `:- module(42).`) is now `MalformedDirective` (YCHR-15028) instead of
  being dropped.
- **Breaking:** a macro body is a list literal,
  `:- macro both(X) ---> [a(X), b(X)].`. A body that is not one is
  `MalformedMacroBody` (YCHR-15022). `[]` expands to no goals: a rule
  body, query or disjunction branch left empty means `true`, a single-goal
  entry point rejects it, and a required head part left empty is
  `MacroEmptyHead` (YCHR-20034).
- A macro can have several clauses: `:- macro Name/N.` (or a list,
  `:- macro a/1, b/2.`) followed by
  top-level `Head ---> [Goals].` clauses, which must be contiguous
  (`DiscontiguousMacroClauses`, YCHR-15026) and declared
  (`UndeclaredMacroClause`, YCHR-15025). Further clauses for a one-line
  macro are `DuplicateMacro`.
- Head arguments are patterns, matched syntactically against the
  arguments as written; the first matching clause is used, and a use no
  clause matches is `NoMatchingMacroClause` (YCHR-20032).
- Macros may recurse. `MacroCycle` now fires only when a use is reached
  again with identical arguments up to variable renaming, chains
  deeper than 1000 are `MacroExpansionTooDeep` (YCHR-20033), and a use
  that causes more than 100000 expansions is `MacroExpansionTooLarge`
  (YCHR-20038). Recursive chains are shown collapsed in diagnostics.
- The construction primitives `'$compound'(F, Args)` and
  `'$atom'(Parts)` build terms in a macro body
  (`MalformedMacroPrimitive`, YCHR-20036); a primitive anywhere else is
  `MacroPrimitiveOutsideMacro` (YCHR-20037).
- `UnusedMacroParameter` covers any head variable used once in its
  clause, except `_` and variables whose name starts with `_`.
- The spec's codes for `MacroKindMismatch`, `MalformedMacroPrimitive` and
  `MacroPrimitiveOutsideMacro` moved to YCHR-20035–20037, since
  20029–20031 belong to the `tell/N` errors.
- The single-goal rejection `GoalRejection.MacroExpandsToConjunction` is
  now `MacroNotSingleGoal`, as it also covers macros that expand to no
  goals.

The Scheme backend implements `library(search)`'s `solve/1`, `findall/2`,
`fold_solutions/4` and `fail/0`, and `library(meta)`'s
`run_chr_session/1` and `run_chr_session_ep/1` (which are the same driver
on a fresh store). Eleven `search_*` golden directories plus `state_run`
and `run_chr_session_test` leave the Scheme harness's `HASKELL_ONLY`
list, and the new `search_index_undo` pins that a failed branch leaves
the store index as it found it. The driver forks the calling session
and undoes a branch through a trail (`scheme/ychr/trail.sls`) hooked
into every variable-cell, observer-list, growable-count,
suspension-flag, store-index (pointer and entries) and history write,
so a `solve` commits only the goal's own variables and a `findall` or `fold_solutions` leaves the
caller untouched. The generated library now carries what the driver needs:
one `register-goal!` per declared constraint from the compiler's symbol
table, one `register-short-export!` per exported `(name, arity)`, and the
compiler's inert-type vector as `%make-session`'s fifth argument — the
last of which is what keeps a deep search linear, since an inert type's
suspensions register no observers. Every search-related golden case now runs on both backends.

The Scheme backend's `print_store/0` and `write_store_to_list/0` (from
`library(meta)`) are implemented, so `write_store_to_list()` returns the
store as a list of constraints and `print_store()` prints one per line,
both module-qualified, instead of raising `not implemented`;
`write_store_to_list_test` leaves the Scheme harness's `HASKELL_ONLY`
list. The two share a port of the interpreter's
`getAllStoredConstraints`: every alive constraint, grouped by constraint
type in ascending index order and, within a type, in store order, with
each argument deeply dereferenced. As in the interpreter, a
`write_store_to_list()` value does not unify with the equivalent written
term — a qualified type is built as the surface `:` compound, not the
mangled functor a compiled term carries — while the printed form is the
same on both backends. The session grew a constraint-type-name table,
emitted by the generated library as `%make-session`'s fourth argument
(the compiler's mangled `vmName` per type; a hand-built session falls
back to the `c#type_N` label), and the shorter `%make-session` clauses
keep older generated libraries loading. `print_store` is pinned end to
end by the new
`test/scheme/test_golden.py::test_meta_print_store_end_to_end` (the
golden harness cannot carry a shared case, because the Haskell runner
compares bindings only); the primitives are pinned directly by
`scheme/test/test-runtime.scm`. See
[the Scheme backend gaps](dev-docs/SCHEME_BACKEND_GAPS.md).

`panic(string) -> any` is a new prelude function that aborts the run
with a runtime error carrying the given message. It returns no value, so
it fits any expression position. A panic in a rule guard is a hard
failure, not a soft one, and only `run_chr_session/1` catches it.

`\==` is the prelude's ask-disequality: `X \== Y` is true when the two
arguments are not structurally identical after dereferencing, so it is
the boolean negation of `==` and behaves the same way — no binding, the
same argument evaluation as any other call, and a normal answer on
unbound operands. It is declared at fixity 700, `xfx`, with the
comparison operators, and is marked `:- inline` like them. There is
still no `\=` (unifiability negation); `not(unifiable(X, Y))` remains
the way to write that. In a quoted atom a backslash escapes, so the
operator's own spelling is `'\\=='` (and `'\=='` was, and remains, the
atom `==`). The DSL gains the matching `(.\==)` sugar. As a
consequence the source printer now escapes a backslash, newline and tab
in a single-quoted atom, so an atom name containing one re-parses to
itself — `'\\=='` rather than the `'\=='` that decodes to `==`.

The interpreter's per-call local environment is one mutable array
instead of two slot-keyed `IntMap`s. `SlotProc` gains `slotProcSlots` —
the number of slots the procedure's body uses, the final value of the
phase's per-procedure counter, lazy like `slotProcBody` so that forcing
a procedure for its name, index, arity or kind runs no walk — and is
now exported with its fields but without its constructor, so a record
(the count, the arity and every body slot) can only come from the
phase's walk; `Runtime.Interpreter`'s `Env` becomes
`IOArray Int Cell`, where a cell holds a value, a constraint id, or
nothing. Reads and writes are `unsafeRead`/`unsafeWrite` bounded by the
slot count; the per-call `IORef Env` layer is gone (`withFreshEnv` is
now a `runReaderT`, and the `BSoftGuard` catch still sees the same
mutable array); and `bindParams`
allocates the environment after its arity check and writes one cell per
argument, so it becomes
`Name -> Int -> Int -> [CallVal] -> IO (Either String Env)`. The VM IR,
its s-expression format and the Scheme backend are untouched.

Measured on `make bench` (criterion, three interleaved rounds a side)
`typecheck/pairs_library` moves 118.99 ms → 115.45 ms (−3.0 %) and GHC
allocation on `check typechecker/*.chr` falls 3.5 %, at up to +2.4 % on
the call-and-bind microbenchmarks (a repeat run measured +2 % to +4 %);
under MicroHs `check
pairs_library` falls 36.6 % in reductions and `check leq` 35.2 % (≈ −40 %
and −37 % in runtime), `run --no-check fib(10)` 12.6 %, while `repl
--quiet` and `compile` are unchanged. See
`dev-docs/MICROHS_PERFORMANCE.md` §7C.2 for the full write-up.

The Haskell interpreter resolves its call targets when it lowers a
program, instead of looking each one up by name on every call. The
change is the remaining half of `dev-docs/PROJECT.md`'s interpreter
performance item 3 and lives entirely in the interpreter's slot phase
(`YCHR.Internal.Interpreter.Slots`): `SCallExpr` now carries a
`CallTarget` — the callee's index in the program's procedure list, or the
declared name as a fallback — and `SlotProgram` carries the index-keyed
table the interpreter reads (`SessionEnv.procEntries`). The VM IR, its
s-expression format and the Scheme backend are unchanged. Query-time
lifted lambdas are resolved against the union of the compiled names and
their own by `Slots.addProcedures`, and a hand-built `Program` passed to
`interpret` keeps the old name-based path and its `unknown procedure`
runtime error.

`YCHR.Internal.VM.Closure` is new: it checks that every `CallExpr` a
program carries, and every target of its `evaluables` and `callables`
tables, names one of its own procedures. `compileModules` asserts it with
an internal error (a miss is a compiler bug, not user input) and
`Session.withCHRExtra` checks query-time procedures and callables against
the unioned table; `test/YCHR/VM/ClosureTest.hs` pins the checker.

Internal API movement that goes with it: `SlotValExpr`'s `SCallExpr`,
`SlotProgram`'s fields, `SlotProc`'s new `slotProcName`/`slotProcIx`,
`SessionEnv.procEntries`, and `initSessionEnv`, which now takes a
`SlotProgram` in place of a `ProcMap`. Measured on `make bench`
(criterion, three interleaved rounds a side) `typecheck/pairs_library`
moves 137.0 ms → 134.1 ms (−2.1 %), most micro-benchmarks −1 % to −5.8 %,
and GHC heap allocation on `check typechecker/*.chr` +0.10 %; under
MicroHs `check pairs_library` falls 1.01 % in reductions and `check leq`
0.78 %, while the closure walk costs 0.74 % on a large `compile` and
1.0 M reductions on `repl --quiet` startup. The container choice mattered
on MicroHs: the table was a `Map Int`, because an `IntMap` lookup there
costs about 4 to 6 times a `Map Int` one (measured per lookup, key
construction excluded), and the entry below replaces it with an array.
See `dev-docs/MICROHS_PERFORMANCE.md` §7C.1 for the full write-up.

The interpreter's index-keyed procedure table is now a boxed
`Data.Array` rather than a `Map Int`: `SlotProgram.slotProcEntries` and
`SessionEnv.procEntries` change type. `lowerProgram` builds the array
with `listArray`, `callProcAt` reads it with `(!)` behind a bounds check
that keeps the "stale procedure index" report, and `Slots.addProcedures`
extends it by `elems` on the cold query-time-lambda path; the
name-keyed `slotProcedures` map is unchanged, as are the VM IR, its
s-expression format and the Scheme backend. The package now depends on
`array` (MicroCabal rewrites that name to `array-mhs` for the MicroHs
build). Measured on `make bench` (criterion, three interleaved rounds a
side) `typecheck/pairs_library` moves 119.90 ms → 117.97 ms (−1.61 %),
`fib` −2.41 %, `graph_test` −4.68 %, and `search_label`,
`search_label_alt` and `search_generate` −2.7 % to −3.5 %, while the
sub-20 µs benchmarks are flat, and GHC allocation on
`check typechecker/*.chr` falls 0.26 %; under MicroHs `check pairs_library`
falls 1.02 % in reductions and `check leq` 1.09 %, while `repl --quiet`
and `compile` are unchanged. See
`dev-docs/MICROHS_PERFORMANCE.md` §7C.8 for the full write-up.

The s-expression VM format is now version 2, a breaking change. The
`push-frame` statement previously emitted its label, file and
pretty-printed source fields as bare atoms, so a dump containing a rule
or a user function — where those fields contain spaces, commas or
parentheses — could not be re-read by `deserialize`. Those three fields
are now quoted strings and the line and column fields are integers, so
`deserialize . serialize` is the identity again. A dump written at
version 1 is no longer readable and is rejected as an unsupported VM
version.

The MicroHs executable no longer decodes its bundled resources at run
time. A new build step, `make resources`, runs `ychr-codegen` over
`libraries/*.chr` and `typechecker/*.chr` and writes the decoded standard
library and type-checker to `generated/` as literal Haskell data, which
the MicroHs provider (`src/mhs/YCHR/Embedded.hs`) compiles instead of
reading anything from disk. The generator is `codegen/Main.hs` and its
emitter lives in `embed/YCHR/Embedded/Generate/`, so `test:ychr-tests`
exercises it (`YCHR.GenerateTest`); the modules are listed in the
executable's `other-modules` and `autogen-modules` under `if impl(mhs)`,
and only `generated/README.md` is committed, because Cabal rejects an
`hs-source-dirs` entry that names a missing directory even in a
conditional for another compiler. The MicroHs binary therefore starts
without parsing the standard library or compiling the checker, and it no
longer honours `YCHR_LIB_DIR`: its resources are always the ones it was
built with. `mcabal build` must follow `make resources` (or `make
mhs-build`); GHC builds are unchanged and keep the Template Haskell
splice, and the library keeps `YCHR.Internal.Resources` for embedders and
the GHC test suite. Measured on the workloads in
`dev-docs/MICROHS_PERFORMANCE.md`: startup (73.4 M → 7.5 M reductions,
0.81 s → 0.14 s), `run --no-check` on `leq` (0.704 s → 0.08 s),
`check leq` (7.94 s → 4.07 s), `check pairs_library` (17.6 s → 13.4 s).
The library gains `YCHR.Internal.Runtime.Session.mkSessionInput`, which
builds a `SessionInput` from a VM program, its export tables and its
operator table, so the generated module and the compiler's own pipeline
construct identical values.

`read_term_from_string/1` now parses with the program's operator table
instead of the built-in one. The table is `CompiledProgram.opTable` —
the built-ins merged with every operator the loaded modules declare or
import, which is the same table `YCHR.Run.prepareGoal`, the REPL and
`:info` already parse with — so a string read at run time can spell the
prelude's arithmetic and comparison operators: with `go(S, R) <=> R is
read_term_from_string(S).`, the goal `go("1 + 1", R)` binds `R = 1 + 1`
(where it used to fail with `YCHR-60001`, `unknown operator: +`), and an
operator a module declares for itself is readable too. A string naming
an operator that is neither built-in nor declared by a loaded module
still fails with the same parse error. The interpreter's pretty-printer is
unchanged, so a user-declared operator still prints as a compound there. API
changes that go with it: `SessionEnv` and `SessionInput` gain an
`opTable` field, `initSessionEnv` and `mkSessionInput` take the table as
an argument, `emitTypeChecker` emits it as a `PExpr.mkOpTable` literal
(the VM program carries no operator information), and a hand-built
session (`initSessionEnv` without a program, `interpret`) gets
`builtinOps` exactly as before.

The Scheme backend now follows it. The new `(ychr optable)` library owns
the operator table (the `builtinOps` transcription, `make-op-table`, the
lookups); the backend emits the program's merged table as a
`(make-op-table (quote ((FIXITY TYPE "name") …)))` literal in the
generated library's session thunk, and the session record gains an
immutable `op-table` field. `%make-session`'s new three-argument clause
installs it, while the one- and two-argument clauses install the
built-in table a hand-built session gets, mirroring `initSessionEnv`'s
`builtinOps` default. Every parser procedure of `(ychr read)` now takes
the table and consults it instead of a module-level constant. This also
required the binding printer: `pretty-term` rendered every compound as
`functor(args)`, so a reader that could read `1 + 1` would still have
printed `'+'(1, 1)`. `(ychr pretty)` now ports `prettyPrec`/`prettyOps`
— infix, prefix and postfix rendering with precedence-based
parenthesization, the `:`/`,`/`;` spacing rules, the
`fun(…) -> … end` lambda form and argument-precedence list elements —
over a `runtimeToPExpr`-shaped intermediate, keeping the fixed
built-ins-plus-arithmetic table the reference printer uses, so a
user-declared operator still prints as a compound.
`("read_term_test", "arith_op")` left `HASKELL_ONLY_CASES`, and the new
`declared_op` golden case pins that a program-declared operator is
readable and prints as a compound on both backends.
`generateScheme` takes the operator table as a third argument, and the
scheme runtime tests pin both the session's table and the printer's
operator forms.

`read_term_from_string/1` now resolves the surface spelling
`fun name/arity` to a first-class function reference, on both backends.
The reader has no renamer, so it used to return the parsed `fun`
compound as data and a later `call/N` failed with `YCHR-60001`,
`call: no matching closure`; it now rewrites every well-formed
`fun name/arity` to the canonical `'/'("module:name", arity)` closure a
compiled occurrence of that spelling produces, so
`F is read_term_from_string("fun '+'/2"), R is call(F, 1, 1)` binds the
`prelude:+/2` reference and `R = 2`. Because there is no module context
at run time, an unqualified name resolves against every function of the
loaded program — the same view a top-level goal has — and the
`module:name` spelling (accepted only by this reader) picks one exactly,
which is also how to disambiguate. An unknown name, or two modules
declaring the same base name and arity, raises a general runtime error
naming the reference. A `fun` shape that is not a reference spelling
(`fun X/1`, an arity that is not a non-negative integer, a lambda's
parameter list) stays an ordinary term, and the reader still does not
implement `quote/1`. The
resolution lives in `YCHR.Internal.Meta` (interpreter) and `(ychr read)`
(Scheme), and reads the identity back off the session's callables keys,
so a resolved reference always dispatches. Pinned by
`test/golden/read_term_funref_test/` on both backends, by
`YCHR.MetaTest` and the `%read-term-from-string` group in
`scheme/test/test-runtime.scm`, and by a REPL case.

The same resolution now covers a `fun name/arity` term assembled at run
time rather than read from a string. `'$call'` dispatch
(`applyClosure` / `%apply-closure`) accepts the surface shape
`fun('/'(name, arity))` — what `list_to_compound`, a host call, or
unification builds — and resolves the flat name against the callables
table, with the same matching rules as the reader, so
`F is list_to_compound([quote('fun'),
list_to_compound([quote('/'), quote('+'), 2])]), R is call(F, 1, 1)`
binds `R = 2`. The term keeps its surface shape (it is not rewritten to
a compiled closure), and the resolution runs only after the ordinary
closure key misses and only for a `fun`-headed value, so the common
dispatch path is untouched. A name that resolves to nothing, or to
several functions at that arity, or an application at an arity the term
does not record, leaves it uncallable and reports the ordinary
`call: no matching closure`. Pinned by `test/golden/dynamic_funref_test/`
on both backends, the `%apply-closure` group in
`scheme/test/test-runtime.scm`, and a REPL case.

There is now a web playground: the whole compiler — front end, VM
compiler, interpreter and the optional type checker — built to
WebAssembly by MicroHs and Emscripten, behind a static page with a
program editor and a REPL. `make playground-emsdk` fetches the
Emscripten SDK into a gitignored `.emsdk/`, `make playground-wasm`
builds `playground/build/ychr-pg.{js,wasm,data}`, and `make
playground-serve` serves the page. The page reaches the compiler through
five `foreign export ccall` entry points that take and return UTF-8 C
strings carrying a `status\n\npayload` response envelope; the payload is
the CLI's own text — the same diagnostics, warnings and bindings, ANSI
colours included — with one addition, a short "Loaded N constraint(s)"
line after a successful reload. Reload and goals behave like
`--no-check`, and compile with `includeStdlib = False` as every CLI
command does, so the bundled libraries are pulled in only as far as the
program's own `:- use_module` clauses reach. Type checking is a separate
button, and it reloads the editor before checking, so what it reports on
is always what is in the editor; the first press also compiles the CHR
checker itself, and later presses reuse it. Nothing in the library's public API changes: the bridge
logic is `YCHR.Playground` (an internal module of a new
`ychr-playground` component, built by GHC for the test harness), and the
WASM entry point is compiled by `mhs` directly. `YCHR.Internal.Repl` now
also exports `modulesText`, `declarationsText` and `infoText`, the pure
renderings behind `:list_modules`, `:list_declarations` and `:info`, so
the page prints the terminal REPL's output instead of a second copy of
it. See [`docs/how-to/web-playground.md`](docs/how-to/web-playground.md).

The parsed AST's `Declaration` no longer has partial record fields:
the constructors that carry fields now take their own
single-constructor record (the operator alternative already took
`OpDecl`), so every field projection is total and GHC 9.14's
`-Wincomplete-record-selectors` no longer fires anywhere in this
codebase. The suppression the build carried for it in `ychr.cabal` is
gone. As a side effect, `YCHR.DSL.declaring` no longer crashes the
renamer when handed an operator declaration; operators and type exports
belong on the export list.

The Scheme backend no longer allocates a `call/cc` escape for every
procedure. A procedure whose `Return`s can only leave it from tail
position — every prelude arithmetic and comparison helper, most user
functions, and every `tell`/`activate`/`occurrence` whose early drop is
not inside a partner loop — now compiles to a plain value-producing
expression; only a `Return` trapped inside a `Foreach` or
`DrainReactivationQueue` body keeps the `call/cc` and its `%return`
binding. The loop escapes follow the same rule: `Break` and `Continue`
get their `call/cc` at the loop that owns the label, and only when the
loop body names that label (the compiler emits `Continue` for
backjumping but never emits `Break`, so the outer loop escape disappears
from generated code entirely). `call/cc` captures the continuation on
every call, so the unconditional wrapper made a non-tail-recursive
procedure pay O(depth) per call and O(depth²) per run: the report's
`sum(2000)` program goes from ≈1.4 s to 3.7 ms on Guile. Measured with
the Guile suite (`BENCHMARKS.md`'s previous medians as the before
column): `fib(20)` 531 → 128 ms, `list_sum` 46 → 2.3 ms, `maplist`
97 → 3.9 ms, `leq_closure` 71 → 47.5 ms, and the new `sum(2000)` case is
3.7 ms; `session` and `guard` are unchanged and `graph` improves slightly
(0.31 → 0.26 ms). On Chez, whose
`call/cc` is cheap, `fib` goes 1.66 → 1.0 ms and the list cases move by a
few hundredths of a millisecond, with `leq_closure` inside the suite's
run-to-run spread. The emitted VM, its serialization, the runtime ABI and
the runtime libraries are untouched; the change is confined to
`YCHR.Internal.Backend.Scheme`, and a codegen unit test
(`YCHR.Backend.SchemeTest`) pins that a tail-return program emits no
`call/cc` while a loop-trapped `Return` still does.

The Scheme backend now implements the paper's *Indexing* optimization
(§5.3), the same one the Haskell runtime gained earlier, with the same
interface and the same on-demand threshold. The compiler was already
emitting the `Foreach` index conditions its guard equalities imply; a
generated loop now answers such a condition from a key bucket plus the
position's non-ground fallback set instead of scanning the whole type
bucket, exactly as the interpreter does. The compiler emits the
`(constraint type, argument position)` pairs the program looks up through
an index condition (`YCHR.Internal.VM.Index.indexablePositions`) as a
second argument to `%make-session`; the session files every store whose
type has such a position once the type's bucket reaches `indexThreshold`,
and a `Foreach` whose condition can drive the index is compiled to a
loop-entry lookup that hands the first usable key to
`candidate-suspensions`.

The index may only narrow the iterator, never lose a candidate. A
suspension is filed under a key only when its indexed argument was fully
ground when it was stored — a suspension stored with an unbound argument
goes to the position's fallback set, which every lookup for that position
scans, and binding that argument later does not move it — and candidates
stay in ascending store order, so rule-firing order is unchanged. A
lookup whose type has not reached the threshold, whose condition names a
position the store does not index, or whose candidate set would not be
smaller than the whole bucket is the `store-snapshot` scan it was before.
A condition may only be evaluated eagerly at loop entry if it is total:
`nonRaising` moves to `YCHR.Internal.VM.Index` for this (the interpreter
keeps the same predicate over its slot AST, and the build's exhaustiveness
checks keep the two in step), and the generated code short-circuits the
key bindings on the type's index state, so an unindexed type evaluates no
condition at all.

Keys are ordinary Scheme data compared with `equal?` — `(num . n)`,
`(atom . s)`, `(text . s)`, `(bool . b)`, and a structural
`(term functor key …)` — normalized so that key equality is never finer
than ask-equality (`equal?/chr`): `0.0` and `-0.0` share a key even though
`eqv?` distinguishes them, and every NaN shares one. Terms are keyed by
functor and arguments, never by identity: `equal?` on a record would
compare by identity, and a bucket keyed that way could never be found.
The Scheme runtime restores that index through the search driver's trail,
so a branch never answers from slots a restored store no longer has.

Measured on this machine by interleaving three default rounds of the Guile
suite against a build of the parent commit (min ms, median of the three
rounds): `leq_closure`, the store-heavy transitive closure whose `leq`
bucket reaches the hundreds, falls from 199.8 ms to 70.3 ms — **−65%**
(medians 200.0 → 70.6 ms). Everything else is within the suite's
run-to-run spread except `graph`, a sub-millisecond case whose types stay
below the threshold: it pays the one per-loop type-index check and goes
0.29 → 0.31 ms median (≈20 µs, +7%) — nothing measurable on Chez — while
the case that does index saves ≈130 ms per iteration. On Chez Scheme the same rounds give `leq_closure`
1.81 → 0.69 ms (**−62%**) with every other case unmoved. The Haskell
suite is unchanged: the VM and the interpreter are untouched apart from
the shared `nonRaising` move.

No change to the emitted VM, its serialization or its format version: the
index is a runtime-only implementation of the `Foreach` interface. The
Scheme runtime gains `scheme/ychr/store.sls`'s index
(`index-threshold`, `make-index-positions`, `make-store-index`,
`indexed-positions-for`, `candidate-suspensions`) and
`scheme/ychr/var.sls`'s `ground-key` / `add-observer-and-key` (one
traversal per stored argument registers the observers *and* computes an
indexed argument's key). `%make-session` gains an optional second
argument — the compiler-emitted position alist — with a one-argument
`case-lambda` clause so hand-built sessions (the unit tests) keep working
and simply do not index; the session record gains `index-positions` and
`store-index`. `test/golden/index_ground_fallback` gains a `compound`
goal (a lookup keyed by a ground compound) and now exercises the indexed
path on the Scheme backend too, and `scheme/test/test-index.scm` pins the
candidate lists and key normalization directly.

The Haskell interpreter no longer runs the VM AST. It runs a second,
interpreter-owned AST — the new `YCHR.Internal.Interpreter.Slots` — in which
every local variable is a per-procedure integer slot, and its local
environment is an `IntMap` keyed by that slot instead of a `Map` keyed by
`Name`. The VM identifies a local by name because that is what the code
generation backends need: `YCHR.Internal.Backend.Scheme` emits a
target-language binder per local (`let (mangle-name n) …`, and a `let`
for a `Foreach` loop variable), where the target's own lexical
addressing already does what a slot does and where the emitted
identifier has to be a name anyway; the planned JavaScript backend is a
code generator too. A tree-walking interpreter is the one backend that
maintains a per-call environment itself, and it was paying a `Text`
comparison and a `Map` rebalance for every variable access and every
binding.

The phase is total and structure-preserving: every VM `Stmt`, `ValExpr`,
`BoolExpr`, `IdExpr` and `CallArg` constructor has exactly one
counterpart, and the lowering rewrites nothing but the local-variable
references and binders. A VM constructor added without its counterpart
makes the lowering non-exhaustive — a compile error under
`-Wall -Werror` — which is what keeps the phase from going silently
stale. A name the walk cannot place gets a fresh slot that nothing
binds, so the interpreter still reports its own "unbound variable"
runtime error rather than the phase failing. Slots are numbered from one
counter per procedure, shared by both kinds, because a parameter is
heterogeneous at run time: `bindParams` binds by the runtime tag of the
argument it is handed, so parameter *i* must be slot *i* whether the
value lands in the value map or the id map.

The phase is derived once at compilation and carried lazily on
`CompiledProgram.slotProgram`, in the same place as `indexPositions` and
for the reason those lazily derived fields exist: a session is created per goal, and the
compiled type-checker is 901 procedures (856 KB of serialized VM), so
lowering per session would rewrite the program before a short goal had
done any work. `SessionInput` gains `slotProgram` in place of its
procedure table, and query-time lifted lambdas are lowered with
`lowerProcedure` before they are merged into the session's procedure
map. `YCHR.Internal.Runtime.Monad`'s `ProcMap` is now
`Map Name SlotProc`, and `YCHR.Internal.Runtime.Interpreter.bindParams`
takes the callee's arity rather than its parameter-name list.

Measured on this machine by interleaving the benchmark binary against
one built from the parent commit, three rounds a side (the same setup
`dev-docs/PROJECT.md` describes; each side's own spread is under 2.5%):
every benchmark is faster and none is slower. `typecheck/pairs_library`
372.8 ms → 324.0 ms median, **−13.1%**; `leq_closure` 17.89 → 16.16 ms
(−9.7%); `fib` 1.103 → 0.981 ms (−11.1%); `graph_test` 124.2 → 108.2 µs
(−12.9%); `sum_list_test` 33.86 → 29.41 µs (−13.1%); the four search
benchmarks −5% to −6%; `guard` −3.9% and `leq` −0.8%. The fine profile
(`ychr check typechecker/*.chr +RTS -p`, `-fprof-auto`) goes from 25.33 s
and 20.93 GB to 18.16 s and 19.30 GB, with `Text` comparison down from
9.3% of individual time to 4.7%, `bindParams` 4.0% → 1.8%, `insertVal`
3.8% → 1.8%, and `Map`'s `balanceL`/`balanceR` gone from the report.

No change to the emitted VM, its serialization or its format version, and
no change to the Scheme backend or its runtime: the phase is a private
view the Haskell interpreter owns. This is the one compiler-to-runtime
import edge in the tree — `YCHR.Internal.Compile.Pipeline` imports the
phase to derive it — and the phase module is a leaf (data types and
total pure functions over the VM types, with no monad, `IORef` or IO), so
the edge carries no runtime machinery. Breaking: `CompiledProgram` and
`SessionInput` no longer carry `procIndex`; the slot phase replaces it.
See [the design notes](dev-docs/PROJECT.md#haskell-interpreter-performance)
and [the invariants](dev-docs/INVARIANTS.md).

The Haskell runtime now implements the paper's *Indexing* optimization
(§5.3). The compiler was already emitting the `Foreach` index conditions
its guard equalities imply — `leq(X, Y), leq(Y, Z) ==> leq(X, Z)` iterates
`leq` with `arg 1 == X`, and so on — but the runtime answered each of them
by scanning the whole type bucket. It now keeps a per-argument index for
exactly the `(constraint type, argument position)` pairs some `Foreach`
condition names, derived from the program by the new
`YCHR.Internal.VM.Index.indexablePositions`, and answers such a lookup
from a key bucket plus the position's non-ground fallback set.

The index may only narrow the iterator, never lose a candidate: the
per-candidate condition check (`checkConditions`) is still the decision
procedure. A suspension is filed under a ground key only when the indexed
argument was fully ground when it was stored — a suspension stored with an
unbound argument goes to the fallback set, which every lookup for that
position scans — and candidate lists stay in store order, so rule-firing
order is unchanged. Key equality is deliberately never finer than
ask-equality (`equal`), which is why `-0.0` and `0.0` share a key and
every NaN shares one. A lookup whose condition value is not fully ground
at loop entry, or whose expression could raise, falls back to today's
scan, unchanged: an index cannot hold a key that a later binding would
move.

Indexing is also on demand, so the change is win-or-neutral rather than a
small tax on small stores. A type is not indexed until its bucket reaches
`YCHR.Internal.Runtime.Index.indexThreshold`, at which point the whole
existing bucket is filed in one pass; a lookup for a type that is not
indexed yet, or whose candidate set would not be smaller than the bucket,
is exactly the scan it was before. Two store-side costs made this
necessary on the benchmark suite rather than merely prudent: an entry is
filed per store whether or not anything looks it up — the cost that fell
on `graph_test`, +13% with the index from the first store — and deriving
the lookup key per loop entry is wasted when the type has no index.

Measured on this machine by interleaving the benchmark binary against one
built from the parent commit, three rounds a side (the same setup
`dev-docs/PROJECT.md` describes; run-to-run spread is a few percent):
`leq_closure`, the store-heavy transitive closure whose `leq` bucket
reaches the hundreds, falls from a 38.2 ms median (39.1, 38.2, 37.3 ms) to
19.0 ms (18.9, 19.0, 19.1 ms) — **−50%**. Everything else moves within the
spread: `typecheck/pairs_library` 387.0 ms → 387.0 ms (its type arguments
are mostly not ground when stored, so the index has little to prune),
`graph_test` 125.2 → 127.1 µs, `leq` 7.19 → 7.04 µs, `fib` 1.135 → 1.135 ms,
`sum_list_test` 36.4 → 34.3 µs, and the four search benchmarks by 0–3%.

No change to the emitted VM, its serialization or its format version: the
index is a runtime-only implementation of the `Foreach` interface, and
`docs/reference/vm.md` is untouched. The compiler does change in one
respect — see the `CompiledProgram` field below — but only by exposing a
derived fact about the program it was already producing. The Scheme
runtime keeps scanning, as it does for
`inert-types`. New modules `YCHR.Internal.Runtime.Index` (the keys and the
index state) and `YCHR.Internal.VM.Index` (which positions a program looks
up through an index condition, over the IR, so the compiler can compute
it); `YCHR.Internal.Runtime.Store` gains `indexedPositionsFor` and
`candidateSuspensions`, and `YCHR.Internal.Runtime.Var` gains `groundKey`
and `addObserverAndKey` (one traversal per stored argument now registers
the observers *and* computes an indexed argument's key). `SessionEnv` gains
`storeIndex` and `indexPositions`, `initSessionEnv` takes the indexable
positions next to the inert types, `StoreSnapshot` carries the index so a
search restores it with the store, and
`YCHR.Internal.Runtime.Search`'s private `StoreIndex` newtype — a store
slot — is renamed `StoreSlot` to free the name. `CompiledProgram` and
`SessionInput` gain a lazily computed `indexPositions` field, in the same
place as the interpreter's procedure table: deriving the set walks every
procedure of the program, prelude included, and a session is created per
goal, so recomputing it per session costs a short goal several percent.
See
[the design notes](dev-docs/PROJECT.md#constraint-store-implementation).

Breaking: the serialized VM program now carries a VM format version.
`serialize` writes `(version 2)` as the first child of `vm-program`, and
`deserialize` accepts only that version: a unit declaring any other
`version`, or none at all — version 0, the pre-versioning format — is
rejected with an error naming the version it found. The version is
checked before the program body, so a dump from an unknown format fails
as a version mismatch rather than as whatever unknown construct it would
have hit first. This makes a stale `.vm` dump fail loudly instead of
being half-read, and matches the rule that each YCHR release supports
exactly one VM version. `YCHR.Internal.VM.SExpr` exports the new
`vmVersion` constant; the `callables` and `inert-types` entries remain
optional on read within a supported version. See
[the VM reference](docs/reference/vm.md#top-level-structure).

Breaking: `'$call'` no longer compiles to a per-arity `call_N` dispatcher
procedure. A dynamic call — `'$call'(F, A1, …, An)`, and so the prelude's
`call/N` family and every first-class function value — now compiles to
the new `ApplyClosure` VM construct, which the runtime resolves in one
lookup through a new *callables* dispatch table on the VM `Program`,
mirroring the *evaluables* table the `is` deep-evaluator already
consults. The table maps a closure's `(functor, identity field, declared
arity)` to the `func_*` procedure that implements it: `"/"` plus the
flattened source name (`module:name`) plus the recorded arity for a
function reference, `__closure` plus the lifted lambda's identifier plus
the arity it is applied at for a lambda closure. Per-`'$call'` cost no
longer grows with the number of functions and lifted lambdas the program
(including every imported library) defines. Semantics are unchanged,
including both failure modes — an unbound closure is still an
instantiation error a rule guard can catch and retry, and a non-callable
or a wrong-arity application still raises `call: no matching closure` —
and `'$call'` still accepts one to ten arguments (`YCHR-16022`), a limit
that is now a surface-language choice rather than an implementation
artifact. `YCHR.Internal.Compile.genCallFunDispatches`, `callFunProcName`,
`PKCallDispatch` and the `(call-dispatch …)` serialization tag are gone;
`Compile.buildCallables` replaces them. `Program` gains a `callables`
field, serialized after `evaluables` and optional on read like
`inert-types`, and `ValExpr` gains `ApplyClosure`. Measured on this
machine by interleaving the benchmark binary against one built from the
parent commit, `typecheck/pairs_library` drops from a 178.4 ms median to
155.0 ms (−13%; a second five-round comparison gives 183.2 ms to
157.1 ms, −14%; the new binary is faster in all ten pairs), and the two
most `'$call'`-heavy micro-benchmarks move with it: `sum_list_test` by
48% and `lambda_test` by 33%.

Runtime API changes that go with it: `YCHR.Internal.Runtime.Monad.initSessionEnv`
takes the callables registry, `SessionEnv` gains a `callables` field,
`YCHR.Internal.Runtime.Session.withCHRExtra` / `withCHRExtraTraced` take
an extra callables argument, and `YCHR.Run.PreparedQuery` gains an
`extraCallables` field — all because a query's lifted lambdas now
contribute table entries instead of regenerated dispatch procedures. The
Scheme runtime gains `register-callable!` and `%apply-closure`, and its
session record gains an immutable `callables` field (a breaking change
for direct `make-session` callers). `ychr gen-driver` emits
`%apply-closure` for a `'$call'` in a goal instead of a `call_N`
identifier, and encodes a goal-side function reference with the
flattened `module:name` identity the table is keyed on, correcting an
encoding that could never have matched. See
[the VM reference](docs/reference/vm.md#closure-application).

The `ychr` CLI accepts `--no-check` on `run`, `compile`, `gen-driver`
and `repl`. It skips the optional type checker entirely — the
whole-program check and the per-goal / per-query check — so a program
with type errors still runs, compiles or generates a driver, and no
`2x1xx` type warnings are reported. Type errors then surface as runtime
errors, if at all. Compilation errors (parse, collect, rename, resolve,
desugar, compile) still fail, and `--Werror` still treats the remaining
compile and rename warnings as fatal. `ychr check` keeps checking
unconditionally and does not accept the flag.

The library gains `YCHR.Run.prepareQueryUnchecked` — `prepareQuery`
without the type check, the function behind the REPL's `--no-check`
path, and the missing companion to the existing checker-free
`runGoalConstraint` / `resolveQueryGoals`. `YCHR.Internal.Repl.runRepl`
now takes its checker as `Maybe SessionInput`, with `Nothing` meaning
"do not check" (the CLI passes `Nothing` under `--no-check`); its other
arguments are unchanged. See
[the type system reference](docs/reference/type-system.md) and
[the REPL reference](docs/reference/repl.md).

Breaking: the `ychr` library no longer embeds anything at compile time,
and the two resources it used to bake in are now explicit arguments.
The bundled standard library is a `StdLib` — a newtype over the parsed
`libraries/*.chr` modules in `YCHR.Internal.StdLib`, produced by
`parseStdLib` (whose return type changed from `Map Text Module`) — and
every public entry point that compiles takes it first: `compileFiles`,
`compileModules`, `compileParsedModules`, `YCHR.Convert.runQuery` /
`runQueryWith` / `runQueryWithHostCallRegistry`, `YCHR.DSL.runDSL` /
`runDSLWithHostCallRegistry`. The compiled type-checker is a
`SessionInput` — built by `YCHR.Internal.TypeCheck.Compiled`'s
`compileTypeCheckerModules`, which now takes the `StdLib`, and no longer
a `typeCheckerProgram` CAF — and every public entry point that
type-checks takes it first: `typeCheckProgram`, `typeCheckGoals`,
`prepareQuery`, `runPreparedGoal`, `runProgramWithGoal`,
`runProgramWithQuery`. The `GoalDSL` runners and `runQueryCompiled*`
never type-check and keep their signatures.
`YCHR.Internal.StdLib.stdlib` and
`YCHR.Internal.TypeCheck.Compiled.typeCheckerProgram` are gone; the
`ychr` executable, tests, benchmark and `stlc` example build the values
they need from the Template Haskell embedding in the new shared `embed/`
source directory (`YCHR.Embedded`), so `library ychr` no longer depends
on `template-haskell`. See
[the embedding guide](docs/how-to/embed-a-chr-module.md#5-supplying-the-resources).

The `ychr` executable now builds and runs under MicroHs, where the last
Template Haskell holdout on its path has a run-time twin. `YCHR.Embedded`
gained `loadResources :: IO (Either Text Resources)`, implemented two ways
and switched by `hs-source-dirs` in `ychr.cabal`: GHC keeps the splice and
returns the compile-time values, while MicroHs compiles the new
`src/mhs/YCHR/Embedded.hs`, which re-exports the loader in the new library
module `YCHR.Internal.Resources`. That loader reads `libraries/*.chr` and
`typechecker/*.chr` under `$YCHR_LIB_DIR`, or the current directory when
the variable is unset or empty, so a MicroHs-built `ychr` must run from a
YCHR source tree or be pointed at one. The CLI loads its resources once,
after parsing its command line (so `--help` needs no source tree), and
threads them through its subcommands; the GHC binary still consults no
directory at run time. Under MicroHs the commands work. (Help and
usage screens used to trip a MicroHs bug in `Data.Text.replicate`; fixed
upstream, see the MicroHs pin bump above.) See
[the embedding guide](docs/how-to/embed-a-chr-module.md#5-supplying-the-resources).

Fix: a build with `profiling: true` in `cabal.project.local` now links.
The four components that compile the `embed/` splices declare
`other-extensions: TemplateHaskell` (through the new `th-embed` common
stanza in `ychr.cabal`). Cabal never reads `LANGUAGE` pragmas; it reads
`other-extensions` to decide which build ways a component needs, and that
is what makes it also build those components the way GHC's splice
interpreter can load them. Without it the profiled build died with
`cannot find object file ... .dyn_o while linking an interpreted
expression` ([haskell/cabal#5961](https://github.com/haskell/cabal/issues/5961)).
Unlike `default-extensions` the declaration is not passed to GHC, so it
does not enable `TemplateHaskell` in modules that do not already opt into
it.

Breaking: the wildcard is gone from the runtime. `YCHR.Run.Value` no
longer has a `VWildcard` constructor, the VM `Literal` type no longer
has `WildcardLit`, the serialized `.vm` format no longer accepts a
`wildcard` atom, and the Scheme runtime no longer exports `*wildcard*`
or `wildcard?`. `read_term_from_string("_")` now produces a fresh
logical variable instead of that non-binding value, and so does
`YCHR.Convert.resultToValue` applied to a `Wildcard` term. The change is
safe to make because nothing legitimate produced one: `_` is an
anonymous variable (see the fix below), and a value that matches
everything while binding nothing has no place in an evaluated position.

Fix: an anonymous `_` written outside a rule head or equation pattern is
now a fresh logical variable, one per occurrence, instead of the
non-binding wildcard value. A constraint told with it is registered as
an observer and reactivated when the variable is later bound, so
`m @ go(X) <=> f(X), X = 1.` with `r @ f(N) <=> N == 1 | out(ok).` now
tells `out(ok)` for `go(_)` exactly as it does for `go(_X)` and
`go(Y)`; it previously left `f` stranded and asleep. The lowered form is
`new-var`/`(make-var %s)` — see the
[language reference](docs/reference/language.md#tell-side-evaluation)
and the [VM reference](docs/reference/vm.md#literals).

Fix: `ychr repl` no longer aborts when the history file is unusable. If
the XDG data directory cannot be created, or the history file is not
writable or not readable (or is a directory), the REPL starts with
history disabled and reports `REPL history not available` on stderr
(`--quiet` suppresses it). See the
[REPL reference](docs/reference/repl.md#history).

Fix: `ychr gen-driver` compiles a `host:` call in a goal argument to the
same runtime procedure the compiled library uses. It previously emitted
a `host__<name>` identifier that no Scheme module defines, so a driver
generated from a goal such as `go(host:'+'(1, 2), R)` failed under Guile
with `Unbound variable: host__+`; it now emits `(%add (deref 1)
(deref 2))` and threads the session for `copy_term`, matching the
compiled-library path.

New: first-class application now covers arities 1 through 10. The
wired-in dynamic call primitive `'$call'` previously dispatched only
arities 1 and 2; the compiler now emits `call_1` … `call_10`
dispatchers, and the prelude's typed family grows to match, adding
`call/4` … `call/11` (one overload per arity, so `'$call'` no longer
has to be reached for directly).

- The prelude is imported in full by every module, so a module that
  declares its own `call/4` … `call/11` now collides with the prelude
  (`YCHR-20001`), exactly as any other prelude name would.
- A `'$call'` outside the supported range is rejected during
  resolution with `YCHR-16022` instead of lowering to a `call_N`
  procedure the compiler never emits. That covers both ends: a callee
  applied to no arguments (or a bare `'$call'`) is no longer silently
  treated as a data term, and a call wider than ten arguments is no
  longer deferred to a runtime miss. This covers programs, queries and
  generated drivers, since all of them translate surface `'$call'`
  through the same resolver.
- Lambdas no longer contribute dead dispatch branches. A closure can
  only be invoked at the arity its source lambda declared, so
  `genLambdaBranch` emits one branch for that arity instead of one per
  arity up to the lifted function's total (captures included) arity.
  This keeps the extra dispatchers from multiplying the size of
  lambda-heavy VM programs.
- A `call_N` dispatcher no longer re-tests the closure shape and arity
  in every function-reference branch. Every function reference has the
  form `'/'(Name, Arity)`, so the branches shared those two tests and
  differed only in `Name`; they are now hoisted into one guard around
  the whole function-reference block, and the name is extracted once,
  leaving a single comparison per branch. Over five interleaved
  `cabal bench` rounds `typecheck/pairs_library` is 185 ms against a
  252 ms baseline, with the gains concentrated in the `'$call'`-heavy
  programs (`sum_list_test` 34.0 µs → 26.6 µs, `lambda_test`
  10.2 µs → 8.3 µs, `search_deep` 69.0 ms → 51.7 ms). The scan over
  same-arity function names is still linear; keying the dispatch on
  `(Name, Arity)` remains the asymptotic fix (see the roadmap in
  `dev-docs/PROJECT.md`).
- See the [language reference](docs/reference/language.md).

New: refinement-predicate declarations. A closed `:- function` with the
signature `name(any) -> bool` may carry a `refining` clause naming the
type a successful call proves of its argument:

```prolog
:- function is_list(any) -> bool refining list(A).
```

A guard calling such a function on a bare variable then contributes the
declared type as guard-derived evidence, exactly as the prelude's
`integer/1` did before. This replaces the hard-coded list of four
prelude type predicates, and nothing in the type checker keys off a
function name any more. See the
[type system reference](docs/reference/type-system.md).

- The prelude's `integer/1`, `float/1`, `string/1` and `boolean/1` now
  carry the clause; `atom/1`, `var/1`, `nonvar/1` and `ground/1`
  deliberately do not.
- The refined type must be a base type or a type constructor applied to
  distinct type variables. Evidence pins only the outermost
  constructor, so `refining list(int)` could only mean `refining
  list(A)` and is rejected rather than silently widened.
- Two new error codes. `YCHR-16021` covers a clause on a declaration
  that cannot carry one (open function, class, untyped, wrong arity,
  argument not `any`, return not `bool`) and a refined type that is not
  a valid refinement. `YCHR-15020` rejects one on a
  `:- chr_constraint`.
- `library(lists)` exports `is_list/1`, refining `list(A)`, and
  `library(maybe)` exports `is_maybe/1`, refining `maybe(A)`. Both take
  `any`, so unlike `is_just/1` they answer over values of any type; an
  argument that is not (yet) one of theirs, an unbound variable
  included, is `false` rather than an error. A module that imports one
  of those libraries and declares a function of the same name now has
  an ambiguous name; rename one of the two.
- `refining` is now an operator word, `xfx` at priority 1140 — the same
  row as `requiring`, so the two cannot be combined on one signature.
  Bare `refining` atoms are unaffected, in patterns and in terms alike.
  The one source change this forces is a *typed* constraint
  declaration at arity 2 named `refining`: write it as the untyped
  `:- chr_constraint refining/2` instead.

New: opt-in search, `library(search)`. Explore alternative bindings and
undo the ones that do not work out. Nothing here affects a program that
does not import it, and there are no new VM instructions; the Haskell
runtime is the only backend that implements it. See the
[search specification](docs/reference/search.md).

- The primitive is `alt/1`, an ordinary CHR constraint with no rules.
  Telling it leaves it in the store; at quiescence the driver takes the
  oldest live one and tries its goals in list order, undoing the branch
  between attempts. An alternative is a *goal*, not a value, so a
  choice is between computations.
- The disjunction operator `;` is surface syntax for an `alt`, `xfy`
  at priority 1100, and is available in a rule body once the module
  imports `library(search)`. Each disjunct is lifted into its own
  constraint, the way a lambda is lifted. Choice is still made at
  quiescence, so in `p, (a ; b), q` the goal `q` is told before a
  branch is picked.
- `choose(X, Alts)` labels a variable and is one library rule over
  `alt/1` and `try_unify/2`, not a runtime primitive.
- `between(Low, High, X)` labels a variable over the closed integer
  interval `[Low, High]`, ascending, one value at a time: each step
  offers the current integer and the next one, so nothing proportional
  to the size of the interval is built and `find_n/3` over a huge
  interval returns promptly. `Low > High` is the empty interval, so the
  branch fails as `choose(X, [])` does; a bound `X` is a membership
  test. The declared `int` bounds reject a non-integer call site
  statically, and an unbound bound is a runtime error when the
  constraint is told, not a silent delay.
  See [`libraries/search.chr`](libraries/search.chr).
- Solutions are fetched with `solve/1` (first solution, bindings
  kept), `findall/2` (all of them, everything undone) or
  `fold_solutions/4`, a fold over the solution sequence with early
  exit. `forall/3` and `find_n/3` are derived over the fold; `find_n`
  terminates on an infinite space, where `findall` would not.
- The collector is spelled `findall/2`, not `find_all/2`, matching
  Prolog's `findall/3`; the `host:findall` call behind it is renamed
  with it. The rest of the module keeps its names.
- `fail/0` abandons a branch, and `try_unify/2` is Prolog's `=`:
  unify, or fail rather than raise.
- Three new error codes: `YCHR-20021` (`;` without importing
  `library(search)`), `YCHR-20022` (`;` outside a rule body — in a
  guard, an `is` right-hand side or a function body) and `YCHR-30006`
  (`;` at the top level of a query).
- A `quote/1` argument in a *tell* position may now introduce a fresh
  variable, as an `=` operand may. An unbound name in an `is`
  right-hand side or a call argument is still `YCHR-40002`.
- The type checker's resolution of overloaded class-function
  signatures now runs on this library — one `solve/1` per equation
  over a `;` chain of attempts — instead of one throwaway
  `run_chr_session/1` fork per candidate signature. Verdicts are
  unchanged. One difference in kind: a runtime error inside an
  attempt now aborts the check and surfaces as that error, rather
  than reading as one more signature that did not fit.

VM program header: a new optional `inert-types` entry lists the
constraint types whose activation runs no occurrence procedure
(no occurrences, or only passive ones). A runtime may skip registering
such a constraint as an observer of the variables in its arguments;
honoring the entry changes no result, only the reactivation traffic.
The Haskell runtime honors it, the Scheme backend ignores it. A
program serialized before the entry existed still reads, declaring no
inert type. See the [VM specification](docs/reference/vm.md).

- This, together with an enqueue-time liveness filter on observers
  and a per-branch cursor in the search driver, makes a search path
  linear in its depth where it was quadratic: a path of ten thousand
  choice points went from about 15 s to under 0.2 s.
- `run_chr_session/1` is now the same driver: `solve/1` made total.
  Same fork, same commit on the first solution, with a runtime error
  in the goal reported as `false` instead of propagating — its one
  distinct job, and the language's only error catcher. Two changes in
  behaviour: a `false` result is now fully rolled back, where the
  sub-session's bindings used to be left in place, and a choice point
  the goal tells is explored instead of sitting inert. A misspelled or
  unexported goal constraint is still a loud caller error, not a
  `false`.

Soundness fix: `GuardEqual` evidence (the fact a shared head variable
contributes) no longer treats value equality as full type equality. A
value determines its type's outermost constructor nominally but not
the constructor's parameters (`[]` inhabits `list(T)` for every `T`),
so at a rigid type variable the evidence now pins a base type or
nullary constructor application exactly, pins a parametric application
or function type only at *fresh rigid* parameters (the `GuardMatch`
discipline), and derives nothing at the parameter positions of a
shared constructor — no pins, no merges, and no
inaccessible-branch warning. Whole-type rigid-to-rigid merges (the
multi-head transitivity idiom) are unchanged. Found by the
type-soundness property test; see
`docs/reference/type-system.md` §Guard-Derived Type Evidence.

- Programs that exploited the hole now fail to check (typically
  `YCHR-60001`): a fully-typed program could previously bind a `bool`
  into an `int`-declared position through a constraint polymorphic in
  a type parameter.
- Some `YCHR-20104` warnings no longer fire, because the rules they
  marked dead can in fact fire: a parameter-only mismatch between two
  positions sharing a variable (`box(int)` vs `box(bool)` — live via
  `empty`), and the self-referential equality `T` \~ `list(T)`, which
  now pins `T := list(B)` (live via `[]`) instead of warning.

Breaking: a data-constructor name may no longer pun on a function
name. Previously the two were told apart by syntactic position —
pattern positions took the constructor, evaluating positions took the
function — so the same text meant different things in different parts
of one rule, silently.

- Declaring a constructor and a function with the same name in one
  module is now `YCHR-16020` (`ConstructorFunctionCollision`). Both
  spell as `mod:name`, so qualifying could not disambiguate.
- A *bare* reference to a name visible as a constructor from one
  module and as a function from another is now `YCHR-20020`
  (`ConstructorFunctionAmbiguity`). Qualified references
  (`node:leaf(grow:leaf(N))`) keep working and are the intended fix.
- Arity is not part of either comparison: `foo/0` the constructor
  collides with `foo/1` the function.
- `fun name/arity` references and `quote(...)` contents are
  unaffected — neither is a place where the two namespaces compete,
  and neither is a constraint name: a constraint may still share a
  name with a data constructor.

Every module imports the prelude in full, so a constructor may not be
referred to bare under a name the prelude declares as a function.
Accordingly, the STLC example's object-language variable node is now
`evar/1` rather than `var/1`.

Type-checker fixes aligning the implementation with the
[type-system specification](docs/reference/type-system.md):

- `any` never binds a type variable. A variable is typed `any` only
  when its declaration positions say so, judged over all sources at
  once — multi-source head typing no longer depends on head order,
  and `any` no longer leaks through shared variables.
- `R is e` types its RHS by evaluation (previously `is` was typed
  identically to `=`) and meets the result with the LHS through the
  ordinary meet table. It has no special power over `any`: an
  `any`-typed LHS is checked against and stays `any`, in rule bodies
  and function bodies alike.
- The operands of `=` are typed structurally, matching the runtime's
  structural unification: an evaluable-headed compound under `=` is
  a symbolic term typed `any`, not a function call. `Sum = 1 + 1` no
  longer types `Sum` as `int` (the runtime binds a symbolic
  compound); use `is` for the arithmetic — and the type.
- Equation bodies of untyped functions are now type-checked, exactly
  like their all-`any` spelled-out form. Programs with ill-typed
  bodies hiding behind untyped declarations may now be rejected
  (YCHR-60006) where they previously failed only at runtime.
- A polymorphic declaration's own type variables are now opaque inside
  its implementation — in a function's equations, and in a rule whose
  head mentions a polymorphic constraint (freshly per head occurrence,
  since the store may hold any mix of instances). Code that silently
  assumed one instantiation is now rejected: calling an overloaded
  operation at your own type variable needs a `requiring` clause, and
  two head occurrences of `leq(T, T)` no longer assume the same `T`
  unless a shared variable says so.
- Guard-derived type evidence: a guard whose success entails a typing
  fact — a type predicate (`integer(X)`), a constructor pattern, a
  repeated or literal head argument — contributes that fact to the
  positions that run after it. Evidence can only accept more programs;
  it enables operations at a type variable the guard has pinned, and
  is inert at `any` and at unconstrained variables.
- New warning **YCHR-20104** (inaccessible branch): a rule or equation
  whose guard contradicts a known type can never fire. Like the other
  `2x1xx` warnings it is promoted to an error by `--Werror`, and it is
  suppressed for a rule or equation that already reports an error.
- Overload resolution and `requiring` discharge are now residual: they
  stay pending and retry as inference adds information, instead of
  committing on first sight. A resolution still ambiguous when checking
  ends succeeds silently, as the specification requires. Each equation
  of a `:- class` is checked against every declared signature and needs
  to fit at least one.
- Declaration validation, with new codes: `YCHR-15018` (a type
  parameter that is not a type variable — previously dropped silently,
  changing the type's arity), `YCHR-15019` (a repeated type parameter),
  `YCHR-20016` (redeclaring a reserved type name such as `int`),
  `YCHR-20017` (a duplicate type declaration), `YCHR-20018` (a type
  declaration shadowing an imported one), and `YCHR-60013` (a
  constructor field applying a type constructor at the wrong arity).
- Arity-overloaded constraints and functions are keyed by name *and*
  arity throughout the checker; a `c/1` declaration no longer shadows
  `c/2`, which previously lost both `any` stamping and use-site
  checking for the shadowed arity.
- Lambda parameters shadow same-named enclosing variables, matching
  what the lambda lifter does at runtime.
- `Warning` (from `YCHR.Run`) gained a `TypeCheckWarnings` constructor.
  Code pattern-matching exhaustively on `Warning` needs a new case.

- A declared `any` nested inside a type now merges across a shared
  variable the way a top-level one does. With `p(list(any))` and
  `q(list(int))`, the rule `p(X), q(X) <=> ...` types `X` as
  `list(int)` — previously only `q(X), p(X)` did, and the other order
  silently kept `list(any)`, accepting whatever the body did with it.
  Programs relying on the accepting order may now report a type error.
  A position every declaration source leaves `any` still stays
  dynamic.
- A type that contains itself no longer hangs the compiler. Programs
  like `p(bx(W)) <=> W = bx(W)`, or the goal `p([X|X])`, made the
  checker bind a type variable to a type containing it; the resulting
  cyclic term wedged the next traversal. Such a fact now binds nothing
  and the program is accepted, as before.

Rule guards now tolerate under-instantiation. A guard that cannot be
decided — because an unbound logical variable reached a point that
demanded its value — evaluates to false instead of aborting the query:
the rule does not fire, and when the variable is bound later, ordinary
constraint reactivation retries the occurrence. This is on for every
rule guard, with no new surface syntax. See
[§Soft guard failure](docs/reference/language.md#soft-guard-failure).

- The catch is at the rule-guard boundary and nowhere else. An `is`
  right-hand side, a rule body and a top-level goal still fail hard,
  and an instantiation failure inside a function's equation guard
  propagates out of the function rather than falling through to the
  next equation.
- Runtime errors now carry a kind internally, which is what tells the
  two apart. Failures diagnosed as insufficient instantiation are
  worded "… is not sufficiently instantiated (unbound variable)".
  The strict host primitives — `+ - * / div mod rem`, `< > =< >=`,
  `int_to_float`, `float_to_int`, the `string_*` operations, `write`,
  `writeln`, `compound_to_list`, `list_to_compound` — report that
  wording where an unbound argument previously produced a type-shaped
  message. Primitives total on unbound values (`==`, `unifiable`, the
  type predicates, `term_variables`, `copy_term`) are unaffected, and
  no call that succeeded before fails now.
- A host function whose argument marshalling reports `UnboundValue` is
  classified the same way, so a guard calling one delays too. Decoding
  the argument as `Term` opts out.
- A guard whose value is an unbound variable delays (the guard position
  demands a boolean); one that evaluates to a *bound* non-boolean is
  still the hard error "guard did not evaluate to a boolean".
- The boundness-guard idiom (`integer(N), N > 0 | …`) documented under
  [§No mode checking](docs/reference/type-system.md) is now a matter of
  style rather than a requirement — the unguarded rule gets the same
  schedule.
- New VM boolean form `bsoft-guard`; backends must implement it. Both
  backends do, and agree on every golden case: the Scheme runtime tags
  its strict primitives' failures the same way, and lowers `bfrom-val`
  through a boolean check rather than letting Scheme truthiness decide
  (an unbound variable is a record, hence truthy, and would have read
  as *true*).

Two Scheme-backend conformance fixes found while classifying the above,
both cases where the backend accepted what the Haskell runtime rejects:

- `list_to_compound` now rejects an improper tail and a non-atom head,
  not just an empty list. `list_to_compound([f, x | T])` quietly
  returned `f(x)`, and `list_to_compound([1, 2])` built a term whose
  functor was a number — which then escaped as a raw wrong-type
  condition from the pretty-printer rather than as a CHR error.
- `write` and `writeln` now require a string, as their prelude
  signatures already declare and as the Haskell runtime already
  enforced. Previously any bound value was displayed.

Stdlib additions, both implemented on both backends:

- `library(meta)` gains `name_base/1`, the local part of a name atom
  (`mod:foo` → `foo`, an unqualified name unchanged). Two names have
  the same base exactly when their unqualified spellings agree, which
  is how a program can recognize a name without knowing which module
  declared it. A non-atom argument is a runtime error; an *unbound*
  one is an instantiation failure, so a rule guard calling it delays
  rather than aborting. See [`libraries/meta.chr`](libraries/meta.chr).
- The ordering operators `<`, `>`, `=<` and `>=` gain a
  `(string, string) -> bool` signature alongside their `int` and
  `float` ones, so strings compare with the ordinary operators rather
  than a separate function. The order is lexicographic by code point:
  case-sensitive, following no locale's collation rules. There is
  still no mixed-type comparison — `1 < "a"` matches no signature
  (`YCHR-60006`). Because `max/2` and `min/2` are declared
  `requiring '>='(T, T) -> bool` / `'=<'(T, T) -> bool`, they now work
  on strings too; the prelude reference's claim that they were
  limited to the two numeric types is corrected accordingly. See
  [`libraries/prelude.chr`](libraries/prelude.chr).
- `library(chr)` is a new bundled empty module: it declares and exports
  nothing, because in YCHR CHR is the language itself, so Prolog's
  `library(chr)` has no runtime to contribute. It exists so that a
  Prolog module carrying `:- use_module(library(chr)).` compiles
  unchanged, as long as the rest of the module is Prolog-compatible.
  See [`libraries/chr.chr`](libraries/chr.chr).
- `library(lists)` gains `range/2`: `R is range(From, To)` is the
  closed integer interval `[From, From + 1, ..., To]` — the one-element
  list `[From]` when the bounds are equal, and `[]` when `From > To`.
  See [`libraries/lists.chr`](libraries/lists.chr).

New: the REPL gains a `:time GOAL` meta-command. It runs `GOAL` like any
other one-shot query but prints `Time: <seconds>s` (CPU time, microsecond
resolution) before the bindings. The number covers query execution,
including the fresh session a one-shot query builds, and not the query's
parsing and type-checking, so a query rejected before execution prints no
timing line; a runtime error prints the timing line first. It is
available at the outer prompt only, not inside a live session. See the
[REPL reference](docs/reference/repl.md#time).

Library API:

- `YCHR.Run` gains `resolveQueryGoals` and the `ResolvedQuery` record
  it returns: everything `prepareQuery` does — parse, rename, resolve,
  desugar, lambda-lift — short of type-checking, plus the program the
  resulting goals are to be checked against. `prepareQuery` is now
  defined in terms of it. Use it when you want the goals themselves,
  or want to type-check them yourself, rather than take
  `prepareQuery`'s all-or-nothing `TypeErrors`. Like the rest of the
  staged query pipeline it is outside the version policy.

Runtime:

- Unification now transfers a bound variable's observers onto the
  variables that binding made reachable, so a constraint waiting on
  `X` still wakes when `X` is bound to a term and *that* term's
  variable is bound later. Affects the Haskell runtime; the Scheme
  runtime still registers observers at store time only.

- `is` now evaluates a term built from a `host:` call. A `host:` call
  in data position carries the vmName `host__F` as its functor, which
  the host-call registry (keyed by the bare name `F`) did not match, so
  `T = host:'+'(1, 1), R is T.` reported `is: functor is not evaluable:
  host__+/2` on both backends. Both deep evaluators now dispatch a
  compound's functor in the same three tiers — the evaluables table, the
  host-call registry under the raw functor, then under the bare name of a
  `host:` term — and diagnose a non-evaluable functor with its decoded
  name (`host:-/1`, `m:pair/2`, `pair/2`) rather than the encoded
  vmName. Because the decoded `host__F` shape is matched structurally,
  an unqualified atom that merely reads `host:F` is not promoted to a
  host call. `write/1` and `writeln/1` join the Scheme
  prelude host-call table and both now return the unit atom, so a bound
  `host:writeln("x")` prints once and yields `'()'` on either backend.
  The deep evaluator also stops dispatching a call's arguments before
  checking the call itself: the arguments of a declared call are
  evaluated, while a constructor argument stays data, so
  `T = member(1, [0, 1, 2]), R is T.` (with `library(lists)`) evaluates
  instead of failing on the list's cons cell.
  See [the `is` operator](docs/reference/language.md#the-is-operator).

- The Scheme backend's `write_term_to_string/1` (from `library(meta)`)
  is implemented, so `R is write_term_to_string(T)` now returns the
  surface rendering of `T` instead of raising `not implemented`. The
  new `%write-term-to-string` is the counterpart of the interpreter's
  `prettyValue` — it calls the shared `pretty-term` — so the two
  backends agree on atom quoting, `(…)` around negative numbers, list
  syntax (including the ` | ` before an improper tail) and
  `true`/`false`. Flonum rendering still follows each host's own float
  format, a pre-existing printer divergence recorded in
  [dev-docs/SCHEME_BACKEND_GAPS.md](dev-docs/SCHEME_BACKEND_GAPS.md).
  The declaration is
  `(any) -> string`, so nothing is classified: an unbound variable is a
  success that renders as `_`, and no session is threaded
  (`Scheme.sessionHostCalls` deliberately does not grow the name). The
  name also joins the Scheme prelude host-call table at arity 1, so a
  `host:write_term_to_string` *term* is deep-evaluable under `is` like
  `host:read_term_from_string`. The new
  `test/golden/write_term_test/` directory runs on both backends, and
  `scheme/test/test-runtime.scm` pins the primitive and its `deep-eval`
  route directly. See
  [the Scheme backend gaps](dev-docs/SCHEME_BACKEND_GAPS.md).

- The Scheme backend's `print/1` (from `library(meta)`) now renders its
  argument through the surface pretty-printer instead of raw `display`,
  one line per argument, and returns the unit atom, matching the
  interpreter's `print` host call; `print` also joins the Scheme
  prelude host-call table so a `host:print` term reaches it under `is`.
  The `meta` primitives that still have no Scheme implementation
  (`print_store`, `write_term_to_string`, `write_store_to_list`,
  `run_chr_session`) are now bound runtime stubs rather than bare
  identifiers, so a module importing `library(meta)` loads on a strict
  R6RS implementation such as Chez and the gap is reported only when the
  function is called. `library(search)` still needs the same treatment.
  See [the Scheme backend gaps](dev-docs/SCHEME_BACKEND_GAPS.md).

- The Scheme backend's pretty-printer now quotes atoms exactly as the
  interpreter's does, so bindings, `print/1` output, `%unify` failure
  messages and `write`/`writeln` results agree on both backends instead
  of dropping the surrounding quotes. `pretty-term` ports
  `needsQuoting`/`renderAtom`: a bare lowercase identifier of letters,
  digits and underscores stays bare unless it collides with a word
  operator or contains `__`, and anything else — an atom with a space or
  a non-ASCII character, an uppercase lead, a symbolic atom, the unit
  atom `()` — prints single-quoted with `''` for an embedded quote.
  The module and base halves of a qualified name are quoted
  independently (`mymodule:'£foo'`, never `'mymodule:£foo'`), and the
  predicate uses `char-general-category` so the `Nl`/`No` characters
  that Haskell's `isAlphaNum` accepts (`a²`, `aⅧ`) stay bare. Diagnostics
  that name a functor keep the unquoted decoded form (`host:-/1`).
  This closes the last quoting divergences in the Scheme golden
  harness: the three `unicode_atoms_strings` cases and
  `qualified_unicode_ctor/pound_foo` now run on both backends, and the
  new `test/golden/atom_quoting/` directory pins the edge cases.
  See [the Scheme backend gaps](dev-docs/SCHEME_BACKEND_GAPS.md).

- The Scheme backend's `read_term_from_string/1` (from
  `library(meta)`) is implemented, so the whole
  `test/golden/read_term_test/` directory runs on both backends. The new
  `(ychr read)` library ports the reference reader
  (`YCHR.Internal.PExpr`'s Pratt parser driven by `Parser.builtinOps`,
  converted the way `termToValue` does): a named variable is one fresh
  logical variable shared between its occurrences, `_` is fresh per
  occurrence, `true`/`false` (and the `prelude:` forms) are native
  booleans, a 0-arity name is an atom, and a `module:name` keeps the
  reference's colon spelling rather than the compiler's mangled form.
  Because reading allocates variables, the call now takes the session
  (`Scheme.sessionHostCalls` grew the name), and it is registered in the
  Scheme prelude host-call table at arity 1 so a
  `host:read_term_from_string` term is deep-evaluable too.
  `read_term_test` left `HASKELL_ONLY`. See
  [the Scheme backend gaps](dev-docs/SCHEME_BACKEND_GAPS.md).

Benchmarks:

The Scheme backend has a benchmark suite of its own. `make bench` now runs
the criterion interpreter benchmarks and then the Scheme suite;
`make bench-scheme-chez` runs the same suite under Chez Scheme, and
`make bench-scheme-all` runs both. The harness measures in process — each
timed iteration creates a fresh session and runs one workload (a goal, or
for the first case session creation alone), mirroring what
`runGoalConstraint` measures, and excluding compilation, process startup and
library loading — because wrapping an interpreter invocation would put 2 ms
(Chez) to 10 ms (Guile) of startup in front of cases as small as 10 µs. One
shared R6RS library (`bench/scheme/bench/harness.sls`) holds the programs, the
sampling policy and the reporting; `run-guile.scm` and `run-chez.scm` are the
only implementation-specific files, each supplying its own clock. Iteration
counts are adaptive (a wall-clock budget with minimum and maximum bounds)
because Chez is two to three orders of magnitude faster than Guile on these
workloads: `fib(20)` has a 1.98 ms median there against 729 ms under Guile,
and `leq_closure` 2.07 ms against 256 ms. Seven cases cover session creation,
guard evaluation, partner search, rule recursion, store growth with
propagation history and reactivation, list/`is` evaluation, and `'$call'`
dispatch. Four reuse golden programs, two are scaled benchmark-only programs,
and one (`session`) is a synthetic baseline; every case checks its result —
including the store size the transitive closure must leave behind — so a
benchmark cannot silently stop doing work. See
[dev-docs/BENCHMARKS.md](dev-docs/BENCHMARKS.md).

Build:

GHC 9.14.1 is supported. The `base` bound moves to `<4.23` and
`template-haskell` to `<2.25` — one major above the `base-4.22` and
`template-haskell-2.24` that 9.14.1 ships — and `tested-with` lists the
release. The CI build matrix gains 9.14.1 while the test job stays on
9.12.2. 9.14's `-Wall` enables `-Wincomplete-record-selectors`; the
parsed `Declaration` now has no partial fields (see above), so no
version-gated suppression is needed to keep the build warning-free.

CI also gains a MicroHs job, the second consumer of the modules
`make resources` generates. It runs `make mhs-install` — the new target
that installs a pinned MicroHs toolchain and package set, so a
developer's build and CI's use the same compiler and versions instead of
each using whatever its `~/.mcabal` happens to hold — and then
`make mhs-build`. The pins are the MicroHs revision and the two git
package commits in `tools/mhs-install.sh` and the Hackage versions in
`tools/mhs-packages.txt`. The job runs no tests, because the MicroHs
package set has no `tasty`/`hedgehog`; the gate is that the build
produces `dist-mcabal/bin/mhs/ychr`, and a dry build is not possible
(`mcabal`'s `-fno-code` handling silently produces no executable).

## 0.1.0.0 -- 2026-08-02

First release. See the
[README](https://github.com/lortabac/ychr#readme) for an overview and
[`docs/`](https://github.com/lortabac/ychr/tree/master/docs) for the
documentation.
