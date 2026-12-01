"""REPL integration tests.

Most tests pipe a query into ``ychr repl --quiet`` and check stdout; a
few drive other modes and check stderr. To add a new test, append a
(query, expected_output) tuple to REPL_TESTS.
"""

import os
import re
import select
import subprocess

import pytest


def runtime_error(message):
    """Expected stdout for a query that raises a runtime error.

    Query-side runtime errors render through the same coded-diagnostic
    envelope as errors raised from a rule body (YCHR-60001), rather than
    a bare one-line message.
    """
    return (
        "\x1b[95m=== runtime error ===\x1b[0m\n"
        f"\x1b[1m<generated>:1:1: YCHR-60001\n{message}\n\x1b[0m"
    )


REPL_TESTS = [
    ("R is 1 + 1.", "R = 2.\n"),
    ("R is '$call'(fun(X) -> X end, 1).", "R = 1.\n"),
    ("R is '$call'(fun(X) -> X + 1 end, 1).", "R = 2.\n"),
    ("R is '$call'(fun(X, _) -> X end, 1, _).", "R = 1.\n"),
    ("R is '$call'(fun(X, Y, Z) -> X + Y + Z end, 1, 2, 3).", "R = 6.\n"),
    ("R is call(fun(A, B, C, D) -> A + B + C + D end, 1, 2, 3, 4).", "R = 10.\n"),
    (
        "R is call(fun(A, B, C, D, E, F, G, H, I, J) -> A + B + C + D + E + F + G + H + I + J end, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10).",
        "R = 55.\n",
    ),
    ("R is var(_).", "R = true.\n"),
    ("R is var(1).", "R = false.\n"),
    ("R is integer(1).", "R = true.\n"),
    ('R is integer("hello").', "R = false.\n"),
    ('R is ground("hello").', "R = true.\n"),
    ("R is ground(foo(1, _)).", "R = false.\n"),
    (
        'T is read_term_from_string("foo(X, Y)"), [X, Y] is term_variables(T), X = 1, Y = 2.',
        "T = foo(1, 2),\nX = 1,\nY = 2.\n",
    ),
    # A string spelling `fun name/arity` reads as a first-class function
    # reference, so the prelude's `call/N` can apply it. The binding
    # printer renders the closure in its flat form, as it does for a
    # source `fun '+'/2`.
    (
        'F is read_term_from_string("fun \'+\'/2"), R is call(F, 1, 1).',
        "F = 'prelude:+' / 2,\nR = 2.\n",
    ),
    # Any `fun name/arity` term built at run time is callable too: the
    # `'$call'` dispatch site resolves the flat name, so the term keeps
    # its surface shape while `call/N` applies it.
    (
        "F is list_to_compound([quote('fun'), "
        "list_to_compound([quote('/'), quote('+'), 2])]), R is call(F, 1, 1).",
        "F = fun '+' / 2,\nR = 2.\n",
    ),
    ("R is member(1, []).", "R = false.\n"),
    ("R is member(1, [1]).", "R = true.\n"),
    ("R is member(1, [1, 2]).", "R = true.\n"),
    ("R is member(1, [0, 1, 2]).", "R = true.\n"),
    ("R is member(1, [0, 2]).", "R = false.\n"),
    ("R is compound_to_list(quote(1 + 1)).", "R = ['+', 1, 1].\n"),
    ("R is copy_term(quote(foo(X))), X = 1.", "R = foo(_),\nX = 1.\n"),
    # Synthetic qualified atoms (no real module `foo`) require the
    # `quote/1` opt-out: the renamer treats `quote(X)` as fully opaque
    # data, so no module-visibility check fires on the qualified
    # `:`-compound inside.
    ("host:print(quote(':'(foo, bar))).", "foo:bar\n"),
    ("host:print(1 + 1).", "2\n"),
    ("print(1 + 1).", "2\n"),
    ("'$call'(fun(X) -> host:print(X) end, 1 + 1).", "2\n"),
    ("host:print((foo, bar)).", "foo, bar\n"),
    ("host:print((foo; bar)).", "foo; bar\n"),
    ("host:print(','(foo, bar)).", "foo, bar\n"),
    ("host:print(';'(foo, bar)).", "foo; bar\n"),
    ("host:print((foo,(bar;baz))).", "foo, (bar; baz)\n"),
    ("host:print((foo,(bar,baz))).", "foo, bar, baz\n"),
    # Boolean output is bare `true`/`false` regardless of the path that
    # produced it: `is`-RHS literal (evalNestedExpr), `=` operand
    # (termToValue), comparison host call, and the explicit qualified
    # form `prelude:true()`. The cross-form case at the end confirms
    # that `=`-bound and comparison-produced booleans share a single
    # runtime representation (otherwise `==` would fail).
    ("B is true.", "B = true.\n"),
    ("B is false.", "B = false.\n"),
    ("X = true.", "X = true.\n"),
    ("X = false.", "X = false.\n"),
    ("R is 5 == 5.", "R = true.\n"),
    ("R is 5 == 6.", "R = false.\n"),
    ("B is prelude:true().", "B = true.\n"),
    ("B is prelude:false().", "B = false.\n"),
    ("X = true, X == (5 == 5).", "X = true.\n"),
    ("1 = 2.", runtime_error("unification failure: cannot unify 1 with 2")),
    (
        "[X, Y] = [1, 2, 3].",
        runtime_error("unification failure: cannot unify [1, 2] with [1, 2, 3]"),
    ),
    # :info / :i — inspect a single identifier. Examples cover the four
    # output categories: built-in type, function (with `requiring` or
    # `refining`), data constructor (rendered as the parent type's
    # declaration), the unknown-name fallback, and arity
    # disambiguation. The bare `call` case asserts that omitting the
    # arity emits both blocks blank-line separated.
    (":info int", "'$typechecker':int\nbuilt-in type\n"),
    (
        ":info max",
        "prelude:max\n"
        ":- function max(T, T) -> T requiring '>='(T, T) -> bool.\n",
    ),
    (
        ":info integer",
        "prelude:integer\n:- function integer(any) -> bool refining int.\n",
    ),
    (
        ":info true",
        "prelude:true\n:- chr_type bool ---> true ; false.\n",
    ),
    (":info foo", "unknown identifier: foo\n"),
    (
        ":info call/11",
        "prelude:call\n"
        ":- function call(fun(A, B, C, D, E, F, G, H, I, J) -> K end,"
        " A, B, C, D, E, F, G, H, I, J) -> K.\n",
    ),
    (
        ":info call",
        "prelude:call\n"
        ":- function call(fun(A) -> B end, A) -> B.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B) -> C end, A, B) -> C.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B, C) -> D end, A, B, C) -> D.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B, C, D) -> E end, A, B, C, D) -> E.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B, C, D, E) -> F end, A, B, C, D, E) -> F.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B, C, D, E, F) -> G end, A, B, C, D, E, F) -> G.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B, C, D, E, F, G) -> H end, A, B, C, D, E, F, G) -> H.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B, C, D, E, F, G, H) -> I end, A, B, C, D, E, F, G, H) -> I.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B, C, D, E, F, G, H, I) -> J end, A, B, C, D, E, F, G, H, I) -> J.\n"
        "\n"
        "prelude:call\n"
        ":- function call(fun(A, B, C, D, E, F, G, H, I, J) -> K end,"
        " A, B, C, D, E, F, G, H, I, J) -> K.\n",
    ),
    (
        ":i nl",
        "prelude:nl\n:- function nl() -> any.\n",
    ),
    (
        ":info '+'",
        "prelude:'+'\n"
        ":- class\n"
        "    ('+'(float, float) -> float),\n"
        "    ('+'(int, int) -> int).\n",
    ),
    (
        ":info prelude:max",
        "prelude:max\n"
        ":- function max(T, T) -> T requiring '>='(T, T) -> bool.\n",
    ),
    # :trace — refined-operational-semantics tracer. By default library
    # modules and host calls are hidden, so the arithmetic case shows
    # nothing but the bindings, which follow the trace. `--all` brings
    # back the user-function entry (`call prelude:+`), the host call and
    # the return.
    (":trace R is 1 + 2.", "R = 3.\n"),
    (
        ":trace --all R is 1 + 2.",
        "call prelude:+(1, 2)\n  host call +(1, 2) = 3\nreturn 3\nR = 3.\n",
    ),
    # Query-side `=` and host-call goals go through `Run.executeBodyGoal`,
    # which has its own trace instrumentation parallel to the
    # interpreter's `BUnify` / `invokeHostCall` paths. A `=` against a
    # ground RHS produces a single `unify` event with no reactivations
    # (no constraints are watching an unbound variable yet).
    (
        ":trace X = 1.",
        "unify _ = 1\nX = 1.\n",
    ),
    (":trace host:print(42).", "42\n"),
    (
        ":trace -e host host:print(42).",
        "42\nhost call print(42) = '()'\n",
    ),
    # `--depth 1` keeps only the top level: the call and its return.
    (":trace --all --depth 1 R is 1 + 2.", "call prelude:+(1, 2)\nreturn 3\nR = 3.\n"),
    # `--` ends the options.
    (":trace -e unify -- X = 1.", "unify _ = 1\nX = 1.\n"),
    # A `%` comment at the end of a line is stripped before the query is
    # parsed, matching the file grammar (docs/reference/language.md): the
    # period still terminates the goal, so the query runs.
    ("X = 1. % trailing comment", "X = 1.\n"),
    # A `%` inside a string literal is data, not a comment: only the text
    # after the closing quote is dropped.
    ('X = "% done". % trailing comment', 'X = "% done".\n'),
    # Likewise inside a quoted atom, including one with an escaped quote.
    ("X = '% done'. % trailing comment", "X = '% done'.\n"),
]


@pytest.mark.parametrize("query,expected", REPL_TESTS, ids=[t[0] for t in REPL_TESTS])
def test_repl(query, expected, ychr_bin):
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input=query + "\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == expected


def test_repl_query_warning_snippet(ychr_bin):
    """A query warning echoes the query's own source term, not `''`.

    Regression: the renamer anchored query terms at the `<generated>`
    dummy location with an empty `Atom ""` origin, so the diagnostic's
    source snippet rendered as the empty-quotes `''`. Query diagnostics
    now use `<query>` and reconstruct the term from itself.
    """
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input="B is atom(foo).\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert "YCHR-20101" in result.stderr, result.stderr
    assert "<query>:1:1" in result.stderr, result.stderr
    assert "B is atom(foo)" in result.stderr, result.stderr
    assert "''" not in result.stderr, result.stderr


def test_repl_unsupported_call_arity(ychr_bin):
    """A query whose `$call` applies the callee to a number of arguments
    outside the supported 1..10 range is rejected by the resolver
    (YCHR-16022) rather than becoming a data term. The range is the
    surface-language limit, aligned with the prelude's `call/N` family."""
    for query, given in [
        # One argument is the callee, so this applies it to nothing.
        ("R is '$call'(fun(A) -> A end).", 0),
        (
            "R is '$call'(fun(A, B, C, D, E, F, G, H, I, J, K) -> A end,"
            " 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11).",
            11,
        ),
    ]:
        result = subprocess.run(
            [ychr_bin, "repl", "--quiet"],
            input=query + "\n",
            capture_output=True,
            text=True,
        )
        assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
        assert "YCHR-16022" in result.stdout, result.stdout
        assert (
            f"'$call' takes between 1 and 10 applied arguments, but was given {given}"
            in result.stdout
        ), result.stdout


def test_info_hidden_constructors(ychr_bin, tmp_path):
    """A data constructor that is not exported by its parent type's
    module is invisible to `:info NAME` (returns "unknown identifier"),
    even when its parent type is itself exported. Three flavors are
    exercised: a fully-exported type (both ctors visible), a
    partially-exported type (`type(partial/0, [shown])` hides `hidden`),
    and a type left out of the export list entirely (both ctors hidden).
    The parent type's declaration body still lists every constructor —
    only direct lookup is filtered."""
    (tmp_path / "info_hidden.chr").write_text(
        ":- module(info_hidden, [\n"
        "    type(visible/0),\n"
        "    type(partial/0, [shown]),\n"
        "    use_visible/0\n"
        "]).\n"
        ":- chr_type visible ---> public ; alsopublic.\n"
        ":- chr_type partial ---> shown ; hidden.\n"
        ":- chr_type allhidden ---> totally ; secret.\n"
        ":- chr_constraint use_visible/0.\n"
        "use_visible <=> true.\n"
    )
    queries = [
        ":info public",  # exported via type(visible/0) → all cons visible
        ":info shown",  # exported via type(partial/0, [shown])
        ":info hidden",  # in partial but not in explicit list → hidden
        ":info totally",  # parent type not in exports at all → hidden
        ":info info_hidden:secret",  # qualified hidden ctor stays hidden
        ":info partial",  # type itself: body still lists both ctors
    ]
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "info_hidden.chr")],
        input="\n".join(queries) + "\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    expected = (
        "info_hidden:public\n"
        ":- chr_type visible ---> public ; alsopublic.\n"
        "info_hidden:shown\n"
        ":- chr_type partial ---> shown ; hidden.\n"
        "unknown identifier: hidden\n"
        "unknown identifier: totally\n"
        "unknown identifier: info_hidden:secret\n"
        "info_hidden:partial\n"
        ":- chr_type partial ---> shown ; hidden.\n"
    )
    assert result.stdout == expected


def test_trace_chr_program(ychr_bin, tmp_path):
    """`:trace` against a CHR program shows the ωr events for a single
    propagation rule fire: tell, activate, try-occurrence, partner
    pick, fire (with constraint ids), store, and recursive tell.
    Tests the core CHR scheduling events together (function/host-call
    events are tested by the inline arithmetic case). Store events
    appear where Late Storage actually stores: before the body of a
    fired rule that keeps the constraint, or at the end of an
    activation the constraint survived — never right after the tell."""
    (tmp_path / "prop.chr").write_text(
        ":- module(prop, [p/1, q/1]).\n"
        ":- chr_constraint p/1.\n"
        ":- chr_constraint q/1.\n"
        "make_q @ p(X) ==> q(X).\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "prop.chr")],
        input=":trace prop:p(1).\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    expected = (
        "tell prop:p(1)\n"
        "  activate c#0: prop:p(1)\n"
        "    try occurrence prop:p #1 (rule make_q)\n"
        "      fire make_q [c#0]\n"
        "      store c#0: prop:p(1)\n"
        "      tell prop:q(1)\n"
        "        activate c#1: prop:q(1)\n"
        "          store c#1: prop:q(1)\n"
    )
    assert result.stdout == expected


def test_trace_guard_events(ychr_bin, tmp_path):
    """A guard that rejects the match says so, and one that needs an
    unbound variable says it is waiting, instead of leaving the reader
    to guess why the rule did not fire."""
    (tmp_path / "guard.chr").write_text(
        ":- module(guard, [p/1, q/1]).\n"
        ":- chr_constraint p/1, q/1.\n"
        "pos @ p(X) ==> X > 0 | q(X).\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "guard.chr")],
        input=":trace guard:p(Y).\n:trace guard:p(-1).\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    expected = (
        "tell guard:p(_)\n"
        "  activate c#0: guard:p(_)\n"
        "    try occurrence guard:p #1 (rule pos)\n"
        "      guard delayed (unbound)\n"
        "    store c#0: guard:p(_)\n"
        "Y = _.\n"
        "tell guard:p((-1))\n"
        "  activate c#0: guard:p((-1))\n"
        "    try occurrence guard:p #1 (rule pos)\n"
        "      guard failed\n"
        "    store c#0: guard:p((-1))\n"
    )
    assert result.stdout == expected


def test_trace_guard_delay_is_not_carried(ychr_bin, tmp_path):
    """A delayed guard consumes its own flag: the next occurrence, whose
    guard fails plainly, does not inherit the delay."""
    (tmp_path / "flag.chr").write_text(
        ":- module(flag, [p/1, q/1]).\n"
        ":- chr_constraint p/1, q/1.\n"
        "delayed @ p(X) ==> X > 0 | q(X).\n"
        "plain   @ p(X) ==> X == 1 | q(X).\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "flag.chr")],
        input=":trace -e try,guard flag:p(Y).\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == (
        "try occurrence flag:p #1 (rule delayed)\n"
        "  guard delayed (unbound)\n"
        "try occurrence flag:p #2 (rule plain)\n"
        "  guard failed\n"
        "Y = _.\n"
    ), result.stdout


def test_trace_history_hit_reports_no_fire(ychr_bin, tmp_path):
    """A combination the propagation history rejects does not fire, so it
    must not print a `fire` of its own before the `history hit`."""
    (tmp_path / "hist.chr").write_text(
        ":- module(hist, [p/1, q/1]).\n"
        ":- chr_constraint p/1, q/1.\n"
        "r @ p(X), q(Y) ==> X = Y.\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "hist.chr")],
        input=":trace -e fire,history hist:p(A), hist:q(1).\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    # The one fire is the q activation's; the reactivated p is blocked by
    # the history and reports that instead.
    assert result.stdout == (
        "fire r [c#1, c#0]\nhistory hit r [c#1, c#0]\nA = 1.\n"
    ), result.stdout


def test_trace_guard_delay_is_not_carried_across_queries(ychr_bin, tmp_path):
    """An untraced queried guard can soft-fail without anything reading
    its flag; the next traced guard must not inherit the delay."""
    (tmp_path / "flag2.chr").write_text(
        ":- module(flag2, [p/1, q/1]).\n"
        ":- chr_constraint p/1, q/1.\n"
        "delayed @ p(X) ==> X > 0 | q(X).\n"
        "plain   @ p(X) ==> X == 1 | q(X).\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "flag2.chr")],
        input=":begin\nflag2:p(Y).\n:trace -e guard flag2:p(-1).\n:end\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == (
        "Y = _.\nguard failed\nguard failed\n"
    ), result.stdout


def test_trace_fire_and_kill_on_simpagation(ychr_bin, tmp_path):
    """A simpagation reports `fire` like a propagation rule does, and the
    `kill` that follows says which constraint it removed."""
    out = _run_leq(
        ychr_bin, tmp_path, ":trace -e fire,kill leq(1, 2), leq(1, 2).\n"
    ).stdout
    assert out == (
        "fire idempotence [c#1, c#0]\nkill c#1: order:leq(1, 2)\n"
    ), out


def test_trace_nested_foreach(ychr_bin, tmp_path):
    """`:trace` on a multi-head rule shows nested `Foreach` iterations
    indented: each inner partner sits one level deeper than the outer.
    A 3-head propagation rule compiles to two nested Foreaches (one
    per non-active partner); the last-told constraint activates against
    a fully-populated store and triggers the fire."""
    (tmp_path / "nest.chr").write_text(
        ":- module(nest, [a/1, b/1, c/1, ok/0]).\n"
        ":- chr_constraint a/1.\n"
        ":- chr_constraint b/1.\n"
        ":- chr_constraint c/1.\n"
        ":- chr_constraint ok/0.\n"
        "r @ a(X), b(X), c(X) ==> ok.\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "nest.chr")],
        input=":trace nest:a(1), nest:b(1), nest:c(1).\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    expected = (
        "tell nest:a(1)\n"
        "  activate c#0: nest:a(1)\n"
        "    try occurrence nest:a #1 (rule r)\n"
        "    store c#0: nest:a(1)\n"
        "tell nest:b(1)\n"
        "  activate c#1: nest:b(1)\n"
        "    try occurrence nest:b #1 (rule r)\n"
        "    store c#1: nest:b(1)\n"
        "tell nest:c(1)\n"
        "  activate c#2: nest:c(1)\n"
        "    try occurrence nest:c #1 (rule r)\n"
        "      partner c#1: nest:b(1)\n"
        "        partner c#0: nest:a(1)\n"
        "          fire r [c#2, c#1, c#0]\n"
        "          store c#2: nest:c(1)\n"
        "          tell nest:ok\n"
        "            activate c#3: nest:ok\n"
        "              store c#3: nest:ok\n"
    )
    assert result.stdout == expected


def test_trace_aggregate_goal_occurrence(ychr_bin, tmp_path):
    """`:trace` on a rule whose head carries an aggregate shows the goal
    occurrence path: the later-told constraint activates as a goal
    occurrence of the aggregate's goal constraint, the partner pick finds
    the rule's regular head, the active constraint is stored before the
    fold, the fold's own loop runs over its type, and the firing records
    only the regular head in the history."""
    (tmp_path / "aggt2.chr").write_text(
        ":- module(aggt2, [c/1, d/1, n/2]).\n"
        ":- use_module(library(aggregates)).\n"
        ":- chr_constraint c/1, d/1, n/2.\n"
        "step @ c(X), count(d(X), N) ==> N > 0 | n(X, N).\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "aggt2.chr")],
        input=":trace --all aggt2:c(1), aggt2:d(1).\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    expected = (
        "tell aggt2:c(1)\n"
        "  activate c#0: aggt2:c(1)\n"
        "    try occurrence aggt2:c #1 (rule step)\n"
        "      store c#0: aggt2:c(1)\n"
        "      call $aggregate:aggregate_RULE_0(_, 1)\n"
        "        call aggregates:count_spec\n"
        "        return aggregates:aggregator(0, 'aggregates:count_inc' / 2,"
        " 'aggregates:just_final' / 1)\n"
        "        call aggregates:just_final(0)\n"
        "        return maybe:just(0)\n"
        "        unify _ = 0\n"
        "      return true\n"
        "      host call >(0, 0) = false\n"
        "      guard failed\n"
        "tell aggt2:d(1)\n"
        "  activate c#1: aggt2:d(1)\n"
        "    try occurrence aggt2:d #1 (rule step)\n"
        "      partner c#0: aggt2:c(1)\n"
        "        store c#1: aggt2:d(1)\n"
        "        call $aggregate:aggregate_RULE_0(_, 1)\n"
        "          call aggregates:count_spec\n"
        "          return aggregates:aggregator(0, 'aggregates:count_inc' / 2,"
        " 'aggregates:just_final' / 1)\n"
        "          partner c#1: aggt2:d(1)\n"
        "            call aggregates:count_inc(0, 1)\n"
        "              host call +(0, 1) = 1\n"
        "            return 1\n"
        "          call aggregates:just_final(1)\n"
        "          return maybe:just(1)\n"
        "          unify _ = 1\n"
        "        return true\n"
        "        host call >(1, 0) = true\n"
        "        fire step [c#0]\n"
        "        tell aggt2:n(1, 1)\n"
        "          activate c#2: aggt2:n(1, 1)\n"
        "            store c#2: aggt2:n(1, 1)\n"
    )
    # The fold procedure's name embeds the rule's program-wide index, which
    # shifts with the stdlib's rule count; only the aggregate's own index
    # is meaningful here.
    normalized = re.sub(r"aggregate_\d+_", "aggregate_RULE_", result.stdout)
    assert normalized == expected


def test_repl_dynamic_tell(ychr_bin, tmp_path):
    """`tell/N` in a query: a literal goal, a goal held in a variable
    with appended arguments, and the query-side failures. A query sees
    what every module exports, so the unexported `hidden/1` is not
    reachable."""
    (tmp_path / "succ_m.chr").write_text(
        ":- module(succ_m, [succ/2]).\n"
        ":- chr_constraint succ/2, hidden/1.\n"
        "succ(X, R) <=> R is X + 1.\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "succ_m.chr")],
        input=(
            "tell(succ(1, R)).\n"
            "tell(quote(succ), 3, R).\n"
            "tell(quote(succ_m:succ(4)), R).\n"
            "tell(quote(hidden(1))).\n"
            "tell(G).\n"
        ),
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == (
        "R = 2.\n"
        "R = 4.\n"
        "R = 5.\n"
        + runtime_error("tell: Unknown constraint: hidden/1")
        + runtime_error(
            "CHR runtime error: tell: goal is not sufficiently instantiated"
            " (unbound variable)"
        )
    )


def test_info_qualified_bound(ychr_bin, tmp_path):
    """A `requiring` bound from another module prints qualified:
    `main:pick` bounds on `lib:gt`."""
    (tmp_path / "lib.chr").write_text(
        ":- module(lib, [fun gt/2]).\n\n"
        ":- function gt(int, int) -> bool.\n"
        "gt(X, Y) -> X > Y.\n"
    )
    (tmp_path / "main.chr").write_text(
        ":- module(main, [fun pick/2]).\n"
        ":- use_module(lib).\n\n"
        ":- function pick(T, T) -> T requiring gt(T, T) -> bool.\n"
        "pick(X, Y) when gt(X, Y) -> X.\n"
        "pick(X, Y) -> Y.\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "lib.chr"), str(tmp_path / "main.chr")],
        input=":info main:pick\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == (
        "main:pick\n"
        ":- function pick(T, T) -> T requiring lib:gt(T, T) -> bool.\n"
    )


def test_info_cross_module_ambiguity(ychr_bin, tmp_path):
    """Two modules exporting the same `(name, arity)` make `:info NAME`
    refuse to guess. The user's documented choice is to error and list
    the candidate modules; qualifying with `mod:name` then succeeds."""
    (tmp_path / "amb1.chr").write_text(
        ":- module(amb1, [twin/1]).\n:- chr_constraint twin/1.\n"
    )
    (tmp_path / "amb2.chr").write_text(
        ":- module(amb2, [twin/1]).\n:- chr_constraint twin/1.\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "amb1.chr"), str(tmp_path / "amb2.chr")],
        input=":info twin\n:info amb1:twin\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    # The order of the listed modules follows iteration order over
    # `exportMap`'s `AmbiguousExport`, which is the order the modules
    # were parsed in. The qualified lookup then succeeds on amb1.
    assert "ambiguous identifier: twin/1 is exported by" in result.stdout
    assert "amb1" in result.stdout and "amb2" in result.stdout
    assert "amb1:twin\n:- chr_constraint twin(any).\n" in result.stdout


def test_repl_history_unavailable_degrades(ychr_bin, tmp_path):
    """An unusable history location must not abort startup. The REPL runs
    with history disabled and reports it once on stderr; `--quiet` drops
    the report but still runs. Three unusable layouts are exercised: the
    data directory cannot be created, the history path is itself a
    directory, and the history file is read-only. The first two are
    root-proof, so only the read-only file case is skipped for root."""
    notice = "REPL history not available"

    def run(data_dir, *args):
        return subprocess.run(
            [ychr_bin, "repl", *args],
            input="R is 1 + 1.\n",
            capture_output=True,
            text=True,
            env={**os.environ, "XDG_DATA_HOME": str(data_dir)},
        )

    # The data directory cannot be created: XDG_DATA_HOME points below a
    # regular file, so createDirectoryIfMissing fails with ENOTDIR.
    blocker = tmp_path / "blocker"
    blocker.write_text("not a directory")
    loud = run(blocker / "sub")
    assert loud.returncode == 0, f"repl failed:\n{loud.stdout}\n{loud.stderr}"
    assert loud.stderr.count(notice) == 1, loud.stderr
    assert notice not in loud.stdout
    assert "R = 2." in loud.stdout

    quiet = run(blocker / "sub", "--quiet")
    assert quiet.returncode == 0, f"repl failed:\n{quiet.stdout}\n{quiet.stderr}"
    assert quiet.stderr == ""
    assert quiet.stdout == "R = 2.\n"

    # The history path is a directory: its parent is fine, but the probe
    # cannot open the path for writing.
    as_dir = tmp_path / "as_dir"
    (as_dir / "ychr" / "history").mkdir(parents=True)
    dir_loud = run(as_dir)
    assert dir_loud.returncode == 0, f"repl failed:\n{dir_loud.stdout}\n{dir_loud.stderr}"
    assert dir_loud.stderr.count(notice) == 1, dir_loud.stderr
    assert notice not in dir_loud.stdout
    assert "R = 2." in dir_loud.stdout

    # Permission-bit layouts. Root bypasses them, so these cases are
    # skipped when running as root. The read-only file fails the
    # AppendMode probe; the write-only file passes it and fails the
    # ReadMode probe, so both halves of `ensureUsable` are exercised.
    if hasattr(os, "geteuid") and os.geteuid() != 0:
        for label, mode in [("read_only", 0o444), ("write_only", 0o200)]:
            case = tmp_path / label
            (case / "ychr").mkdir(parents=True)
            history = case / "ychr" / "history"
            history.write_text("")
            os.chmod(history, mode)
            result = run(case)
            assert result.returncode == 0, (
                f"{label}: repl failed:\n{result.stdout}\n{result.stderr}"
            )
            assert result.stderr.count(notice) == 1, result.stderr
            assert notice not in result.stdout
            assert "R = 2." in result.stdout

    # A usable location reports nothing on stderr and creates the file.
    data = tmp_path / "data"
    writable = run(data)
    assert writable.returncode == 0, f"repl failed:\n{writable.stdout}\n{writable.stderr}"
    assert writable.stderr == ""
    assert "R = 2." in writable.stdout
    assert (data / "ychr" / "history").exists()


def test_repl_time(ychr_bin):
    """`:time` prints the query's execution time before the bindings.
    The value is nondeterministic, so only its shape is asserted: the
    literal label and unit, six decimals, microseconds resolution. The
    bare form prints a usage line, like `:trace`."""
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input=":time R is 1 + 2.\n:time\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert re.fullmatch(
        r"Time: \d+\.\d{6}s\n"
        r"R = 3\.\n"
        r":time GOAL  -- run GOAL and print its execution time in seconds\n",
        result.stdout,
    ), result.stdout


def test_repl_time_failure(ychr_bin):
    """The timing line's placement relative to failures. A runtime
    error follows the timing line, because execution started and was
    measured; a query rejected during preparation (here an unknown
    predicate, YCHR-30001) prints no timing line, because nothing was
    executed."""
    runtime = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input=":time 1 = 2.\n",
        capture_output=True,
        text=True,
    )
    assert runtime.returncode == 0, f"repl failed:\n{runtime.stdout}\n{runtime.stderr}"
    assert re.fullmatch(
        r"Time: \d+\.\d{6}s\n"
        + re.escape(runtime_error("unification failure: cannot unify 1 with 2")),
        runtime.stdout,
    ), runtime.stdout

    prep = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input=":time no_such_constraint.\n",
        capture_output=True,
        text=True,
    )
    assert prep.returncode == 0, f"repl failed:\n{prep.stdout}\n{prep.stderr}"
    assert "YCHR-30001" in prep.stdout, prep.stdout
    assert "Time:" not in prep.stdout, prep.stdout


def _read_until(proc, marker, timeout=60.0):
    """Read from `proc.stdout` until `marker` appears, or time out."""
    buf = ""
    while marker not in buf:
        ready, _, _ = select.select([proc.stdout], [], [], timeout)
        if not ready:
            raise TimeoutError(f"timed out waiting for {marker!r}; got so far: {buf!r}")
        chunk = os.read(proc.stdout.fileno(), 4096)
        if not chunk:
            raise TimeoutError(f"EOF waiting for {marker!r}; got so far: {buf!r}")
        buf += chunk.decode(errors="replace")
    return buf


def test_recompile_after_deleting_loaded_file_keeps_previous_program(ychr_bin, tmp_path):
    """`:recompile` on a file deleted since load must report YCHR-50005
    and keep the previous program running, not kill the session with an
    uncaught `IOException`.

    `--no-check` so startup doesn't also compile the type checker.
    Lowercase compare: MicroHs prints 'uncaught exception'."""
    program = tmp_path / "recompile_missing.chr"
    program.write_text(
        ":- module(recompile_missing).\n"
        ":- chr_constraint go/1.\n"
        "go(R) <=> R = ok.\n"
    )
    proc = subprocess.Popen(
        [ychr_bin, "repl", "--no-check", str(program)],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        bufsize=0,
    )
    try:
        buf = _read_until(proc, "ychr> ")

        program.unlink()
        proc.stdin.write(b":recompile\n")
        proc.stdin.flush()
        buf = _read_until(proc, "ychr> ")
        assert "YCHR-50005" in buf, buf
        assert str(program) in buf, buf
        assert "uncaught exception" not in buf.lower(), buf

        # The previous program is still loaded and still answers queries.
        proc.stdin.write(b"go(R).\n")
        proc.stdin.flush()
        buf = _read_until(proc, "ychr> ")
        assert "R = ok." in buf, buf
        assert "uncaught exception" not in buf.lower(), buf

        proc.stdin.write(b":quit\n")
        proc.stdin.flush()
        out, _ = proc.communicate(timeout=60)
        assert "uncaught exception" not in out.decode(errors="replace").lower()
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait(timeout=5)
    assert proc.returncode == 0


def test_compile_vm_creates_output_dirs(ychr_bin, tmp_path):
    """`compile -t vm` creates the output directory before writing,
    mirroring the Scheme target's `createDirectoryIfMissing`. Two
    layouts exercise the call: a missing `-d DIR` whose parents do not
    exist either, and a `-n` base name that itself contains a
    subdirectory. Without it, `writeFile` raises an uncaught
    `IOException` instead of compiling."""
    program = tmp_path / "w.chr"
    program.write_text(
        ":- module(w, [go/1]).\n"
        ":- chr_constraint go/1.\n"
        "go(X) <=> X = 1.\n"
    )

    # A missing -d directory, including its parents. The default base
    # name is `program`.
    out_dir = tmp_path / "nested" / "deeper"
    result = subprocess.run(
        [ychr_bin, "compile", "-t", "vm", "-d", str(out_dir), str(program)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"compile failed:\n{result.stdout}\n{result.stderr}"
    assert (out_dir / "program.vm").exists()

    # A -n base name carrying its own subdirectory, resolved under -d.
    named_dir = tmp_path / "named"
    result = subprocess.run(
        [ychr_bin, "compile", "-t", "vm", "-d", str(named_dir), "-n", "sub/w", str(program)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"compile failed:\n{result.stdout}\n{result.stderr}"
    assert (named_dir / "sub" / "w.vm").exists()


def test_repl_comment_only_line(ychr_bin):
    """A line holding only a `%` comment vanishes: it becomes an empty
    line, which the loop already skips, so the following goal runs. The
    `%` is otherwise a parse error, since the REPL only sees raw lines."""
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input="% only a comment\nX = 1.\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == "X = 1.\n"


def test_repl_crlf_input(ychr_bin):
    """CRLF line endings are tolerated: the trailing `\\r` is trimmed
    before the line is dispatched, so `:quit\\r` exits. Previously the
    `\\r` made the command fall through to the query parser, which
    failed on `:quit\\r` after the preceding goal had already run."""
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input="X = 1.\r\n:quit\r\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == "X = 1.\n"


def test_repl_live_session_comment_and_crlf(ychr_bin):
    """The live session normalizes its own input with the same helper:
    a trailing comment and a CRLF ending are stripped there too, and
    `:end\\r` ends the session cleanly instead of being parsed as a
    goal."""
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input=":begin\nX = 1. % trailing comment\r\n:end\r\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == "X = 1.\n"


SHOW_STORE_PROGRAM = (
    ":- module(st, [leq/2, egg/0, many/1, pair/2]).\n"
    ":- chr_type t ---> f(any, any).\n"
    ":- chr_constraint leq/2, egg/0, many/1, pair/2.\n"
    "leq(X, X) <=> true.\n"
    "leq(X, Y), leq(Y, X) <=> X = Y.\n"
    "leq(X, Y), leq(Y, Z) ==> leq(X, Z).\n"
    "many(0) <=> true.\n"
    "many(N) <=> N > 0 | egg, M is N - 1, many(M).\n"
)


def _run_show_store(ychr_bin, tmp_path, query, *flags):
    program = tmp_path / "st.chr"
    program.write_text(SHOW_STORE_PROGRAM)
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", *flags, str(program)],
        input=query,
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    return result.stdout


def test_show_store_one_shot(ychr_bin, tmp_path):
    """Query variables keep their names; other variables are _G1, _G2..."""
    out = _run_show_store(
        ychr_bin,
        tmp_path,
        "leq(A, B), leq(B, C).\npair(X, _), pair(_, f(Y, _)).\nleq(A, B), leq(B, A).\n",
        "--show-store",
    )
    assert out == (
        "A = _,\nB = _,\nC = _.\n"
        "st:leq(A, B)\nst:leq(B, C)\nst:leq(A, C)\n"
        "X = _,\nY = _.\n"
        "st:pair(X, _G1)\nst:pair(_G2, f(Y, _G3))\n"
        "A = B,\nB = A.\n"
    ), out


def test_show_store_off_by_default(ychr_bin, tmp_path):
    assert _run_show_store(ychr_bin, tmp_path, "egg.\n") == ""


def test_show_store_cap(ychr_bin, tmp_path):
    out = _run_show_store(ychr_bin, tmp_path, "many(53).\n", "--show-store")
    assert out == "st:egg\n" * 50 + "... and 3 more\n", out


def test_show_store_time(ychr_bin, tmp_path):
    out = _run_show_store(ychr_bin, tmp_path, ":time egg.\n", "--show-store")
    assert re.fullmatch(r"Time: \d+\.\d{6}s\nst:egg\n", out), out


def test_show_store_live_session(ychr_bin, tmp_path):
    """In a live session the store holds every earlier query's
    constraints; only this query's variables have names. `:trace`
    prints the store after its trace."""
    out = _run_show_store(
        ychr_bin,
        tmp_path,
        ":begin\nleq(A, B).\nleq(B, C).\n:trace egg.\n:end\n",
        "--show-store",
    )
    assert out.startswith(
        "A = _,\nB = _.\nst:leq(A, B)\n"
        "B = _,\nC = _.\nst:leq(_G1, _G2)\nst:leq(B, C)\n"
        "tell st:egg\n"
    ), out
    assert out.endswith("    store c#2: st:egg\nst:egg\nst:leq(_G1, _G2)\nst:leq(_G3, _G4)\n"), out


LEQ_PROGRAM = (
    ":- module(order, [leq/2]).\n"
    ":- chr_constraint leq/2.\n"
    "reflexivity  @ leq(X, X) <=> true.\n"
    "antisymmetry @ leq(X, Y), leq(Y, X) <=> X = Y.\n"
    "idempotence  @ leq(X, Y) \\ leq(X, Y) <=> true.\n"
    "transitivity @ leq(X, Y), leq(Y, Z) ==> leq(X, Z).\n"
)


def _run_leq(ychr_bin, tmp_path, query):
    program = tmp_path / "leq.chr"
    program.write_text(LEQ_PROGRAM)
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(program)],
        input=query,
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    return result


def test_trace_filter_event_kind(ychr_bin, tmp_path):
    """`-e` keeps only the named kinds, printed at the number of shown
    events above them: here a flat list, then the bindings."""
    out = _run_leq(
        ychr_bin, tmp_path, ":trace -e fire,store leq(1, 2), leq(2, 3).\n"
    ).stdout
    assert out == (
        "store c#0: order:leq(1, 2)\n"
        "fire transitivity [c#1, c#0]\n"
        "store c#1: order:leq(2, 3)\n"
        "store c#2: order:leq(1, 3)\n"
    ), out


def test_trace_filter_constraint_kill(ychr_bin, tmp_path):
    """A `kill` names the constraint it removed, so `-c` matches it."""
    out = _run_leq(
        ychr_bin, tmp_path, ":trace -c leq/2 -e kill leq(A, B), leq(B, A).\n"
    ).stdout
    assert out == (
        "kill c#0: order:leq(_, _)\nkill c#1: order:leq(_, _)\nA = B,\nB = A.\n"
    ), out


def test_trace_filter_constraint_guard(ychr_bin, tmp_path):
    """A guard decision belongs to the occurrence's constraint, so `-c`
    matches it even though the event names no constraint of its own — and
    it keeps the arity, so a `-c` that states the wrong one matches
    nothing."""
    (tmp_path / "ga.chr").write_text(
        ":- module(ga, [p/1, q/1]).\n"
        ":- chr_constraint p/1, q/1.\n"
        "big @ p(X) <=> X > 5 | true.\n"
        "pq @ p(X), q(Y) ==> X < Y | true.\n"
    )

    def run(query):
        result = subprocess.run(
            [ychr_bin, "repl", "--quiet", str(tmp_path / "ga.chr")],
            input=query,
            capture_output=True,
            text=True,
        )
        assert result.returncode == 0, result.stderr
        return result.stdout

    assert run(":trace -c ga:p/1 -e guard p(3).\n") == "guard failed\n"
    assert run(":trace -c ga:p/2 -e guard p(3).\n") == ""
    # Inside a partner loop too, where the enclosing frame is the partner.
    assert run(":trace -c q/1 -e guard p(3), q(1).\n") == "guard failed\n"
    assert run(":trace -c q/2 -e guard p(3), q(1).\n") == ""


def test_trace_head_mismatch_is_no_guard_failure(ychr_bin, tmp_path):
    """A head that does not match (a constant, a repeated variable) is
    not a guard failure; only the guard the user wrote reports one."""
    (tmp_path / "hm.chr").write_text(
        ":- module(hm, [f/2, e/2]).\n"
        ":- chr_constraint f/2, e/2.\n"
        "zero @ f(0, M) <=> M = 1.\n"
        "two @ f(2, M) <=> M > 3 | true.\n"
        "same @ e(X, X) <=> true.\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "hm.chr")],
        input=(
            ":trace -e try,guard f(5, 1).\n"
            ":trace -e try,guard f(2, 1).\n"
            ":trace -e try,guard e(1, 2).\n"
        ),
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stderr
    assert result.stdout == (
        "try occurrence hm:f #1 (rule zero)\n"
        "try occurrence hm:f #2 (rule two)\n"
        "try occurrence hm:f #1 (rule zero)\n"
        "try occurrence hm:f #2 (rule two)\n"
        "  guard failed\n"
        "try occurrence hm:e #1 (rule same)\n"
    ), result.stdout


def test_trace_filter_rule(ychr_bin, tmp_path):
    """`-r` keeps the rule's occurrences and what happens inside them,
    including the body's tell, but not the occurrences of other rules
    in the nested activation."""
    out = _run_leq(
        ychr_bin, tmp_path, ":trace -r transitivity -e try,partner,fire,tell leq(1, 2), leq(2, 3).\n"
    ).stdout
    assert out == (
        "try occurrence order:leq #6 (rule transitivity)\n"
        "try occurrence order:leq #7 (rule transitivity)\n"
        "try occurrence order:leq #6 (rule transitivity)\n"
        "  partner c#0: order:leq(1, 2)\n"
        "    fire transitivity [c#1, c#0]\n"
        "    tell order:leq(1, 3)\n"
        "      try occurrence order:leq #6 (rule transitivity)\n"
        "      try occurrence order:leq #7 (rule transitivity)\n"
        "try occurrence order:leq #7 (rule transitivity)\n"
    ), out


def test_trace_filter_depth(ychr_bin, tmp_path):
    out = _run_leq(ychr_bin, tmp_path, ":trace --depth 2 leq(1, 2), leq(2, 3).\n").stdout
    assert out == (
        "tell order:leq(1, 2)\n"
        "  activate c#0: order:leq(1, 2)\n"
        "tell order:leq(2, 3)\n"
        "  activate c#1: order:leq(2, 3)\n"
    ), out


def test_trace_filter_hides_library(ychr_bin, tmp_path):
    """Library calls are hidden by default; a user function called from
    one shows directly under its caller."""
    (tmp_path / "ml.chr").write_text(
        ":- module(ml, [twice/1]).\n"
        ":- use_module(library(lists)).\n"
        ":- function double/1.\n"
        "double(X) -> X * 2.\n"
        ":- function twice/1.\n"
        "twice(L) -> maplist(fun double/1, L).\n"
    )
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet", str(tmp_path / "ml.chr")],
        input=":trace R is ml:twice([1, 2]).\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert result.stdout == (
        "call ml:twice([1, 2])\n"
        "  call ml:double(1)\n"
        "  return 2\n"
        "  call ml:double(2)\n"
        "  return 4\n"
        "return [2, 4]\n"
        "R = [2, 4].\n"
    ), result.stdout


def test_trace_filter_errors(ychr_bin, tmp_path):
    """A bad option runs nothing; an unknown name is a warning."""
    result = _run_leq(
        ychr_bin,
        tmp_path,
        ":trace -e bogus leq(1, 2).\n"
        ":trace --depth x leq(1, 2).\n"
        ":trace -q leq(1, 2).\n"
        ":trace --al leq(1, 2).\n"
        ":trace -c lea/2 -r trans X = 1.\n",
    )
    assert result.stdout == "X = 1.\n", result.stdout
    assert "Error: unknown event kind bogus" in result.stderr
    assert "Error: --depth needs a number, got x" in result.stderr
    assert "Error: unknown option -q" in result.stderr
    assert "Error: unknown option --al" in result.stderr
    assert "Warning: no constraint lea/2\nWarning: no rule trans\n" in result.stderr


def test_trace_usage(ychr_bin, tmp_path):
    result = _run_leq(ychr_bin, tmp_path, ":trace\n:trace -e fire\n")
    assert result.stdout.count(":trace [OPTION...] GOAL") == 1, result.stdout
    assert "--depth N" in result.stdout, result.stdout
    assert "Error: missing goal" in result.stderr, result.stderr


def test_trace_live_session(ychr_bin, tmp_path):
    """Live `:trace` takes the same options and prints the bindings."""
    out = _run_leq(
        ychr_bin,
        tmp_path,
        ":begin\n:trace -e kill leq(A, B), leq(B, A).\n:end\n",
    ).stdout
    assert out == (
        "kill c#0: order:leq(_, _)\nkill c#1: order:leq(_, _)\nA = B,\nB = A.\n"
    ), out


# ---------------------------------------------------------------------------
# Step limits
# ---------------------------------------------------------------------------

# A propagation rule with no history entry to stop it: every fire tells a
# constraint that is not the one it matched, so it fires for ever.
GROW_PROGRAM = (
    ":- module(grow).\n"
    ":- chr_constraint grow/1.\n"
    "grow @ grow(X) ==> grow(f(X)).\n"
)

# A recursive function that never bottoms out.
SPIN_PROGRAM = (
    ":- module(spin).\n"
    ":- chr_constraint go/0.\n"
    ":- function spin(int) -> int.\n"
    "spin(N) -> spin(N + 1) + 0.\n"
    "run @ go <=> _ is spin(0).\n"
)


def _run_with_limits(ychr_bin, tmp_path, program_text, query, *flags):
    program = tmp_path / "limits.chr"
    program.write_text(program_text)
    return subprocess.run(
        [ychr_bin, "repl", "--quiet", *flags, str(program)],
        input=query,
        capture_output=True,
        text=True,
    )


def test_max_fires_stops_a_loop(ychr_bin, tmp_path):
    """`--max-fires N` turns a looping propagation rule into one error:
    the limit, the last events, and the rule that keeps firing."""
    result = _run_with_limits(
        ychr_bin, tmp_path, GROW_PROGRAM, "grow(0).\n", "--max-fires", "3"
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert "YCHR-60001" in result.stdout, result.stdout
    assert "rule fire limit reached (--max-fires 3)" in result.stdout, result.stdout
    # The event that repeats, then the rule that produced it.
    assert re.search(r"^last \d+ events:$", result.stdout, re.MULTILINE), result.stdout
    assert re.search(r"^ +fire grow \[c#\d+\]$", result.stdout, re.MULTILINE), result.stdout
    assert re.search(r"^ +4 +grow$", result.stdout, re.MULTILINE), result.stdout


def test_max_calls_stops_a_recursion(ychr_bin, tmp_path):
    """`--max-calls N` catches a loop that only recurses through a
    function, which no rule fire would show."""
    result = _run_with_limits(
        ychr_bin, tmp_path, SPIN_PROGRAM, "go.\n", "--max-calls", "2"
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert "function call limit reached (--max-calls 2)" in result.stdout, result.stdout
    assert re.search(r"^ +1 +run$", result.stdout, re.MULTILINE), result.stdout


def test_trace_max_fires_option(ychr_bin, tmp_path):
    """`:trace --max-fires` counts and reports without the flag: the
    trace comes first, then the error with its report."""
    result = _run_with_limits(
        ychr_bin, tmp_path, GROW_PROGRAM, ":trace --max-fires 2 grow(0).\n"
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    trace_part, _, error_part = result.stdout.partition("=== runtime error ===")
    assert "fire grow [c#0]" in trace_part, trace_part
    assert "rule fire limit reached (--max-fires 2)" in error_part, error_part


def test_max_fires_live_session_aborts(ychr_bin, tmp_path):
    """A limit reached inside a live session aborts it, like any other
    runtime error: the store may be inconsistent."""
    result = _run_with_limits(
        ychr_bin, tmp_path, GROW_PROGRAM, ":begin\ngrow(0).\n", "--max-fires", "2"
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert "rule fire limit reached (--max-fires 2)" in result.stderr, result.stderr
    assert "live session aborted due to runtime error." in result.stderr, result.stderr


def test_trace_max_fires_overrides_the_flag_in_a_live_session(ychr_bin, tmp_path):
    """`:trace --max-fires` wins over the session's own limit, in a live
    session too: the override is what a stuck query needs there."""
    result = _run_with_limits(
        ychr_bin,
        tmp_path,
        GROW_PROGRAM,
        ":begin\n:trace --max-fires 2 grow(0).\n",
        "--max-fires",
        "10",
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert "rule fire limit reached (--max-fires 2)" in result.stderr, result.stderr
    assert "--max-fires 10" not in result.stderr, result.stderr


def test_time_runs_under_a_limit(ychr_bin, tmp_path):
    """`:time` measures the query and then reports the limit, like any
    other runtime failure."""
    result = _run_with_limits(
        ychr_bin, tmp_path, GROW_PROGRAM, ":time grow(0).\n", "--max-fires", "1"
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert re.match(r"Time: \d+\.\d{6}s\n", result.stdout), result.stdout
    assert "rule fire limit reached (--max-fires 1)" in result.stdout, result.stdout


def test_max_fires_needs_a_number(ychr_bin, tmp_path):
    """A limit option with a bad value runs nothing."""
    result = _run_with_limits(
        ychr_bin, tmp_path, GROW_PROGRAM, ":trace --max-fires x grow(0).\n"
    )
    assert "Error: --max-fires needs a number, got x" in result.stderr, result.stderr
    assert "grow:grow" not in result.stdout, result.stdout
