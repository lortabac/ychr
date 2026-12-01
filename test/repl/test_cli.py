"""Top-level CLI parsing tests.

The default mode (no subcommand) takes no flags, so a flag before a
subcommand is a usage error.
"""

import os
import subprocess

import pytest

NO_FLAGS_BEFORE_SUBCOMMAND = [
    ["--quiet", "repl"],
    ["--quiet", "check"],
    ["--Werror", "run", "-g", "x"],
    ["--dump-splices", "check"],
    ["--repl-backend=chez", "repl"],
]


@pytest.mark.parametrize("args", NO_FLAGS_BEFORE_SUBCOMMAND, ids=lambda a: " ".join(a))
def test_flag_before_subcommand_is_rejected(ychr_bin, args):
    result = subprocess.run(
        [ychr_bin, *args],
        input="",
        capture_output=True,
        text=True,
    )
    assert result.returncode != 0
    assert "Invalid option" in result.stderr
    assert "Uncaught exception" not in result.stderr


def test_flag_after_subcommand_still_works(ychr_bin):
    result = subprocess.run(
        [ychr_bin, "repl", "--quiet"],
        input=":quit\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"repl failed:\n{result.stdout}\n{result.stderr}"
    assert "ychr>" not in result.stdout, "--quiet should drop the prompt"


PROGRAM = (
    ":- module(default_mode).\n"
    ":- chr_constraint go/0.\n"
    "go <=> true.\n"
)


def test_default_mode_takes_a_bare_file(ychr_bin, tmp_path):
    program = tmp_path / "default_mode.chr"
    program.write_text(PROGRAM)
    result = subprocess.run(
        [ychr_bin, str(program)],
        input=":quit\n",
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, f"ychr failed:\n{result.stdout}\n{result.stderr}"
    assert "ychr> " in result.stdout, "default mode should show the prompt"


# A missing input file must be reported as YCHR-50005. One case per
# entry point that reads files from disk. `{}` stands for the missing
# file's path, filled in per case.
MISSING_FILE_COMMANDS = [
    ["check", "{}"],
    ["run", "-g", "go", "{}"],
    ["compile", "{}"],
    ["gen-driver", "-g", "go", "{}"],
    ["repl", "{}"],
    ["{}"],  # bare `ychr FILE`, default mode
]


@pytest.mark.parametrize(
    "args", MISSING_FILE_COMMANDS, ids=lambda a: " ".join(a) or "bare-file"
)
def test_missing_input_file_is_reported_not_thrown(ychr_bin, tmp_path, args):
    missing = tmp_path / "missing.chr"
    result = subprocess.run(
        [ychr_bin, *(a.format(missing) for a in args)],
        input="",
        capture_output=True,
        text=True,
    )
    assert result.returncode != 0
    assert "YCHR-50005" in result.stdout
    assert str(missing) in result.stdout
    assert "Uncaught exception" not in result.stderr
    assert "Uncaught exception" not in result.stdout


def test_unwritable_output_dir_is_reported_not_thrown(ychr_bin, tmp_path):
    # Point -d at a path nested under a regular file, so no directory of
    # that name could ever exist.
    program = tmp_path / "p.chr"
    program.write_text(PROGRAM)
    blocker = tmp_path / "blocker"
    blocker.write_text("")
    bad_output_dir = blocker / "subdir"
    result = subprocess.run(
        [ychr_bin, "compile", "-d", str(bad_output_dir), str(program)],
        input="",
        capture_output=True,
        text=True,
    )
    assert result.returncode != 0
    assert "Error: cannot write" in result.stderr
    assert str(bad_output_dir) in result.stderr
    assert "Uncaught exception" not in result.stderr


def test_utf8_source_compiles_under_c_locale(ychr_bin, tmp_path):
    """compileFiles decodes source files as UTF-8 explicitly, not
    through the process locale, so a valid UTF-8 source still compiles
    under `LC_ALL=C` instead of failing with a locale-decode error."""
    program = tmp_path / "utf8.chr"
    program.write_bytes(
        ("% a comment with caffè, naïve, 日本語\n" + PROGRAM).encode(
            "utf-8"
        )
    )
    result = subprocess.run(
        [ychr_bin, "check", str(program)],
        input="",
        capture_output=True,
        text=True,
        env={**os.environ, "LC_ALL": "C"},
    )
    assert result.returncode == 0, f"check failed:\n{result.stdout}\n{result.stderr}"


@pytest.mark.parametrize(
    "flags, expected",
    [
        (["--show-store"], "st:leq(A, B)\n"),
        (["--show-store", "--show-bindings"], "A = _\nB = _\nst:leq(A, B)\n"),
        ([], ""),
    ],
    ids=["store", "store+bindings", "none"],
)
def test_run_show_store(ychr_bin, tmp_path, flags, expected):
    program = tmp_path / "st.chr"
    program.write_text(
        ":- module(st, [leq/2]).\n"
        ":- chr_constraint leq/2.\n"
        "leq(X, X) <=> true.\n"
    )
    result = subprocess.run(
        [ychr_bin, "run", "-g", "leq(A, B)", *flags, str(program)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout == expected


# A propagation rule with no history entry to stop it: every fire tells a
# constraint that is not the one it matched, so it fires for ever.
GROW_PROGRAM = (
    ":- module(grow).\n"
    ":- chr_constraint grow/1.\n"
    "grow @ grow(X) ==> grow(f(X)).\n"
)


def test_run_max_fires_stops_a_loop(ychr_bin, tmp_path):
    """`ychr run --max-fires` reports the loop on stderr and exits 1,
    instead of hanging."""
    program = tmp_path / "grow.chr"
    program.write_text(GROW_PROGRAM)
    result = subprocess.run(
        [ychr_bin, "run", "--max-fires", "3", "-g", "grow(0)", str(program)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 1, result.stdout + result.stderr
    assert "YCHR-60001" in result.stderr, result.stderr
    assert "rule fire limit reached (--max-fires 3)" in result.stderr, result.stderr
    assert "fires by rule (most first):" in result.stderr, result.stderr
    assert "grow" in result.stderr, result.stderr


def test_run_max_fires_rejects_a_bad_value(ychr_bin, tmp_path):
    """The flag takes a non-negative number; anything else is a usage
    error, and no goal runs."""
    program = tmp_path / "grow.chr"
    program.write_text(GROW_PROGRAM)
    result = subprocess.run(
        [ychr_bin, "run", "--max-fires", "x", "-g", "grow(0)", str(program)],
        capture_output=True,
        text=True,
    )
    assert result.returncode != 0
    assert "expected a number >= 0" in result.stderr, result.stderr
    assert "YCHR-60001" not in result.stderr, result.stderr


def test_run_max_calls_stops_a_recursion(ychr_bin, tmp_path):
    """`--max-calls` on `ychr run` catches a function that recurses for
    ever, which makes no rule fires at all."""
    program = tmp_path / "spin.chr"
    program.write_text(
        ":- module(spin).\n"
        ":- chr_constraint go/0.\n"
        ":- function spin(int) -> int.\n"
        "spin(N) -> spin(N + 1) + 0.\n"
        "run @ go <=> _ is spin(0).\n"
    )
    result = subprocess.run(
        [ychr_bin, "run", "--max-calls", "4", "-g", "go", str(program)],
        capture_output=True,
        text=True,
    )
    assert result.returncode == 1, result.stdout + result.stderr
    assert "function call limit reached (--max-calls 4)" in result.stderr, result.stderr
