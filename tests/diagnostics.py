#!/usr/bin/env python3
"""Validate compiler JSON diagnostics with an independent JSON parser."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


KINDS = {"source", "usage", "io", "backend", "format"}


def run(compiler, *args, env=None, timeout=90):
    return subprocess.run(
        [str(compiler), *map(str, args)], cwd=ROOT, capture_output=True,
        env=env, timeout=timeout,
    )


def document(data):
    # A single complete JSON document, not a mix of JSON and text messages.
    value = json.loads(data)
    assert value["version"] == 1, value
    diagnostics = value["diagnostics"]
    assert len(diagnostics) == min(value["error_count"], 20), value
    assert value["truncated"] == (value["error_count"] > 20), value
    for diagnostic in diagnostics:
        assert diagnostic["severity"] == "error", diagnostic
        assert diagnostic["kind"] in KINDS, diagnostic
        assert isinstance(diagnostic["message"], str), diagnostic
        for note in diagnostic["notes"]:
            assert isinstance(note["message"], str), note
    return value


def position(source, offset):
    return {
        "byte": offset,
        "line": source[:offset].count(b"\n") + 1,
        "column": offset - source[:offset].rfind(b"\n"),
    }


def validate_span(span):
    if span is None:
        return
    source = (ROOT / span["file"]).read_bytes()
    start, end = span["start"]["byte"], span["end"]["byte"]
    assert 0 <= start <= end <= len(source), span
    assert span["start"] == position(source, start), span
    assert span["end"] == position(source, end), span


def cubical_diagnostics(compiler, path):
    # Only a fully checked input may produce evaluation output.
    for before, token, after, message in [
        (b"eval true;\ncheck ", b"path", b"(i, true) : Path(Bool, true, false);\n", "endpoint at 1"),
        (b"def Ty : U = Bool; type Ty; def ", b"Ty", b" : U = Nat;", "duplicate definition"),
        (b"type true; def ", b"false", b" : U = Nat;", "reserved"),
        (b"type true; type ", b"unknown", b";", "unknown name"),
        (b"eval ", "가".encode(), b";", "expected a name"),
        (b"eval true", b"", b"", "expected `;`"),
    ]:
        source = before + token + after
        path.write_bytes(source)
        result = run(compiler, "prove", path, "--error-format=json")
        assert result.returncode == 1 and not result.stdout, result
        diagnostic, = document(result.stderr)["diagnostics"]
        assert message in diagnostic["message"], diagnostic
        assert diagnostic["span"] == {
            "file": str(path), "start": position(source, len(before)),
            "end": position(source, len(before) + len(token)),
        }, diagnostic
    path.write_bytes(b"type true; eval true;\n")
    ok = run(compiler, "prove", "--error-format=json", path)
    assert ok.returncode == 0 and ok.stdout == b"Bool\ntrue\n" and not ok.stderr, ok

    # Each line takes 64 bytes including its newline. Change only the last
    # true to false to cross the aggregate limit by one byte.
    line = b"lam(" + b"x" * 46 + b", Bool, true)"
    count = (1 << 20) // (len(line) + 1)
    prefix = b"def f : Bool -> Bool = " + line + b";\n" + b"eval f;\n" * (count - 1) + b"eval "
    path.write_bytes(prefix + line + b";")
    exact = run(compiler, "prove", path)
    assert exact.returncode == 0 and not exact.stderr, exact.stderr
    assert len(exact.stdout) == 1 << 20 and exact.stdout == (line + b"\n") * count
    source = prefix + line.replace(b"true", b"false") + b";"
    path.write_bytes(source)
    over = run(compiler, "prove", path, "--error-format=json")
    assert over.returncode == 1 and not over.stdout, over.stderr
    error, = document(over.stderr)["diagnostics"]
    assert "combined query output" in error["message"], error
    assert error["span"]["start"] == position(source, len(prefix)), error


def cubical_literal_spans(compiler, path):
    # Select the original spelling of the token, including whole escapes.
    # Several functions exercise the primary diagnostic and all further ones.
    cases = [
        (rb'cubical_check("def A : U = Bool;", (/* " */ "// \u{ac00}\ncheck ',
         rb'\x70ath', b'(i, true) : Path(A, true, false);"))', "endpoint at 1"),
        (b'cubical_eval("def a : Bool = ', b'missing_2', b';")', "unknown name"),
        (b'cubical_eval("eval true;", "eval ', rb'f\u{61}lse', b';")', "exactly one eval"),
        (b'fin_at([10, 20], "eval ', b'fzero', b'(zero);", "check true : Bool;")', "expected Fin(2)"),
        (b'fin_at([10], "eval ', b'zero', b';")', "requires a Fin result"),
        (b'cubical_eval("eval ', b'fsucc', b'(fzero(zero));")', "for a Fin result"),
        (b'cubical_check("eval ', rb'\u{1f642}', b';")', "expected a name"),
        (b'cubical_check("eval ', rb'\xe2\x82\xac', b';")', "expected a name"),
        (b'cubical_check("check true : Bool', b'', b'")', "expected `;`"),
        (b'cubical_eval("', b'', b'")', "exactly one eval"),
    ]
    source = b"fn main() {}\n"
    expected = []
    for i, (before, token, after, message) in enumerate(cases):
        source += f"fn proof{i}() {{ ".encode() + before
        expected.append((len(source), len(source) + len(token), message))
        source += token + after + b"; }\n"
    path.write_bytes(source)
    text = run(compiler, "check", path)
    result = run(compiler, "check", path, "--error-format=json")
    assert result.returncode == text.returncode == 1 and not result.stdout and not text.stdout
    value = document(result.stderr)
    compare(text.stderr.decode("utf-8"), value)
    assert value["error_count"] == len(cases), value
    for diagnostic, (start, end, message) in zip(value["diagnostics"], expected):
        assert message in diagnostic["message"], diagnostic
        assert diagnostic["span"] == {
            "file": str(path), "start": position(source, start), "end": position(source, end),
        }, diagnostic


def tabbed_diagnostic_snippets(compiler, path):
    source = (
        'fn main() {\n'
        '\tvar value = String.from("word")\n'
        '\t  let view =\t value.as_str()\n'
        '\t \tlet _ = 1; \tvalue.clear()\n'
        '    println(view)\n'
        '}\n'
    ).encode("utf-8")
    path.write_bytes(source)
    result = run(compiler, "check", path)
    structured = run(compiler, "check", path, "--error-format=json")
    assert result.returncode == structured.returncode == 1, (result, structured)
    assert not result.stdout and not structured.stdout, (result, structured)
    text = result.stderr.decode("utf-8")
    value = document(structured.stderr)
    compare(text, value)
    diagnostic, = value["diagnostics"]
    note, = diagnostic["notes"]
    lines = text.splitlines()
    for item, token in [(diagnostic, "value.clear()"), (note, "value.as_str()")]:
        start = position(source, source.index(token.encode("utf-8")))
        assert item["span"]["start"] == start, item
        snippet = "    " + source.splitlines()[start["line"] - 1].decode("utf-8")
        underline = lines[lines.index(snippet) + 1]
        assert set(underline[:underline.index("^")]) <= {" ", "\t"}, underline
        for tab_width in (4, 8):
            token_column = snippet.expandtabs(tab_width).index(token)
            caret_column = underline.expandtabs(tab_width).index("^")
            assert token_column == caret_column, (tab_width, snippet, underline)


def compare(text, structured):
    cursor = 0
    for diagnostic in structured["diagnostics"]:
        validate_span(diagnostic["span"])
        items = [("error", diagnostic)]
        items += [("note", note) for note in diagnostic["notes"]]
        for severity, item in items:
            span = item["span"]
            validate_span(span)
            location = ""
            if span is not None:
                start = span["start"]
                location = f'{span["file"]}:{start["line"]}:{start["column"]}: '
            expected = f'{severity}: {location}{item["message"]}'
            found = text.find(expected, cursor)
            assert found >= 0, item
            cursor = found + len(expected)
    assert sum(len(d["notes"]) for d in structured["diagnostics"]) == len(
        re.findall(r"^note: ", text, re.MULTILINE))
    summary = re.search(r"\n\n(\d+) errors(?: \(the first \d+ shown\))?$", text)
    assert structured["error_count"] == (int(summary[1]) if summary else 1)


def malformed_number_spans(compiler, path):
    cases = [
        ("", "1e+", "", "malformed number"),
        ('\n"가", ', "2.5E-", "; 7", "malformed number"),
        ("", "123abc_45", "+6", "malformed number"),
        ("", "1e9suffix", ", 7", "malformed number"),
        ("-", "1e-", "-2", "malformed number"),
        ("", "1e", " + 2", "malformed number"),
        ("", "1e+bad", " + 2", "malformed number"),
        ("t.", "0e", "+1", "malformed number"),
        ("", "0b102", "+1", "malformed or too large integer literal"),
    ]
    for before, literal, after, message in cases:
        source = (before + literal + after).encode("utf-8")
        path.write_bytes(source)
        result = run(compiler, "emit-tokens", path, "--error-format=json")
        assert result.returncode == 1 and not result.stdout, (source, result)
        value = document(result.stderr)
        assert value["error_count"] == 1, (source, value)
        diagnostic = value["diagnostics"][0]
        assert diagnostic["kind"] == "source" and diagnostic["message"] == message, (source, value)
        start = len(before.encode("utf-8"))
        end = start + len(literal)
        assert diagnostic["span"] == {
            "file": str(path), "start": position(source, start), "end": position(source, end),
        }, (source, diagnostic)


def unicode_escape_spans(compiler, path):
    string = 'fn main() {\n    let text = "가'.encode("utf-8")
    byte = b"fn main() { let value = '"
    following = b'" + "next"; let value = 7\n}'
    opening = r"expected `{` after `\u`"
    syntax = "expected one to six hex digits followed by `}` in a Unicode escape"
    scalar = "a Unicode escape must denote a Unicode scalar value"
    width = "a Unicode escape in a byte literal must be ASCII"
    cases = [
        (string, rb"\u", b"0041" + following, opening),
        (string, rb"\u", b"", opening),
        (string, rb"\u{}", following, syntax),
        (string, rb"\u{", b"g}" + following, syntax),
        (string, rb"\u{4", b"_1}" + following, syntax),
        (string, rb"\u{4", "１}".encode("utf-8") + following, syntax),
        (string, rb"\u{0000004", b"1}" + following, syntax),
        (string, rb"\u{41", following, syntax),
        (string, rb"\u{41", b"\n" + following, syntax),
        (string, rb"\u{41", b"", syntax),
        (string, rb"\u{d800}", following, scalar),
        (string, rb"\u{DFFF}", following, scalar),
        (string, rb"\u{110000}", following, scalar),
        (byte, rb"\u{80}", b"'; println(value) }", width),
        (byte, rb"\u{41", b"'; println(value) }", syntax),
    ]
    for before, escape, after, message in cases:
        source = before + escape + after
        path.write_bytes(source)
        result = run(compiler, "emit-tokens", path, "--error-format=json")
        assert result.returncode == 1 and not result.stdout, (source, result)
        diagnostic, = document(result.stderr)["diagnostics"]
        assert diagnostic["kind"] == "source" and diagnostic["message"] == message, (source, diagnostic)
        start = len(before)
        assert diagnostic["span"] == {
            "file": str(path), "start": position(source, start), "end": position(source, start + len(escape)),
        }, (source, diagnostic)


def unexpected_character_spans(compiler, path):
    before = 'fn main() {\n    let text = "가"; '.encode("utf-8")
    cases = [
        ("한".encode("utf-8"), "글 }".encode("utf-8"), "한"),
        ("é".encode("utf-8"), b"\xff }", "é"),
        ("🙂".encode("utf-8"), "한글 }".encode("utf-8"), "🙂"),
        (b"@", b"\xff }", "@"),
        (b"\xe2", b"\x82", "byte 0xe2"),  # Truncated after two bytes.
        (b"\xed", b"\xa0\x80 }", "byte 0xed"),  # Surrogate code point.
        (b"\xf4", b"\x90\x80\x80 }", "byte 0xf4"),  # Beyond U+10FFFF.
        (b"\x80", b" }", "byte 0x80"),  # Lone continuation byte.
    ]
    for offending, after, label in cases:
        source = before + offending + after
        path.write_bytes(source)
        text = run(compiler, "check", path)
        result = run(compiler, "check", path, "--error-format=json")
        assert text.returncode == result.returncode == 1, (source, text, result)
        assert not text.stdout and not result.stdout, (source, text, result)
        value = document(result.stderr)
        assert value["error_count"] == 1, (source, value)
        diagnostic = value["diagnostics"][0]
        assert diagnostic["kind"] == "source", (source, diagnostic)
        assert diagnostic["message"] == f"unexpected character `{label}`", (source, diagnostic)
        start = len(before)
        assert diagnostic["span"] == {
            "file": str(path), "start": position(source, start),
            "end": position(source, start + len(offending)),
        }, (source, diagnostic)
        compare(text.stderr.decode("utf-8"), value)


def literal_scalar_spans(compiler, path):
    prefix = 'fn main() {\n    let text = "한🙂"; let value = '.encode("utf-8")
    byte = prefix + b"'"
    string = prefix + b'"'
    byte_error = "a character literal is one byte between quotes"
    unknown = "unknown escape"
    cases = [
        (byte, "é".encode(), b"'; 7 }", byte_error),
        (byte, "한".encode(), "글'; 7 }".encode(), byte_error),
        (byte, "🙂".encode(), b"'; 7 }", byte_error),
        (byte, r"\é".encode(), b"'; 7 }", unknown),
        (string, r"\한".encode(), '글"; 7 }'.encode(), unknown),
        (string, r"\🙂".encode(), b'"; 7 }', unknown),
        (prefix, b"'a", b"b'; 7 }", byte_error),
        (prefix, b"'\xe2", b"\x82", byte_error),
        (prefix, b"'", b"", byte_error),
        (string, rb"\q", b'"; 7 }', unknown),
        (string, b"\\\n", b'"; 7 }', unknown),
        (string, b"\\\xe2", b"\x82", unknown),
        (string, b"\\", b"", unknown),
    ]
    for before, selected, after, message in cases:
        source = before + selected + after
        path.write_bytes(source)
        text = run(compiler, "emit-tokens", path)
        result = run(compiler, "emit-tokens", path, "--error-format=json")
        assert text.returncode == result.returncode == 1, (source, text, result)
        assert not text.stdout and not result.stdout, (source, text, result)
        value = document(result.stderr)
        diagnostic, = value["diagnostics"]
        assert diagnostic["kind"] == "source" and diagnostic["message"] == message, (source, diagnostic)
        start = len(before)
        assert diagnostic["span"] == {
            "file": str(path), "start": position(source, start),
            "end": position(source, start + len(selected)),
        }, (source, diagnostic)
        compare(text.stderr.decode("utf-8"), value)

    path.write_bytes(b"'\xff' '\xed' '\\xFF' '\\u{41}' " + '"é한🙂"'.encode())
    result = run(compiler, "emit-tokens", path)
    assert result.returncode == 0 and not result.stderr, result
    assert [line.split(maxsplit=3)[3] for line in result.stdout.splitlines()] == [
        b"char 255", b"char 237", b"char 255", b"char 65", b"str c3a9ed959cf09f9982", b"eof",
    ], result.stdout


def negative_cases(compiler):
    # Share parsed modules across all failing programs. Keep direct CLI
    # comparisons across entry points below, and check the protocol itself
    # against both renderers on the first and last file of this batch.
    paths = sorted(path.relative_to(ROOT) for path in (ROOT / "tests/fail").glob("*.jh"))
    assert paths
    requests = [["check", str(path), *flags] for path in paths
                for flags in ([], ["--error-format=json"])]
    with tempfile.TemporaryDirectory(prefix="jihoo-diagnostic-batch-") as directory:
        jobs = Path(directory) / "checks.jsonl"
        jobs.write_text("".join(json.dumps(args) + "\n" for args in requests))
        batch = run(compiler, "daemon", jobs, timeout=600)
    assert batch.returncode == 0 and not batch.stderr, batch.stderr
    rows = [json.loads(line) for line in batch.stdout.splitlines()]
    assert len(rows) == len(requests), (len(rows), len(requests))
    for i, path in enumerate(paths):
        text, structured = rows[2 * i:2 * i + 2]
        for j, row in enumerate((text, structured)):
            assert row["status"] == 1 and not row["stdout"], (path, row)
            if i in (0, len(paths) - 1):
                direct = run(compiler, *requests[2 * i + j])
                assert direct.returncode == 1 and not direct.stdout, direct
                assert row["stderr"].encode() == direct.stderr, (path, row, direct.stderr)
        compare(text["stderr"], document(structured["stderr"]))
    return len(paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "out/jihoo")
    args = parser.parse_args()
    compiler = args.compiler.resolve()

    count = negative_cases(compiler)
    compat = os.environ.get("JIHOO_COMPAT") == "1"

    # Exercise lexical, parse and import errors, and all frontend entry points.
    commands = [
        ("emit-tokens", "tests/selfhost/lex/at.jh"),
        ("emit-ast", "tests/selfhost/parse/expect_name.jh"),
        ("emit-program", "tests/selfhost/load/bad_import.jh"),
        ("fmt", "tests/selfhost/lex/at.jh"),
        ("fmt", "tests/selfhost/parse/expect_name.jh"),
        ("build", "tests/fail/use_after_move.jh"),
        ("run", "tests/fail/use_after_move.jh"),
        ("emit-mir", "tests/fail/use_after_move.jh"),
        ("emit-obj", "tests/fail/use_after_move.jh"),
    ]
    if compat:
        commands.append(("emit-llvm", "tests/fail/use_after_move.jh"))
    for command, path in commands:
        text = run(compiler, command, path)
        structured = run(compiler, command, path, "--error-format=json")
        assert text.returncode == structured.returncode == 1, (command, path)
        assert not structured.stdout, (command, path)
        compare(text.stderr.decode("utf-8", errors="replace"), document(structured.stderr))

    default = run(compiler, "check", "tests/fail/use_after_move.jh")
    explicit = run(compiler, "check", "--error-format=text", "tests/fail/use_after_move.jh")
    assert (default.returncode, default.stdout, default.stderr) == (
        explicit.returncode, explicit.stdout, explicit.stderr)
    repeated = run(compiler, "check", "tests/fail/use_after_move.jh",
                   "--error-format=json", "--error-format=text")
    assert (default.returncode, default.stdout, default.stderr) == (
        repeated.returncode, repeated.stdout, repeated.stderr)
    invalid = run(compiler, "check", "examples/hello.jh", "--error-format=invalid")
    assert invalid.returncode == 2 and b"unknown option" in invalid.stderr

    # Both renderers may be asked to report a file that could not be read.
    with tempfile.TemporaryDirectory(prefix="jihoo-diagnostics-") as directory:
        missing = Path(directory) / "missing.jh"
        for command in ["check", "fmt", "emit-tokens", "emit-ast", "prove"]:
            result = run(compiler, command, missing, "--error-format=json")
            assert result.returncode == 1 and not result.stdout
            value = document(result.stderr)
            assert value["diagnostics"][0]["span"] is None, value
            assert value["diagnostics"][0]["kind"] == "io", value
            assert "cannot read" in value["diagnostics"][0]["message"], value

        cubical_diagnostics(compiler, Path(directory) / "proof.jhp")
        cubical_literal_spans(compiler, Path(directory) / "proof.jh")
        tabbed_diagnostic_snippets(compiler, Path(directory) / "tabbed.jh")

        # Every unsuccessful invocation has one document: usage errors,
        # backend and linker errors, and files that need formatting.
        failures = [
            (["check"], 2, "usage", "no source file"),
            (["check", "examples/hello.jh", "--bogus"], 2, "usage", "unknown option `--bogus`"),
            (["check", "examples/hello.jh", "-o", "x"], 2, "usage", "check does not accept"),
            (["frobnicate", "examples/hello.jh"], 2, "usage", "unknown command `frobnicate`"),
            (["build", "examples/hello.jh", "--target", "sparc"], 2, "usage", "unknown target"),
            (["build", "examples/hello.jh", "no-such-input.o", "-o", Path(directory) / "x"],
             1, "backend", "no-such-input.o"),
            (["check", "examples/hello.jh", "--comptime-report", Path(directory) / "none" / "x.json"],
             1, "io", "cannot write"),
        ]
        if compat:
            failures.append((["emit-llvm", "examples/hello.jh", "-o", Path(directory) / "none" / "x.ll"],
                             1, "io", "cannot write"))
        for command in ["verify", "emit-obligations"]:
            failures.append(([command, missing], 2, "usage", f"unknown command `{command}`"))
        for flag in ["--verify", "--no-verify", "--audit-proved"]:
            failures.append((["check", missing, flag], 2, "usage", f"unknown option `{flag}`"))
        for arguments, code, kind, message in failures:
            text = run(compiler, *arguments)
            # The format option may come after the failing option.
            result = run(compiler, *arguments, "--error-format=json")
            assert text.returncode == result.returncode == code, (arguments, result)
            assert not text.stderr.startswith(b"{"), arguments
            value = document(result.stderr)
            assert len(value["diagnostics"]) == 1, value
            diagnostic = value["diagnostics"][0]
            assert diagnostic["kind"] == kind, (arguments, value)
            assert message in diagnostic["message"], (arguments, value)
            assert diagnostic["span"] is None and "usage:" not in diagnostic["message"], value
        # After `--`, the option belongs to the program.
        result = run(compiler, "check", "--", "--error-format=json")
        assert result.returncode == 2 and not result.stderr.startswith(b"{"), result

        unformatted = Path(directory) / "unformatted.jh"
        unformatted.write_bytes(b"fn main() {\n  let x = 1\n}\n")
        text = run(compiler, "fmt", unformatted, "--check")
        result = run(compiler, "fmt", unformatted, "--check", "--error-format=json")
        assert text.returncode == result.returncode == 1 and b"needs formatting" in text.stderr
        value = document(result.stderr)
        diagnostic = value["diagnostics"][0]
        assert diagnostic["kind"] == "format", value
        span = diagnostic["span"]
        assert span["file"] == str(unformatted) and span["start"] == position(
            unformatted.read_bytes(), 14), span

        # UTF-8 before an error must not be mistaken for UTF-16 columns.
        source = Path(directory) / '가"\\name.jh'
        source.write_text('fn main() { let text = "가"; println(missing) }\n', encoding="utf-8")
        result = run(compiler, "check", source, "--error-format=json")
        assert result.returncode == 1 and not result.stdout
        value = document(result.stderr)
        span = value["diagnostics"][0]["span"]
        assert span["file"] == str(source), span
        assert span["start"]["byte"] == source.read_bytes().index(b"missing"), span
        validate_span(span)

        malformed_number_spans(compiler, Path(directory) / "malformed-number.jh")
        unicode_escape_spans(compiler, Path(directory) / "unicode-escape.jh")
        unexpected_character_spans(compiler, Path(directory) / "unexpected-character.jh")
        literal_scalar_spans(compiler, Path(directory) / "literal-scalar.jh")

    environment = os.environ.copy()
    environment.update(JIHOO_LLVM="/no-library.so", JIHOO_CC="/no-compiler", JIHOO_LD="/no-linker")
    for options in [["--error-format=json"], ["--error-format=text"],
                    ["--error-format=json", "--error-format=text"]]:
        result = run(compiler, "check", "examples/hello.jh", *options, env=environment)
        assert result.returncode == 0 and not result.stdout and not result.stderr

    rendered = run(compiler, "run", "tests/diagnostics/render.jh", "-I", "compiler")
    assert rendered.returncode == 0 and not rendered.stderr, rendered.stderr
    values = [document(line) for line in rendered.stdout.splitlines()]
    assert len(values) == 4
    assert all(d["kind"] == "source" for v in values for d in v["diagnostics"])
    diagnostic = values[0]["diagnostics"][0]
    assert diagnostic["message"] == 'quote=" slash=\\ controls=\0\t\n\r\x1f 가 \ufffd\ufffd'
    span = diagnostic["span"]
    source = "\t가x\r\nsecond\n".encode("utf-8")
    assert span["file"] == 'path"\\\n가\ufffd.jh', span
    assert span["start"] == position(source, 1), span
    assert span["end"] == position(source, 10), span
    assert diagnostic["notes"][0]["span"]["start"] == position(source, 0)
    assert diagnostic["notes"][1] == {"message": "instance context", "span": None}
    assert values[1]["error_count"] == 23 and values[1]["truncated"] is True
    assert [d["message"] for d in values[1]["diagnostics"]] == [str(i) for i in range(20)]
    last_span = values[1]["diagnostics"][-1]["span"]
    assert last_span["start"] == last_span["end"] == position(source, len(source))
    assert values[2]["diagnostics"][0]["span"] is None
    reversed_span = values[3]["diagnostics"][0]["span"]
    assert reversed_span["start"] == reversed_span["end"] == position(source, 10)
    print(f"JSON diagnostics: {count} negative programs, frontend commands and renderer edge cases passed")


if __name__ == "__main__":
    main()
