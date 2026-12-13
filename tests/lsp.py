#!/usr/bin/env python3
"""Drive `jihoo lsp` as an editor would, over the Language Server Protocol."""

import argparse
import json
from pathlib import Path
import signal
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


class Client:
    def __init__(self, compiler, encodings, prepare_support=False, diagnostic_version_support=None, options=()):
        self.process = subprocess.Popen(
            [str(compiler), "lsp", *options], cwd=ROOT, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.next_id = 0
        self.notifications = []
        capabilities = {"general": {"positionEncodings": encodings}} if encodings else {}
        if prepare_support:
            capabilities["textDocument"] = {"rename": {"prepareSupport": True}}
        if diagnostic_version_support is not None:
            capabilities.setdefault("textDocument", {})["publishDiagnostics"] = {
                "versionSupport": diagnostic_version_support}
        result = self.request("initialize", {"processId": None, "rootUri": None,
                                             "capabilities": capabilities})
        self.capabilities = result["capabilities"]
        assert result["serverInfo"]["name"] == "jihoo", result
        self.notify("initialized", {})

    def send(self, message):
        self.send_raw(json.dumps(message).encode())

    def send_raw(self, body):
        self.process.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.process.stdin.flush()

    def receive(self):
        length = None
        while True:
            line = self.process.stdout.readline()
            assert line, self.process.stderr.read()
            line = line.strip()
            if not line:
                break
            name, value = line.split(b":", 1)
            if name.lower() == b"content-length":
                length = int(value)
        return json.loads(self.process.stdout.read(length))

    def request(self, method, params):
        self.next_id += 1
        self.send({"jsonrpc": "2.0", "id": self.next_id, "method": method, "params": params})
        while True:
            message = self.receive()
            if message.get("id") == self.next_id and "method" not in message:
                assert "error" not in message, message
                return message["result"]
            self.notifications.append(message)

    def request_error(self, method, params):
        self.next_id += 1
        self.send({"jsonrpc": "2.0", "id": self.next_id, "method": method, "params": params})
        while True:
            message = self.receive()
            if message.get("id") == self.next_id:
                return message["error"]
            self.notifications.append(message)

    def notify(self, method, params):
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def diagnostics(self, uri):
        """The next diagnostics published for `uri`."""
        return self.diagnostic_report(uri)["diagnostics"]

    def diagnostic_report(self, uri):
        while True:
            for i, message in enumerate(self.notifications):
                if (message.get("method") == "textDocument/publishDiagnostics"
                        and message["params"]["uri"] == uri):
                    del self.notifications[i]
                    return message["params"]
            self.notifications.append(self.receive())

    def close(self):
        assert self.request("shutdown", None) is None
        self.notify("exit", None)
        assert self.process.wait(timeout=30) == 0
        assert not self.process.stderr.read()


def uri(path):
    return path.resolve().as_uri()


def position(text, offset, utf8):
    before = text.encode()[:offset].decode()
    line = before.count("\n")
    column = before[before.rfind("\n") + 1:]
    units = len(column.encode()) if utf8 else len(column.encode("utf-16-le")) // 2
    return {"line": line, "character": units}


def malformed_json_number(compiler):
    client = Client(compiler, None)
    client.send_raw(b'{"jsonrpc":"2.0","id":99,"method":"shutdown","params":{"number":01}}')
    response = client.receive()
    assert response == {"jsonrpc": "2.0", "id": None,
                        "error": {"code": -32700, "message": "parse error"}}, response
    client.close()


def mixed_line_endings(compiler, directory):
    path = directory / "line-endings.jh"
    lines = [
        "fn earlier() {}\r",
        "fn occupied() {}\r\n",
        "fn main() {\n",
        '    let title = "한😀"; let value = 1;\r',
        '    print("한😀"); let copy = value\r\n',
        '    occupied(); println("한😀"); println(copy + missing);\n',
        "}\r",
    ]
    text = "".join(lines)
    path.write_bytes(text.encode())
    document = {"uri": uri(path)}
    for encodings, encoding in [(["utf-8", "utf-16"], "utf-8"), (None, "utf-16")]:
        client = Client(compiler, encodings, prepare_support=True)
        assert client.capabilities["positionEncoding"] == encoding

        def units(s):
            return len(s.encode()) if encoding == "utf-8" else len(s.encode("utf-16-le")) // 2

        def point(line, index):
            return {"line": line, "character": units(lines[line][:index])}

        def word_range(line, word):
            start = lines[line].index(word)
            return {"start": point(line, start), "end": point(line, start + len(word))}

        def at(pos):
            return {"textDocument": document, "position": pos}

        def change(version, source):
            client.notify("textDocument/didChange", {
                "textDocument": {**document, "version": version}, "contentChanges": [{"text": source}],
            })
            return client.diagnostics(document["uri"])

        client.notify("textDocument/didOpen", {"textDocument": {
            **document, "languageId": "jihoo", "version": 1, "text": text}})
        diagnostic, = client.diagnostics(document["uri"])
        assert "missing" in diagnostic["message"], diagnostic
        assert diagnostic["range"] == word_range(5, "missing"), diagnostic
        assert change(2, text.replace("missing", "0")) == []

        def hints(start, end):
            return client.request("textDocument/inlayHint", {
                "textDocument": document, "range": {"start": start, "end": end}})

        expected_hints = [
            {"position": word_range(line, name)["end"], "label": label, "kind": 1}
            for line, name, label in [(3, "title", ": str"), (3, "value", ": i64"), (4, "copy", ": i64")]
        ]
        assert hints(point(0, 0), point(6, 0)) == expected_hints
        value_end, copy_end = (hint["position"] for hint in expected_hints[1:])
        assert hints(value_end, copy_end) == expected_hints[1:2]
        assert hints(copy_end, point(5, 0)) == expected_hints[2:]

        use = word_range(4, "value")
        past_end = {**use["end"], "character": use["end"]["character"] + 1}
        definition = {"uri": document["uri"], "range": word_range(3, "value")}
        assert client.request("textDocument/definition", at(use["start"])) == definition
        assert client.request("textDocument/definition", at(past_end)) == definition
        assert client.request("textDocument/prepareRename", at(use["end"])) == {
            "range": use, "placeholder": "value"}
        assert client.request("textDocument/prepareRename", at(past_end)) is None
        emoji = point(4, lines[4].index("😀"))
        partial_scalar = {**emoji, "character": emoji["character"] + 1}
        assert client.request("textDocument/prepareRename", at(partial_scalar)) is None

        hover = client.request("textDocument/hover", at(word_range(5, "occupied")["start"]))
        assert "fn occupied()" in hover["contents"]["value"], hover
        conflict = client.request_error("textDocument/rename", {**at(use["start"]), "newName": "occupied"})
        assert "(line 2)" in conflict["message"], conflict
        edit, = client.request("textDocument/formatting", {"textDocument": document, "options": {}})
        assert edit["range"]["end"] == {"line": len(lines), "character": 0}, edit

        # The lexer stops the unterminated literal at LF, inside the CRLF pair.
        prefix = 'fn main() { let s = "한😀'
        unterminated, = change(3, prefix + "\r\n}")
        assert unterminated["message"] == "unterminated string", unterminated
        assert unterminated["range"]["end"] == {"line": 0, "character": units(prefix)}, unterminated
        client.close()


def erasure_symbols(compiler, directory):
    library = directory / "eraser.jh"
    main = directory / "erasure_use.jh"
    declaration = (
        "import std.erasure as bits\n"
        "#[erasure(0, /* ↔ */ record_byte, undo_byte)]\n"
        "pub fn permute(x: u8) -> u8 { x ^ 71 }\n"
        "#[erasure(0, hidden_record, hidden_undo)]\n"
        "fn private_byte(x: u8) -> u8 { x }\n"
    )
    source = (
        "import eraser as e\n"
        "import std.erasure\n"
        "fn main() {\n"
        "    var tape = erasure.Tape.new()\n"
        "    let y = e.record_byte(9, &tape)\n"
        "    let x = e.undo_byte(y, &tape).unwrap()\n"
        "    println(x)\n"
        "}\n"
    )
    library.write_text(declaration)
    main.write_text(source)
    client = Client(compiler, None)
    for file, code in [(main, source), (library, declaration)]:
        client.notify("textDocument/didOpen", {"textDocument": {
            "uri": uri(file), "languageId": "jihoo", "version": 1, "text": code}})
        assert client.diagnostics(uri(file)) == []
    symbols = client.request("textDocument/documentSymbol", {"textDocument": {"uri": uri(library)}})
    for name, signature in [
        ("record_byte", "pub fn record_byte(x: u8, inout tape: erasure.Tape) -> u8"),
        ("undo_byte", "pub fn undo_byte(y: u8, inout tape: erasure.Tape) -> Result(u8, erasure.UndoError)"),
    ]:
        offset = declaration.encode().index(name.encode())
        target = {"uri": uri(library), "range": {
            "start": position(declaration, offset, False),
            "end": position(declaration, offset + len(name), False),
        }}
        use = {"textDocument": {"uri": uri(main)},
               "position": position(source, source.encode().index(name.encode()) + 1, False)}
        assert client.request("textDocument/definition", use) == target
        assert signature in client.request("textDocument/hover", use)["contents"]["value"]
        assert next(s for s in symbols if s["name"] == name)["selectionRange"] == target["range"]
    client.close()


def adjoint_symbols(compiler, directory):
    library = directory / "diff_lib.jh"
    main = directory / "diff_use.jh"
    declaration = (
        "type Real = f64\n"
        "#[adjoint(step_vjp)]\n"
        "pub fn step(inout x: Real, a: Real) -> Real {\n"
        "    x *= a\n"
        "    x * x\n"
        "}\n"
    )
    source = (
        "import diff_lib as d\n"
        "fn main() {\n"
        "    var x = 2.0\n"
        "    var bx = 0.0\n"
        "    var ba = 0.0\n"
        "    let y = d.step_vjp(&x, 3.0, 1.0, 0.0, &bx, &ba)\n"
        "    println(y)\n"
        "}\n"
    )
    library.write_text(declaration)
    main.write_text(source)
    client = Client(compiler, None)
    for file, code in [(main, source), (library, declaration)]:
        client.notify("textDocument/didOpen", {"textDocument": {
            "uri": uri(file), "languageId": "jihoo", "version": 1, "text": code}})
        assert client.diagnostics(uri(file)) == []
    symbols = client.request("textDocument/documentSymbol", {"textDocument": {"uri": uri(library)}})
    name = "step_vjp"
    signature = (
        "pub fn step_vjp(inout x: f64, a: f64, seed: f64, seed_x: f64, "
        "inout bar_x: f64, inout bar_a: f64) -> f64"
    )
    offset = declaration.encode().index(name.encode())
    target = {"uri": uri(library), "range": {
        "start": position(declaration, offset, False),
        "end": position(declaration, offset + len(name), False),
    }}
    use = {"textDocument": {"uri": uri(main)},
           "position": position(source, source.encode().index(name.encode()) + 1, False)}
    assert client.request("textDocument/definition", use) == target
    assert signature in client.request("textDocument/hover", use)["contents"]["value"]
    assert next(s for s in symbols if s["name"] == name)["selectionRange"] == target["range"]
    client.close()


def reversible_symbols(compiler, directory):
    helper = directory / "steps.jh"
    main = directory / "reversal.jh"
    declaration = (
        "#[reversible(/* ↔ */ undo_step)]\n"
        "pub fn step(inout x: u8, key: u8) { x ^= key }\n"
        "#[reversible(hidden_inverse)]\n"
        "fn hidden(inout x: u8) { x ^= 1 }\n"
        "fn local(inout x: u8) { undo_step(&x, 42) }\n"
        "#[reversible(unexchange)]\n"
        "pub fn exchange(inout x: String, sink cargo: String) -> String { move cargo }\n"
    )
    source = (
        "import steps as s\n"
        "fn main() {\n"
        "    var x: u8 = 42\n"
        "    s.step(&x, 42)\n"
        "    s.undo_step(&x, 42)\n"
        "    inverse(s.step)(&x, 42)\n"
        "    inverse(inverse(local_step))(&x)\n"
        "}\n"
        "#[reversible(undo_local_step)]\n"
        "fn local_step(inout x: u8) { x ^= 1 }\n"
    )
    helper.write_text(declaration)
    main.write_text(source)
    client = Client(compiler, None, prepare_support=True)
    assert client.capabilities["renameProvider"] == {"prepareProvider": True}
    for file, text in [(main, source), (helper, declaration)]:
        client.notify("textDocument/didOpen", {"textDocument": {
            "uri": uri(file), "languageId": "jihoo", "version": 1, "text": text}})
        assert client.diagnostics(uri(file)) == []

    name = b"undo_step"
    arg = declaration.encode().index(name)
    call = source.encode().index(name)
    label = "pub fn undo_step(inout x: u8, key: u8)"

    def at(file, text, offset):
        return {"textDocument": {"uri": uri(file)}, "position": position(text, offset, False)}

    use = at(main, source, call + 1)
    declared = at(helper, declaration, arg + 1)
    location = client.request("textDocument/definition", use)
    assert location == {"uri": uri(helper), "range": {
        "start": position(declaration, arg, False),
        "end": position(declaration, arg + len(name), False),
    }}, location
    assert label in client.request("textDocument/hover", use)["contents"]["value"]
    assert label in client.request("textDocument/hover", declared)["contents"]["value"]
    for params, text, offset in [(use, source, call), (declared, declaration, arg)]:
        selection = client.request("textDocument/prepareRename", params)
        assert selection == {"range": {
            "start": position(text, offset, False),
            "end": position(text, offset + len(name), False),
        }, "placeholder": name.decode()}, selection

    for written, file, text, target, signature in [
        (b"inverse(s.step)", helper, declaration, b"pub fn step", "pub fn step(inout x: u8, key: u8)"),
        (b"inverse(local_step)", main, source, b"fn local_step", "fn local_step(inout x: u8)"),
    ]:
        name = written.split(b"(")[1][:-1].split(b".")[-1]
        use_position = source.encode().index(written) + len(written) - len(name)
        declaration_position = text.encode().index(target) + len(target) - len(name)
        params = at(main, source, use_position)
        found = client.request("textDocument/definition", params)
        assert found == {"uri": uri(file), "range": {
            "start": position(text, declaration_position, False),
            "end": position(text, declaration_position + len(name), False),
        }}, found
        assert signature in client.request("textDocument/hover", params)["contents"]["value"]

    refs = client.request("textDocument/references", {**declared, "context": {"includeDeclaration": False}})
    assert {(x["uri"], x["range"]["start"]["line"]) for x in refs} == {
        (uri(main), 4), (uri(helper), 4),
    }, refs
    refs = client.request("textDocument/references", {**use, "context": {"includeDeclaration": True}})
    assert len(refs) == 3 and location in refs, refs
    for origin in [use, declared]:
        edits = client.request("textDocument/rename", {**origin, "newName": "restore_step"})["changes"]
        assert sorted(edits) == sorted([uri(main), uri(helper)]), edits
        assert len(edits[uri(main)]) == 1 and len(edits[uri(helper)]) == 2, edits
        assert all(e["newText"] == "restore_step" for group in edits.values() for e in group), edits

    symbols = client.request("textDocument/documentSymbol", {"textDocument": {"uri": uri(helper)}})
    assert next(s for s in symbols if s["name"] == "undo_step")["selectionRange"] == location["range"]

    def request_in_edit(method, typed, version):
        text = source.replace("    s.undo_step(&x, 42)", "    " + typed)
        client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main), "version": version},
                                                 "contentChanges": [{"text": text}]})
        offset = text.encode().rindex(typed.encode()) + len(typed.encode())
        return client.request("textDocument/" + method, at(main, text, offset))

    completed = request_in_edit("completion", "s.", 2)
    by_name = {c["label"]: c for c in completed}
    assert set(by_name) == {"step", "undo_step", "exchange", "unexchange"}, completed
    assert by_name["undo_step"]["detail"] == label
    owned_label = "pub fn unexchange(inout x: String, sink cargo: String) -> String"
    assert by_name["unexchange"]["detail"] == owned_label
    signature = request_in_edit("signatureHelp", "s.undo_step(&x, ", 3)
    assert signature["activeParameter"] == 1, signature
    assert signature["signatures"] == [{"label": label, "parameters": [
        {"label": "inout x: u8"}, {"label": "key: u8"},
    ]}], signature
    signature = request_in_edit("signatureHelp", "s.unexchange(", 4)
    assert signature["signatures"] == [{"label": owned_label, "parameters": [
        {"label": "inout x: String"}, {"label": "sink cargo: String"},
    ]}], signature

    client.close()


def target_profiles(compiler, directory):
    path = directory / "profile_root.jh"
    for variant in ["native", "freestanding", "wasm32.wasi"]:
        (directory / f"platform.{variant}.jh").write_text("pub fn selected() -> i64 { 42 }\n")
    text = "import platform\nfn main() { println(platform.selected()) }\n"
    for variant, options in [("native", []), ("freestanding", ["--freestanding"]),
                             ("wasm32.wasi", ["--target", "wasm32"])]:
        client = Client(compiler, [], options=options)
        try:
            client.notify("textDocument/didOpen", {"textDocument": {
                "uri": uri(path), "languageId": "jihoo", "version": 1, "text": text,
            }})
            assert not client.diagnostics(uri(path))
            location = client.request("textDocument/definition", {
                "textDocument": {"uri": uri(path)},
                "position": position(text, text.index("selected"), False),
            })
            assert location["uri"] == uri(directory / f"platform.{variant}.jh"), location
        finally:
            client.close()


def effect_diagnostics(compiler, directory):
    source = (
        "#[no_panic]\n"
        "fn first(comptime T: type, xs: [T]) -> T { xs[0] }\n\n"
        "#[no_alloc]\n"
        "fn count(comptime T: type, x: T) -> i64 {\n"
        "    var v = Vec(T).new()\n"
        "    v.push(x)\n"
        "    v.len()\n"
        "}\n\n"
        "fn main() { println(first(i64, [1]) + count(i64, 1)) }\n"
    )
    fixed = source.replace("-> T { xs[0] }", "-> i64 { xs.len }").replace(
        "    var v = Vec(T).new()\n    v.push(x)\n    v.len()\n", "    1\n")
    path = directory / "effects.jh"
    client = Client(compiler, [])
    client.notify("textDocument/didOpen", {"textDocument": {
        "uri": uri(path), "languageId": "jihoo", "version": 1, "text": source,
    }})
    diagnostics = client.diagnostics(uri(path))
    assert len(diagnostics) == 2, diagnostics
    for attr, reason in [("#[no_panic]", "index out of bounds"),
                         ("#[no_alloc]", "allocates")]:
        diagnostic, = [d for d in diagnostics if attr in d["message"]]
        assert diagnostic["severity"] == 1, diagnostic
        assert any(reason in n["message"] for n in diagnostic["relatedInformation"]), diagnostic
    client.notify("textDocument/didChange", {
        "textDocument": {"uri": uri(path), "version": 2},
        "contentChanges": [{"text": fixed}],
    })
    assert client.diagnostics(uri(path)) == []
    client.close()


def cubical_diagnostics(compiler, directory):
    proof = {"uri": uri(directory / "unsaved proof.jhp")}
    for encodings, utf8 in ((["utf-8", "utf-16"], True), (None, False)):
        client = Client(compiler, encodings, diagnostic_version_support=True)
        with client.process:
            def update(version, text):
                document = {**proof, "version": version}
                if version == 1:
                    client.notify("textDocument/didOpen", {"textDocument": {
                        **document, "languageId": "jihoo", "text": text}})
                else:
                    client.notify("textDocument/didChange", {
                        "textDocument": document, "contentChanges": [{"text": text}]})
                report = client.diagnostic_report(proof["uri"])
                assert report["version"] == version, report
                return report["diagnostics"]

            def hints(start=(0, 0), end=(100, 0)):
                return client.request("textDocument/inlayHint", {"textDocument": proof, "range": {
                    "start": {"line": start[0], "character": start[1]},
                    "end": {"line": end[0], "character": end[1]}}})

            for version, before, token, after, message in [
                (1, "eval true;\r\ncheck ", "path", "(i, true) : Path(Bool, true, false);", "endpoint at 1"),
                (2, "eval ", "🙂", ";", "expected a name"),
                (3, "eval true", "", "", "expected `;`"),
                (4, "check fun(A, fun(x, ", "?", ")) : Pi(T, U, T -> T);",
                 "unsolved hole, goal A\n  A : U\n  x : A"),
            ]:
                source = before + token + after
                error, = update(version, source)
                assert message in error["message"] and error["severity"] == 1, error
                start = len(before.encode())
                assert error["range"] == {
                    "start": position(source, start, utf8),
                    "end": position(source, start + len(token.encode()), utf8)}, error
                assert hints() == []  # A failed file has no partial output.

            # Both silent checks and commands with output clear diagnostics.
            assert update(5, "check fun(A, fun(x, x)) : Pi(T, U, T -> T);") == []
            assert hints() == []
            query = "// π🙂\r\ntype (true) // comment ;\r  ; eval false; type\n  succ(zero) ;"
            assert update(6, query) == []
            expected = [
                {"position": {"line": 1, "character": 11}, "label": ": Bool", "kind": 1},
                {"position": {"line": 2, "character": 14}, "label": " = false"},
                {"position": {"line": 3, "character": 12}, "label": ": Nat", "kind": 1},
            ]
            assert hints() == expected
            assert hints((1, 11), (2, 14)) == expected[:1]
            assert hints((2, 14), (3, 12)) == expected[1:2]
            assert hints((2, 14), (2, 14)) == []
            big = "succ(" * 15 + "zero" + ")" * 15
            assert update(7, f"eval {big};") == []
            long_hint, = hints()
            assert long_hint["tooltip"] == big
            assert long_hint["label"] == " = " + big[:77] + "..."

            # Only the .jh buffer accepts Jihoo edits, even when the proof
            # contains the same text and the client sends the same diagnostic.
            jihoo = {"uri": uri(directory / "program.jh")}
            program = "fn main(){ let x=0; x=1 }\n"
            client.notify("textDocument/didOpen", {"textDocument": {
                **jihoo, "languageId": "jihoo", "version": 1, "text": program}})
            diagnostic, = client.diagnostics(jihoo["uri"])
            assert update(8, program)
            assert hints() == []
            for method, params in [
                ("textDocument/formatting", {"options": {}}),
                ("textDocument/codeAction", {"range": diagnostic["range"],
                                             "context": {"diagnostics": [diagnostic]}}),
                ("textDocument/rename", {"position": diagnostic["range"]["start"], "newName": "total"}),
            ]:
                assert client.request(method, {"textDocument": jihoo, **params})
                assert client.request(method, {"textDocument": proof, **params}) is None
            client.notify("textDocument/didClose", {"textDocument": proof})
            assert client.diagnostic_report(proof["uri"]) == {**proof, "version": 8, "diagnostics": []}
            client.close()


def queued_diagnostics(compiler, directory):
    # Send independent opens in one write and leave stdin open and idle.
    docs = [(uri(directory / f"queued_{name}.jh"), f"missing_{name}") for name in ("alpha", "beta")]
    batch = bytearray()
    for document, missing in docs:
        body = json.dumps({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": document, "languageId": "jihoo", "version": 1,
                             "text": f"fn main() {{ {missing} }}\n"}}}).encode()
        batch.extend(b"Content-Length: %d\r\n\r\n" % len(body) + body)

    def timeout(_signum, _frame):
        raise AssertionError("timed out waiting for queued diagnostics")

    client = Client(compiler, None)
    with client.process:
        previous = signal.signal(signal.SIGALRM, timeout)
        try:
            signal.alarm(5)
            client.process.stdin.write(batch)
            client.process.stdin.flush()
            for document, missing in docs:
                diagnostics = client.diagnostics(document)
                assert [d["message"] for d in diagnostics] == [f"unknown name `{missing}`"], diagnostics
            client.close()
        finally:
            signal.alarm(0)
            signal.signal(signal.SIGALRM, previous)
            if client.process.poll() is None:
                client.process.stdin.close()
                try:
                    client.process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    client.process.kill()


def diagnostic_versions(compiler, directory):
    def open_file(client, path, text, **version):
        client.notify("textDocument/didOpen", {"textDocument": {
            "uri": uri(path), "languageId": "jihoo", "text": text, **version}})

    def change_params(path, text, **version):
        return {"textDocument": {"uri": uri(path), **version}, "contentChanges": [{"text": text}]}

    def report(client, path, version, messages):
        publication = client.diagnostic_report(uri(path))
        if version is None:
            assert "version" not in publication, publication
        else:
            assert publication.get("version") == version, publication
        assert [d["message"] for d in publication["diagnostics"]] == messages, publication

    path = directory / "versioned.jh"
    broken = "fn main() { missing }\n"
    fixed = "fn main() {}\n"
    for support in (True, False, None):
        client = Client(compiler, None, diagnostic_version_support=support)
        with client.process:
            open_file(client, path, broken, version=21)
            report(client, path, 21 if support else None, ["unknown name `missing`"])

            # Apply the complete burst before checking the document again.
            batch = bytearray()
            for version, text in ((23, "fn main() { old23 }\n"), (25, "fn main() { old25 }\n"), (27, fixed)):
                body = json.dumps({"jsonrpc": "2.0", "method": "textDocument/didChange",
                                   "params": change_params(path, text, version=version)}).encode()
                batch.extend(b"Content-Length: %d\r\n\r\n" % len(body) + body)
            client.process.stdin.write(batch)
            client.process.stdin.flush()
            report(client, path, 27 if support else None, [])
            client.notify("textDocument/didClose", {"textDocument": {"uri": uri(path)}})
            report(client, path, 27 if support else None, [])

            if support:
                open_file(client, path, broken)
                report(client, path, None, ["unknown name `missing`"])
                client.notify("textDocument/didChange", change_params(path, fixed, version=0))
                report(client, path, 0, [])
                client.notify("textDocument/didChange", change_params(path, broken))
                report(client, path, None, ["unknown name `missing`"])
            client.close()

    dependency = directory / "versioned_dependency.jh"
    dependency.write_text("pub fn bad() { missing_disk }\n")
    importing = "import versioned_dependency\nfn main() { versioned_dependency.bad() }\n"
    client = Client(compiler, None, diagnostic_version_support=True)
    with client.process:
        open_file(client, path, importing, version=90)
        report(client, dependency, None, ["unknown name `missing_disk`"])
        report(client, path, 90, [])

        open_file(client, dependency, "pub fn bad() { missing_overlay }\n", version=41)
        report(client, dependency, 41, ["unknown name `missing_overlay`"])
        client.notify("textDocument/didChange", change_params(path, importing, version=92))
        report(client, dependency, 41, ["unknown name `missing_overlay`"])
        report(client, path, 92, [])
        client.notify("textDocument/didChange", change_params(path, fixed, version=93))
        report(client, dependency, 41, [])
        report(client, path, 93, [])
        client.close()


def diagnostic_aliases(compiler, directory):
    real = directory / "diagnostic_target.jh"
    symlink = directory / "diagnostic_link.jh"
    fixed = "pub fn work() {}\n"
    real.write_text(fixed)
    symlink.symlink_to(real.name)
    edit = symlink.as_uri()
    encoded = real.as_uri().replace("/diagnostic_target.jh", "/%64iagnostic_target.jh")
    root = uri(directory / "diagnostic_importer.jh")
    importing = "import diagnostic_target\nfn main() { diagnostic_target.work() }\n"

    client = Client(compiler, None, diagnostic_version_support=True)
    with client.process:
        def open_file(document, version, text):
            client.notify("textDocument/didOpen", {"textDocument": {
                "uri": document, "version": version, "languageId": "jihoo", "text": text}})

        def change(document, version, text):
            client.notify("textDocument/didChange", {"textDocument": {"uri": document, "version": version},
                                                     "contentChanges": [{"text": text}]})

        def report(document, version):
            message = client.receive()
            assert message["method"] == "textDocument/publishDiagnostics", message
            params = message["params"]
            assert params["uri"] == document and params.get("version") == version, params
            return params["diagnostics"]

        open_file(edit, 8, 'pub fn work() { println("x".len()) }\n')
        diagnostic, = report(edit, 8)
        actions = client.request("textDocument/codeAction", {
            "textDocument": {"uri": edit}, "range": diagnostic["range"],
            "context": {"diagnostics": [diagnostic]}})
        assert len(actions) == 1 and list(actions[0]["edit"]["changes"]) == [edit], actions
        change(edit, 9, fixed)
        assert report(edit, 9) == []

        open_file(encoded, 41, "pub fn work() { missing_encoded }\n")
        assert [d["message"] for d in report(encoded, 41)] == ["unknown name `missing_encoded`"]
        # Each alias uses its own text when checked. Imports use the last
        # opened alias, even after an edit to the other one.
        change(edit, 10, "pub fn work() { missing_link }\n")
        assert [d["message"] for d in report(edit, 10)] == ["unknown name `missing_link`"]
        open_file(root, 90, importing)
        assert [d["message"] for d in report(encoded, 41)] == ["unknown name `missing_encoded`"]
        assert report(root, 90) == []
        change(root, 91, "fn main() {}\n")
        assert report(encoded, 41) == []
        assert report(root, 91) == []

        # An instantiation diagnostic belongs at the use, with the aliased
        # source as its related location.
        change(encoded, 42, "pub fn work(comptime T: type, x: T) { x.missing_generic() }\n")
        assert report(encoded, 42) == []
        change(root, 92, importing.replace("work()", "work(7)"))
        diagnostic, = report(root, 92)
        assert "missing_generic" in diagnostic["message"], diagnostic
        assert diagnostic["relatedInformation"][0]["message"] == "the error is here", diagnostic
        assert diagnostic["relatedInformation"][0]["location"]["uri"] == encoded, diagnostic

        for document, version in ((root, 92), (edit, 10), (encoded, 42)):
            client.notify("textDocument/didClose", {"textDocument": {"uri": document}})
            assert report(document, version) == []
        client.close()
    assert real.read_text() == fixed


def length_quick_fixes(compiler, directory):
    document = {"uri": uri(directory / "length-quick-fixes.jh")}
    source = (
        'fn nested() { let xs = [1, 2]; print("한😀"); println(xs.len()) }\r\n'
        'fn chained() -> String { "abc".len(/* keep () */).to_string() }\r\n'
        'fn multiline() -> i64 {\r\n'
        '    [1, 2].len( // keep )\r\n'
        '        /* keep ( */\r\n'
        '    ) + 1\r\n'
        '}\r\n'
        'fn cast() -> i32 { "x".len()as i32 }\r\n'
        'fn main() { nested(); println(chained()); println(multiline()); println(cast()) }\r\n'
    )
    lines = source.splitlines(keepends=True)
    whole = {"start": {"line": 0, "character": 0}, "end": {"line": len(lines), "character": 0}}
    for encodings, utf8 in ((["utf-8", "utf-16"], True), (None, False)):
        client = Client(compiler, encodings)
        with client.process:
            def actions(diagnostics, selection=whole):
                return client.request("textDocument/codeAction", {
                    "textDocument": document, "range": selection, "context": {"diagnostics": diagnostics}})

            def change(version, text):
                client.notify("textDocument/didChange", {
                    "textDocument": {**document, "version": version}, "contentChanges": [{"text": text}]})

            def offset(point):
                line, column = point["line"], point["character"]
                start = len("".join(lines[:line]).encode())
                if utf8:
                    return start + column
                prefix = lines[line].encode("utf-16-le")[:2 * column].decode("utf-16-le")
                return start + len(prefix.encode())

            client.notify("textDocument/didOpen", {"textDocument": {
                **document, "languageId": "jihoo", "version": 1, "text": source}})
            diagnostics = client.diagnostics(document["uri"])
            assert len(diagnostics) == 4, diagnostics
            assert all("read the length with `.len`, without parentheses" in d["message"]
                       for d in diagnostics), diagnostics
            fixes = actions(diagnostics)
            assert len(fixes) == len(diagnostics), fixes
            assert all(f["kind"] == "quickfix" and f["diagnostics"] == [d]
                       for f, d in zip(fixes, diagnostics)), fixes
            nested = diagnostics[0]
            start, end = nested["range"]["start"], nested["range"]["end"]
            adjacent = {"start": start, "end": {**end, "character": end["character"] + 1}}
            assert actions([{**nested, "range": adjacent}]) == []
            different = nested["message"] + "\nextra note"
            assert actions([{**nested, "message": different}]) == []
            assert actions([nested], {"start": end, "end": end}) == []
            assert actions([nested], nested["range"]) == [fixes[0]]

            edits = []
            for fix in fixes:
                for edit in fix["edit"]["changes"][document["uri"]]:
                    lo, hi = offset(edit["range"]["start"]), offset(edit["range"]["end"])
                    edits.append((lo, hi, edit["newText"].encode()))
            corrected = source.encode()
            for lo, hi, replacement in sorted(edits, reverse=True):
                corrected = corrected[:lo] + replacement + corrected[hi:]
            expected = (source.replace("xs.len()", "xs.len")
                        .replace("len(/* keep () */)", "len/* keep () */")
                        .replace("[1, 2].len( //", "([1, 2].len //")
                        .replace("len()as", "len as"))
            assert corrected.decode() == expected, corrected

            # The old range still encloses the same tokens, but the method
            # is now valid. Send the change and request before another check.
            overridden = source + "impl [i64; 2] { fn len(self) -> i64 { 42 } }\r\n"
            messages = [
                {"method": "textDocument/didChange", "params": {
                    "textDocument": {**document, "version": 2}, "contentChanges": [{"text": overridden}]}},
                {"method": "textDocument/codeAction", "id": client.next_id + 1, "params": {
                    "textDocument": document, "range": whole, "context": {"diagnostics": [nested]}}},
            ]
            batch = bytearray()
            for message in messages:
                body = json.dumps({"jsonrpc": "2.0", **message}).encode()
                batch.extend(b"Content-Length: %d\r\n\r\n" % len(body) + body)
            client.next_id += 1
            client.process.stdin.write(batch)
            client.process.stdin.flush()
            assert client.receive() == {"jsonrpc": "2.0", "id": client.next_id, "result": []}
            current = client.diagnostics(document["uri"])
            assert len(current) == 2, current
            assert actions([nested]) == []

            change(3, source)
            assert client.diagnostics(document["uri"]) == diagnostics
            assert actions(diagnostics) == fixes
            change(4, expected)
            assert client.diagnostics(document["uri"]) == []

            change(5, 'fn main() { println("abc".len(1)) }\r\n')
            with_args, = client.diagnostics(document["uri"])
            assert actions([with_args], with_args["range"]) == []
            client.close()


def imported_length_quick_fixes(compiler, directory):
    helper = directory / "length_methods.jh"
    root = directory / "uses_length_methods.jh"
    original = "pub fn marker() -> i64 { 0 }\n"
    overriding = original + "impl [i64; 2] { pub fn len(self) -> i64 { 99 } }\n"
    helper.write_text(original)
    source = "import length_methods\nfn main() { let xs = [1, 2]; println(xs.len()) }\n"
    client = Client(compiler, None)
    with client.process:
        def open_file(path, text):
            client.notify("textDocument/didOpen", {"textDocument": {
                "uri": uri(path), "languageId": "jihoo", "version": 1, "text": text}})

        def change(path, version, text):
            client.notify("textDocument/didChange", {
                "textDocument": {"uri": uri(path), "version": version}, "contentChanges": [{"text": text}]})

        def actions(diagnostic):
            return client.request("textDocument/codeAction", {
                "textDocument": {"uri": uri(root)}, "range": diagnostic["range"],
                "context": {"diagnostics": [diagnostic]}})

        open_file(root, source)
        diagnostic, = client.diagnostics(uri(root))
        offered = actions(diagnostic)
        assert len(offered) == 1, offered
        unrelated = directory / "unrelated_length.jh"
        open_file(unrelated, "fn other() {}\n")
        assert client.diagnostics(uri(root)) == [diagnostic]
        assert actions(diagnostic) == offered
        assert client.diagnostics(uri(unrelated)) == []

        # The imported overlay can add the method without changing the root text.
        open_file(helper, overriding)
        assert actions(diagnostic) == []
        assert client.diagnostics(uri(root)) == []
        change(helper, 2, original)
        change(root, 2, source)
        diagnostic, = client.diagnostics(uri(root))
        assert len(actions(diagnostic)) == 1
        change(helper, 3, overriding)
        assert actions(diagnostic) == []
        assert client.diagnostics(uri(root)) == []
        assert actions(diagnostic) == []

        # Closing the import switches the root back to the on-disk method.
        change(helper, 4, original)
        change(root, 3, source)
        diagnostic, = client.diagnostics(uri(root))
        assert len(actions(diagnostic)) == 1
        helper.write_text(overriding)
        client.notify("textDocument/didClose", {"textDocument": {"uri": uri(helper)}})
        assert actions(diagnostic) == []
        assert client.diagnostics(uri(root)) == []
        client.close()


def completion_recovery(client, directory, utf8):
    imported = directory / "completion_recovery_import.jh"
    imported.write_text("pub fn make() -> i64 { 0 }\n")
    dependency = {"uri": uri(imported)}
    client.notify("textDocument/didOpen", {"textDocument": {
        **dependency, "languageId": "jihoo", "version": 1, "text": 'pub fn make() -> str { "[" }\n'}})
    assert client.diagnostics(dependency["uri"]) == []

    document = {"uri": uri(directory / "completion_recovery.jh")}
    prefix = 'fn main() { let data = [1, 2, 3]; println("가😀"); println(data.le'
    client.notify("textDocument/didOpen", {"textDocument": {
        **document, "languageId": "jihoo", "version": 1, "text": prefix}})
    diagnostic, = client.diagnostics(document["uri"])
    eof = position(prefix, len(prefix.encode()), utf8)
    assert diagnostic["range"] == {"start": eof, "end": eof}, diagnostic

    def complete(source_prefix, suffix=""):
        return client.request("textDocument/completion", {"textDocument": document,
            "position": position(source_prefix + suffix, len(source_prefix.encode()), utf8)})

    length = {"label": "len", "kind": 5, "detail": "len: i64"}
    assert complete(prefix) == [length]
    assert client.request("textDocument/documentSymbol", {"textDocument": document}) is None
    cases = [
        ("fn main() {\r\n    let data = [1, 2, 3]\r\n    let mark = ')'\r\n    println([data.le",
         " /* ] /* nested ) */ } */ // {)]", [length]),
        ("import completion_recovery_import\nfn main() { let x = completion_recovery_import.make().le",
         "", [length]),
        ("fn main() { let data = [1]; let x = dat", "", [{"label": "data", "kind": 6}]),
        (prefix, "]", []),
        (prefix, " /* unterminated", []),
        (prefix, ' + "unterminated', []),
        ("fn main() { let data = [1]; let x = data.le", "\nlet broken =", []),
        ("import nonexistent_completion_module\n" + prefix, "", []),
    ]
    for version, (start, suffix, expected) in enumerate(cases, 2):
        client.notify("textDocument/didChange", {"textDocument": {**document, "version": version},
            "contentChanges": [{"text": start + suffix}]})
        assert client.diagnostics(document["uri"])
        items = complete(start, suffix)
        assert items == expected, (start, suffix, items)

    client.notify("textDocument/didChange", {"textDocument": {**document, "version": len(cases) + 2},
        "contentChanges": [{"text": prefix + "n) }"}]})
    assert client.diagnostics(document["uri"]) == []
    assert complete(prefix, "n) }") == [length]
    for doc in (document, dependency):
        client.notify("textDocument/didClose", {"textDocument": doc})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "out/jihoo")
    compiler = parser.parse_args().compiler.resolve()

    malformed_json_number(compiler)
    with tempfile.TemporaryDirectory(prefix="jihoo-lsp-") as directory:
        directory = Path(directory)
        mixed_line_endings(compiler, directory)
        target_profiles(compiler, directory)
        helper = directory / "helper.jh"
        helper.write_text("pub fn twice(x: i64) -> i64 { x * 2 }\n")
        main_file = directory / "main.jh"
        main_file.write_text("fn main() {}\n")
        source = ("import std.mem\nimport helper\n\n"
                  "struct Point {\n    x: i64\n}\n\n"
                  "struct Bag {\n    items: Vec(String)\n}\n\n"
                  "fn main() {\n"
                  "    let s = \"가😀\"; let value = helper.twice(2)\n"
                  "    var v = Vec(String).new()\n"
                  "    let p = Point { x: value }\n"
                  "    let old = mem.replace(&v, Vec(String).new())\n"
                  "    let bag = Bag { items: Vec(String).new() }\n"
                  "    println(value + p.x + old.len() + s.len + bag.items.len() + missing)\n"
                  "}\n")
        error_offset = source.encode().index(b"missing")

        for encodings, utf8 in [(["utf-8", "utf-16"], True), (None, False)]:
            client = Client(compiler, encodings, prepare_support=utf8)
            assert client.capabilities["positionEncoding"] == ("utf-8" if utf8 else "utf-16")
            assert client.capabilities["definitionProvider"] is True

            # Unsaved text is checked, not the file on disk.
            client.notify("textDocument/didOpen", {"textDocument": {
                "uri": uri(main_file), "languageId": "jihoo", "version": 1, "text": source}})
            diagnostics = client.diagnostics(uri(main_file))
            assert len(diagnostics) == 1, diagnostics
            diagnostic = diagnostics[0]
            assert "missing" in diagnostic["message"] and diagnostic["severity"] == 1, diagnostic
            assert diagnostic["range"]["start"] == position(source, error_offset, utf8), diagnostic
            assert diagnostic["range"]["end"] == position(source, error_offset + 7, utf8), diagnostic

            def definition(word, occurrence=0, after=0):
                offset = source.encode().index(word.encode(), after)
                for _ in range(occurrence):
                    offset = source.encode().index(word.encode(), offset + 1)
                return client.request("textDocument/definition", {
                    "textDocument": {"uri": uri(main_file)},
                    "position": position(source, offset + 1, utf8)})

            # A local, after a multibyte one on the same line.
            found = definition("value", 2)
            assert found["uri"] == uri(main_file), found
            assert found["range"]["start"] == position(source, source.encode().index(b"value"), utf8)
            # An item of an imported module, and the module itself.
            found = definition("twice")
            assert found["uri"] == uri(helper) and found["range"]["start"] == {"line": 0, "character": 7}
            found = definition("helper", 1)
            assert found["uri"] == uri(helper) and found["range"]["start"] == {"line": 0, "character": 0}
            # A struct, its field, and items of the standard library.
            found = definition("Point", 1)
            assert found["range"]["start"] == position(source, source.encode().index(b"Point"), utf8)
            found = definition("x", 0, source.encode().index(b"p.x"))
            assert found["range"]["start"] == position(source, source.encode().index(b"x: i64"), utf8)
            found = definition("replace")
            assert found["uri"] == uri(ROOT / "lib/std/mem.jh"), found
            found = definition("Vec")
            assert found["uri"] == uri(ROOT / "lib/std/vec.jh"), found

            # Fixing the error clears it.
            fixed = source.replace(" + missing", "")
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 2},
                                                     "contentChanges": [{"text": fixed}]})
            assert client.diagnostics(uri(main_file)) == []

            # Hover: a local's type as the compiler inferred it, and an
            # item's or field's declaration.
            assert client.capabilities["hoverProvider"] is True

            def hover(word, occurrence=0, after=0):
                offset = fixed.encode().index(word.encode(), after)
                for _ in range(occurrence):
                    offset = fixed.encode().index(word.encode(), offset + 1)
                found = client.request("textDocument/hover", {
                    "textDocument": {"uri": uri(main_file)},
                    "position": position(fixed, offset + 1, utf8)})
                return found["contents"]["value"] if found else None

            assert "value: i64" in hover("value", 2), hover("value", 2)
            assert "v: Vec(String)" in hover("v", 0, fixed.encode().index(b"var v") + 4), hover("v", 0, fixed.encode().index(b"var v") + 4)
            assert "old: Vec(String)" in hover("old", 1), hover("old", 1)
            assert "s: str" in hover("s", 0, fixed.encode().index(b"let s")), hover("s")
            assert "p: Point" in hover("p", 0, fixed.encode().index(b"p.x")), hover("p")
            assert "pub fn twice(x: i64) -> i64" in hover("twice"), hover("twice")
            assert "struct Point" in hover("Point", 1), hover("Point", 1)
            assert "x: i64" in hover("x", 0, fixed.encode().index(b"p.x")), hover("x")
            # `value.name` by the receiver's type: Vec's `len`, not every `len`.
            offset = fixed.encode().index(b"old.len") + 4
            found = client.request("textDocument/definition", {
                "textDocument": {"uri": uri(main_file)},
                "position": position(fixed, offset + 1, utf8)})
            assert isinstance(found, dict) and found["uri"] == uri(ROOT / "lib/std/vec.jh"), found
            assert "pub fn len(self) -> i64" in hover("len", 0, fixed.encode().index(b"old.len")), \
                hover("len", 0, fixed.encode().index(b"old.len"))
            # Through a field: `bag.items.len()` is Vec's too.
            offset = fixed.encode().index(b"bag.items.len") + 10
            found = client.request("textDocument/definition", {
                "textDocument": {"uri": uri(main_file)},
                "position": position(fixed, offset + 1, utf8)})
            assert isinstance(found, dict) and found["uri"] == uri(ROOT / "lib/std/vec.jh"), found
            assert "items: Vec(String)" in hover("items", 1), hover("items", 1)
            # A trait's default method: Show's `to_string`, not String's.
            fixed2 = fixed.replace("    let bag =", "    let shown = p.x.to_string()\n    let bag =")
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 100},
                                                     "contentChanges": [{"text": fixed2}]})
            assert client.diagnostics(uri(main_file)) == []
            offset = fixed2.encode().index(b"p.x.to_string") + 4
            found = client.request("textDocument/definition", {
                "textDocument": {"uri": uri(main_file)},
                "position": position(fixed2, offset + 1, utf8)})
            assert isinstance(found, dict) and found["uri"] == uri(ROOT / "lib/std/prelude.jh"), found
            # Receivers that are calls and indexes: `origin().x` is Point's
            # field, `bag.items[0].len()` String's method.
            fixed3 = fixed.replace("fn main() {", "fn origin() -> Point { Point { x: 1 } }\n\nfn main() {").replace(
                "    println(", "    let ox = origin().x + bag.items[0].len()\n    println(")
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 102},
                                                     "contentChanges": [{"text": fixed3}]})
            assert client.diagnostics(uri(main_file)) == []
            offset = fixed3.encode().index(b"origin().x") + 9
            found = client.request("textDocument/definition", {
                "textDocument": {"uri": uri(main_file)},
                "position": position(fixed3, offset, utf8)})
            assert isinstance(found, dict) and found["uri"] == uri(main_file), found
            assert found["range"]["start"] == position(fixed3, fixed3.encode().index(b"x: i64"), utf8), found
            offset = fixed3.encode().index(b"[0].len") + 5
            found = client.request("textDocument/definition", {
                "textDocument": {"uri": uri(main_file)},
                "position": position(fixed3, offset, utf8)})
            assert isinstance(found, dict) and found["uri"] == uri(ROOT / "lib/std/string.jh"), found
            # The outline: items, with fields, variants and methods inside.
            assert client.capabilities["documentSymbolProvider"] is True
            outline = ("enum Shape {\n    Dot\n    Square(i64)\n}\n\n"
                       "impl Show for Shape {\n    fn to_string(self) -> String { String.from(\"s\") }\n}\n\n"
                       "const LIMIT: i64 = 3\n")
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 103},
                                                     "contentChanges": [{"text": fixed + "\n" + outline}]})
            symbols = client.request("textDocument/documentSymbol", {"textDocument": {"uri": uri(main_file)}})
            names = [(s["name"], s["kind"]) for s in symbols]
            assert names == [("Point", 23), ("Bag", 23), ("main", 12), ("Shape", 10),
                             ("impl Show for Shape", 19), ("LIMIT", 14)], names
            point = symbols[0]
            assert point["selectionRange"]["start"] == position(fixed, fixed.encode().index(b"Point"), utf8), point
            assert [(c["name"], c["kind"]) for c in point["children"]] == [("x", 8)], point
            shape = symbols[3]
            assert [c["name"] for c in shape["children"]] == ["Dot", "Square"], shape
            assert [(c["name"], c["kind"]) for c in symbols[4]["children"]] == [("to_string", 12)], symbols[4]
            assert client.diagnostics(uri(main_file)) == []
            # References.
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 105},
                                                     "contentChanges": [{"text": fixed}]})
            assert client.diagnostics(uri(main_file)) == []
            assert client.capabilities["referencesProvider"] is True

            def references(word, occurrence, after, declaration):
                offset = fixed.encode().index(word.encode(), after)
                for _ in range(occurrence):
                    offset = fixed.encode().index(word.encode(), offset + 1)
                found = client.request("textDocument/references", {
                    "textDocument": {"uri": uri(main_file)},
                    "position": position(fixed, offset + 1, utf8),
                    "context": {"includeDeclaration": declaration}})
                return sorted((r["uri"], r["range"]["start"]["line"], r["range"]["start"]["character"])
                              for r in found)
            def at(offset, file=None):
                start = position(fixed, offset, utf8)
                return (file or uri(main_file), start["line"], start["character"])
            src = fixed.encode()
            # A local's uses, then with its declaration.
            declared = src.index(b"value")
            uses = sorted([at(src.index(b"x: value") + 3), at(src.index(b"(value") + 1)])
            assert references("value", 0, 0, False) == uses, references("value", 0, 0, False)
            assert references("value", 2, 0, True) == sorted(uses + [at(declared)])
            # A field: its declaration, the struct literal's field and `p.x`.
            found = references("x", 0, src.index(b"p.x"), True)
            assert found == sorted([at(src.index(b"x: i64")), at(src.index(b"x: value")),
                                    at(src.index(b"p.x") + 2)]), found
            # Vec's `len`, not `str`'s (`s.len`): `old.len()` and
            # `bag.items.len()`, besides those in other files.
            found = [r for r in references("len", 0, src.index(b"old.len"), False)
                     if r[0] == uri(main_file)]
            assert found == sorted([at(src.index(b"old.len") + 4),
                                    at(src.index(b"items.len") + 6)]), found
            # An item of another module, from its use.
            found = references("twice", 0, 0, True)
            assert found == sorted([(uri(helper), 0, 7), at(src.index(b"twice"))]), found
            # Rename: every edit, in each file that changes.
            if utf8:
                assert client.capabilities["renameProvider"] == {"prepareProvider": True}
            else:
                assert client.capabilities["renameProvider"] is True

            if utf8:
                def prepare(pos, file=main_file):
                    return client.request("textDocument/prepareRename", {
                        "textDocument": {"uri": uri(file)}, "position": pos})

                # Clicked declarations and uses have different ranges. The
                # string before `value` and `twice` affects their columns.
                for name, offset in [("value", declared), ("value", src.index(b"x: value") + 3),
                                     ("twice", src.index(b"twice"))]:
                    end = offset + len(name)
                    expected = {"range": {
                        "start": position(fixed, offset, utf8),
                        "end": position(fixed, end, utf8),
                    }, "placeholder": name}
                    # As with direct rename, the caret can be at the end of the name.
                    for caret in (offset + 1, end):
                        selection = prepare(position(fixed, caret, utf8))
                        assert selection == expected, selection
                # A caret after the opening parenthesis is past that boundary.
                after_twice = src.index(b"twice(") + len(b"twice")
                assert prepare(position(fixed, after_twice + 1, utf8)) is None
                assert prepare(position(fixed, src.index(b"helper.twice") + 1, utf8)) is None
                assert prepare(position(fixed, src.index(b"old.len") + 5, utf8)) is None
                assert prepare(position(fixed, src.index(b"    let s") + 1, utf8)) is None
                emoji = position(fixed, src.index("😀".encode()), utf8)
                assert prepare({**emoji, "character": emoji["character"] + 1}) is None
                assert prepare({"line": 0, "character": -1}) is None
                assert prepare({"line": 100, "character": 0}) is None
                assert prepare({"line": 0, "character": 0}, helper) is None

            def rename_params(word, after, new_name):
                return {"textDocument": {"uri": uri(main_file)},
                        "position": position(fixed, src.index(word.encode(), after) + 1, utf8),
                        "newName": new_name}

            def edits(result):
                return sorted((u, e["range"]["start"]["line"], e["range"]["start"]["character"],
                               e["newText"]) for u, es in result["changes"].items() for e in es)
            renamed = client.request("textDocument/rename", rename_params("value", 0, "amount"))
            assert edits(renamed) == sorted(x + ("amount",) for x in uses + [at(declared)]), renamed
            renamed = client.request("textDocument/rename", rename_params("x", src.index(b"p.x"), "y"))
            assert edits(renamed) == sorted(x + ("y",) for x in [
                at(src.index(b"x: i64")), at(src.index(b"x: value")), at(src.index(b"p.x") + 2)]), renamed
            # An item of another module, in that module's file too.
            renamed = client.request("textDocument/rename", rename_params("twice", 0, "double"))
            assert edits(renamed) == sorted([(uri(helper), 0, 7, "double"),
                                             at(src.index(b"twice")) + ("double",)]), renamed
            # A use the search does not see (in another module that is not
            # open) makes the renamed program fail to check: refused.
            helper.write_text("pub fn twice(x: i64) -> i64 { x * 2 }\n"
                              "pub fn quad(x: i64) -> i64 { twice(twice(x)) }\n")
            error = client.request_error("textDocument/rename", rename_params("twice", 0, "double"))
            assert "would not check" in error["message"], error
            helper.write_text("pub fn twice(x: i64) -> i64 { x * 2 }\n")
            # Refused: not a name, a name already in the document, the
            # standard library's `len`.
            error = client.request_error("textDocument/rename", rename_params("value", 0, "2x"))
            assert "is not a name" in error["message"], error
            error = client.request_error("textDocument/rename", rename_params("value", 0, "old"))
            assert "`old` is already used" in error["message"], error
            error = client.request_error("textDocument/rename", rename_params("len", src.index(b"old.len"), "size"))
            assert "standard library" in error["message"], error

            # Asynchronous diagnostics from these edits belong to a separate document.
            scratch = {"uri": uri(directory / "unfinished.jh")}
            scratch_version = 1
            client.notify("textDocument/didOpen", {"textDocument": {
                **scratch, "languageId": "jihoo", "version": scratch_version, "text": fixed}})

            def edit_scratch(text):
                nonlocal scratch_version
                scratch_version += 1
                client.notify("textDocument/didChange", {"textDocument": {**scratch, "version": scratch_version},
                                                         "contentChanges": [{"text": text}]})

            # Completion, at the end of an unfinished line.
            assert client.capabilities["completionProvider"]["triggerCharacters"] == ["."]

            def completion_items(typed, source, suffix=""):
                text = source.replace("    println(", "    let w = " + typed + suffix + "\n    println(")
                edit_scratch(text)
                offset = text.encode().index(b"let w = ") + 8 + len(typed.encode())
                return client.request("textDocument/completion", {
                    "textDocument": scratch, "position": position(text, offset, utf8)})

            def complete(typed, source=fixed):
                return {c["label"]: c for c in completion_items(typed, source)}
            # A local's type's public fields and methods, trait methods too.
            found = complete("old.")
            assert {"push", "len", "clone", "iter"} <= set(found) and "cap" not in found, sorted(found)
            assert found["push"]["kind"] == 2 and "fn push(" in found["push"]["detail"], found["push"]
            assert found["len"]["kind"] == 2, found["len"]
            assert sorted(complete("old.pu")) == ["push"]
            found = complete("p.")
            assert found["x"] == {"label": "x", "kind": 5, "detail": "x: i64"}, found
            assert found["clone"]["kind"] == 2, found
            native = (
                "fn lengths(a: [i64; 3], s: [u8], text: str, inout work: [i64; 3], raw: *[i64; 3]) {\n"
                "    let local = [1, 2, 3]\n"
                "    let borrowed = a\n"
                "    inout writable = &work\n"
                "    println(0)\n"
                "}\n"
            )
            length = {"label": "len", "kind": 5, "detail": "len: i64"}
            for receiver in ("a", "s", "text", "work", "local", "borrowed", "writable"):
                found = complete(receiver + ".le", native)
                assert found == {"len": length}, (receiver, found)
            assert complete("a.pt", native) == {}
            assert complete("raw.le", native) == {}
            native_overlap = (
                "impl str { fn len(self) -> i64 { 42 } }\n"
                "trait Length { fn len(self) -> i64 }\n"
                "impl Length for str { fn len(self) -> i64 { 7 } }\n"
                "fn examine(value: str) {\n    println(0)\n}\n"
            )
            struct_overlap = (
                "struct Measured {\n    len: bool\n}\n"
                "impl Measured { fn len(self) -> i64 { 42 } }\n"
                "fn examine(value: Measured) {\n    println(0)\n}\n"
            )
            for example, field in [(native_overlap, "len: i64"), (struct_overlap, "len: bool")]:
                found = completion_items("value.le", example)
                assert sorted((c["label"], c["kind"]) for c in found) == [("len", 2), ("len", 5)], found
                assert [c["detail"] for c in found if c["kind"] == 5] == [field], found
            (directory / "sequence_methods.jh").write_text(
                "impl [i64; 3] {\n"
                "    pub fn imported_array(self) -> i64 { 1 }\n"
                "    fn hidden_array(self) -> i64 { 2 }\n"
                "    fn chunks(self) -> i64 { 3 }\n"
                "}\n"
                "impl [i64] {\n"
                "    pub fn imported_slice(self) -> i64 { 4 }\n"
                "    fn hidden_slice(self) -> i64 { 5 }\n"
                "}\n"
            )
            sequences = (
                "import std.iter\nimport sequence_methods\n"
                "impl [i64; 3] {\n"
                "    fn total(self) -> i64 { self[0] + self[1] + self[2] }\n"
                "    fn len(self) -> i64 { 42 }\n"
                "    fn windows(self) -> i64 { 6 }\n"
                "    fn associated() -> i64 { 7 }\n"
                "}\n"
                "impl [i64; 2] { fn short_only(self) -> i64 { 8 } }\n"
                "impl [u8; 3] { fn bytes_only(self) -> i64 { 9 } }\n"
                "impl(T: Eq, comptime N: i64) [T; N] { fn bounded(self) -> i64 { 10 } }\n"
                "impl ref [i64; 3] { fn ref_only(self) -> i64 { 11 } }\n"
                "struct NoEq { value: i64 }\n"
                "impl [i64; 4] { fn deref(self) -> NoEq { NoEq { value: self[0] } } }\n"
                "fn examine(param: [i64; 3], explicit: ref [i64; 3]) {\n"
                "    let xs = [4, 5, 6]\n"
                "    let xs_ref = xs\n"
                "    let ys = [4, 5]\n"
                "    let bytes = [4 as u8, 5, 6]\n"
                "    let no_eq = [NoEq { value: 1 }]\n"
                "    let redirected = [4, 5, 6, 7]\n"
                "    let slice = xs[..]\n"
                "    println(0)\n"
                "}\n"
            )
            array_items = completion_items("xs.", sequences)
            assert sorted(c["kind"] for c in array_items if c["label"] == "len") == [2, 5], array_items
            methods = {c["label"]: c["detail"] for c in array_items if c["kind"] == 2}
            assert {"total", "iter", "windows", "bounded", "contains", "imported_array",
                    "imported_slice"} <= methods.keys(), methods
            assert not {"short_only", "bytes_only", "associated", "hidden_array", "hidden_slice",
                        "chunks"} & methods.keys(), methods
            assert methods["windows"] == "fn windows(self) -> i64", methods
            assert methods["total"] == "fn total(self) -> i64", methods
            assert complete("xs_ref.to", sequences)["total"]["kind"] == 2
            param_members = complete("param.", sequences)
            assert "total" in param_members and "ref_only" not in param_members, param_members
            assert complete("explicit.re", sequences)["ref_only"]["kind"] == 2
            ys = complete("ys.", sequences)
            assert {"short_only", "bounded", "chunks"} <= ys.keys() and "total" not in ys, ys
            bytes_members = complete("bytes.", sequences)
            assert {"bytes_only", "bounded"} <= bytes_members.keys() and "total" not in bytes_members, bytes_members
            no_eq = complete("no_eq.", sequences)
            assert "iter" in no_eq and not {"bounded", "contains"} & no_eq.keys(), no_eq
            redirected = complete("redirected.", sequences)
            assert "deref" in redirected and not {"iter", "windows"} & redirected.keys(), redirected
            slice_members = complete("slice.", sequences)
            assert {"imported_slice", "windows", "chunks", "contains"} <= slice_members.keys(), slice_members
            assert not {"total", "bounded", "imported_array", "hidden_slice"} & slice_members.keys(), slice_members
            assert slice_members["windows"]["detail"] == "pub fn windows(self, n: i64) -> Windows(T)", slice_members
            (directory / "completion_nominal.jh").write_text(
                "pub struct Parcel(T: type) {\n    pub value: T\n    hidden: bool\n}\n"
                "impl(T: type) Parcel(T) {\n"
                "    pub fn make(sink value: T) -> Parcel(T) { Parcel(T) { value: value, hidden: false } }\n"
                "    pub fn value(self) -> bool { self.hidden }\n"
                "    fn internal(self) -> bool { self.hidden }\n"
                "}\n"
                "impl Parcel(i64) { pub fn numeric(self) -> i64 { self.value } }\n"
                "pub enum Mode(T: type) { Active(T), Idle }\n"
                "impl Mode(i64) {\n"
                "    pub fn read(self) -> i64 { 2 }\n"
                "    pub fn from_int(x: i64) -> Mode(i64) { Mode(i64).Active(x) }\n"
                "    fn hidden_factory() -> Mode(i64) { Mode(i64).Idle }\n"
                "}\n"
                "impl Mode(bool) { pub fn from_bool(x: bool) -> Mode(bool) { Mode(bool).Active(x) } }\n"
                "pub type IntegerMode = Mode(i64)\n"
                "pub const REMOTE = [3, 4]\n"
                "pub enum QualifiedOnly { Remote }\n"
                "enum HiddenMode { Secret }\n"
            )
            nominal = (
                "import std.sort\nimport completion_nominal as decls\n"
                "struct Plain { value: i64 }\n"
                "impl Plain { fn score(self) -> i64 { self.value } }\n"
                "const GREETING: str = \"가😀\"\n"
                "const TABLE = [1, 3, 5]\n"
                "const SAMPLE = Plain { value: 8 }\n"
                "static STORED: [i64; 2] = [1, 2]\n"
                "struct Parcel(T: type) { wrong_field: T }\n"
                "impl(T: type) Parcel(T) { fn wrong_method(self) -> i64 { 8 } }\n"
                "enum Mode { Wrong }\n"
                "impl Mode { fn wrong() -> Mode { Mode.Wrong } }\n"
                "type LocalMode = Mode\n"
                "trait Summary { fn report(self) -> i64 { 99 } }\n"
                "impl(T: Eq) Summary for decls.Parcel(T) {}\n"
                "fn examine(borrowed: ref decls.Parcel(i64)) {\n"
                "    var plain = Vec(Plain).new()\n"
                "    var ints = Vec(i64).new()\n"
                "    let parcel = decls.Parcel(Plain).make(Plain { value: 1 })\n"
                "    let numeric_mode = decls.Mode(i64).Active(1)\n"
                "    let other_mode = decls.Mode(bool).Active(true)\n"
                "    println(0)\n"
                "}\n"
            )
            plain_methods = complete("plain.", nominal)
            assert {"len", "push"} <= plain_methods.keys(), plain_methods
            assert not {"contains", "sort"} & plain_methods.keys(), plain_methods
            int_methods = complete("ints.", nominal)
            assert all(int_methods.get(name, {}).get("kind") == 2 for name in ("contains", "sort")), int_methods
            borrowed_items = completion_items("borrowed.", nominal)
            assert sorted(c["kind"] for c in borrowed_items if c["label"] == "value") == [2, 5], borrowed_items
            assert any(c["label"] == "value" and c.get("detail") == "pub value: T" for c in borrowed_items), borrowed_items
            matching_items = completion_items("borrowed.va", nominal)
            assert matching_items == [c for c in borrowed_items if c["label"] == "value"], matching_items
            borrowed_names = {c["label"] for c in borrowed_items}
            assert {"numeric", "report"} <= borrowed_names, borrowed_items
            assert not {"hidden", "internal", "make", "wrong_field", "wrong_method"} & borrowed_names, borrowed_items
            assert not {"numeric", "report"} & complete("parcel.", nominal).keys()
            assert complete("numeric_mode.re", nominal)["read"]["detail"] == "pub fn read(self) -> i64"
            assert complete("other_mode.re", nominal) == {}
            assert complete("decls.Mode.Ac", nominal)["Active"]["kind"] == 20
            qualified = complete("decls.Mode.", nominal)
            assert {name: c["kind"] for name, c in qualified.items()} == {
                "Active": 20, "Idle": 20, "from_int": 3, "from_bool": 3}, qualified
            aliased = complete("decls.IntegerMode.", nominal)
            assert {name: c["kind"] for name, c in aliased.items()} == {
                "Active": 20, "Idle": 20, "from_int": 3}, aliased
            assert complete("decls.HiddenMode.", nominal) == {}
            for receiver in ("Mode", "LocalMode"):
                root_type = complete(receiver + ".", nominal)
                assert {name: c["kind"] for name, c in root_type.items()} == {
                    "Wrong": 20, "wrong": 3}, root_type
            for receiver in ("QualifiedOnly", "HiddenMode", "Unknown"):
                assert complete(receiver + ".", nominal) == {}
            for typed in ('println("가😀"); GREETING.le', "TABLE.le", "decls.REMOTE.le"):
                assert complete(typed, nominal) == {"len": length}
            assert complete("SAMPLE.sco", nominal) == {
                "score": {"label": "score", "kind": 2, "detail": "fn score(self) -> i64"}}
            shadowed = nominal.replace("    println(0)", "    let Mode = SAMPLE\n    let decls = GREETING\n    println(0)")
            assert complete("Mode.sco", shadowed) == complete("SAMPLE.sco", nominal)
            assert complete("Mode.wr", shadowed) == {}
            assert complete("decls.le", shadowed) == {"len": length}
            assert complete("STORED.le", nominal) == {}
            assert completion_items("unsafe { STORED.le", nominal, " }") == [length]
            incomplete_scope = "const SAME = 1\nconst SAME = 2\n" + nominal
            imported = complete("decls.RE", incomplete_scope)
            assert sorted(imported) == ["REMOTE"] and imported["REMOTE"]["kind"] == 21, imported
            assert complete("Unknown.", incomplete_scope) == {}
            compound = (
                "struct Leaf {\n    amount: i64\n}\n"
                "impl Leaf { fn score(self) -> i64 { self.amount } }\n"
                "struct Tree { leaf: Leaf }\n"
                "fn make() -> Leaf { Leaf { amount: 9 } }\n"
                "fn main() {\n"
                "    let tree = Tree { leaf: make() }\n"
                "    let leaf = Vec(i64).new()\n"
                "    let leaves = [make(), make()]\n"
                "    let text = \"abc\"\n"
                "    println(0)\n"
                "}\n"
            )
            for typed, suffix in [
                ("tree.leaf.sco", ""), ("make().sco", ""), ("(make()).sco", ""),
                ("tree /* receiver */ . leaf .sco", ""), ("(tree.leaf.sco", ")"),
                ("make().sc", "ore()"), ("1 + make().sco", ""),
                ('println("가😀"); tree.leaf.sco', ""),
            ]:
                items = completion_items(typed, compound, suffix)
                assert items == [{"label": "score", "kind": 2, "detail": "fn score(self) -> i64"}], items
            assert complete("tree.leaf.pu", compound) == {}
            assert complete("unknown.leaf.pu", compound) == {}
            assert complete("leaves[0].am", compound) == {
                "amount": {"label": "amount", "kind": 5, "detail": "amount: i64"}}
            assert complete("leaves[..].le", compound) == {"len": length}
            assert complete("(text).le", compound) == {"len": length}
            generic_receivers = (
                "struct Leaf { amount: i64 }\n"
                "impl Leaf { fn score(self) -> i64 { self.amount } }\n"
                "struct Tree { leaf: Leaf }\n"
                "fn identity(comptime T: type, sink value: T) -> T { value }\n"
                "fn inspect(comptime T: type, sink value: T) {\n    println(0)\n}\n"
                "fn main() { inspect(Leaf { amount: 9 }); inspect(Tree { leaf: Leaf { amount: 3 } }) }\n"
            )
            items = completion_items("identity(value).", generic_receivers)
            assert sum(c["label"] == "score" and c["kind"] == 2 for c in items) == 1, items
            assert sum(c["label"] == "leaf" and c["kind"] == 5 for c in items) == 1, items
            (directory / "completion_scalars.jh").write_text(
                "impl u8 {\n"
                "    pub fn visible_scalar(self) -> bool { true }\n"
                "    fn hidden_scalar(self) -> bool { false }\n"
                "}\n"
            )
            scalars = (
                "import std.float\nimport completion_scalars\n"
                "struct Measure { value: f32 }\n"
                "trait ScalarTrait { fn trait_mark(self) -> bool { true } }\n"
                "impl ScalarTrait for bool {}\n"
                "impl bool { fn mark(self) -> bool { !self }; fn create() -> bool { false } }\n"
                "impl i64 { fn count_mark(self) -> i64 { self + 1 } }\n"
                "fn letter() -> u8 { 'A' }\n"
                "fn borrowed(a: [u8]) -> ref u8 { a[0] }\n"
                "fn mutable(inout a: u8) -> inout u8 { a }\n"
                "fn f32value() -> f32 { 1.0 }\n"
                "fn truth() -> bool { true }\n"
                "fn main() {\n    var byte = 'A'\n    let bytes = ['A', 'B']\n"
                "    let sample = Measure { value: 1.0 }\n"
                "    println(0)\n}\n"
            )
            for receiver in ('print("가😀"); letter()', "bytes[0]", "borrowed(bytes)", "mutable(&byte)"):
                items = completion_items(receiver + ".to_ascii_l", scalars)
                assert items == [{"label": "to_ascii_lowercase", "kind": 2,
                                  "detail": "pub fn to_ascii_lowercase(self) -> u8"}], items
            for query, name, result in [
                (r"'\u{41}'.is_ascii_alphabeti", "is_ascii_alphabetic", "bool"),
                ("f32value().to_b", "to_bits", "u32"), ("sample.value.to_b", "to_bits", "u32"),
                ("truth().mar", "mark", "bool"), ("truth().trait_ma", "trait_mark", "bool"),
                ("(2 as i64).count_ma", "count_mark", "i64"),
                ("letter().visible_s", "visible_scalar", "bool"),
            ]:
                found = complete(query, scalars)
                assert set(found) == {name} and found[name]["kind"] == 2, found
                assert found[name]["detail"].endswith("-> " + result), found
            for query in ("letter().hidden_s", "letter().trait_ma", "(2 as i64).to_ascii_l",
                          "f32value().from_b", "truth().cre"):
                assert complete(query, scalars) == {}, query
            assert complete("bool.cre", scalars)["create"]["kind"] == 3
            tuples = (
                "import std.utf8\n"
                "type Pair = (u8, i64)\n"
                "type NumericPair = (i64, i64)\n"
                "impl NumericPair { fn pair_mark(self) -> i64 { 3 } }\n"
                "trait Mark { fn flagged(self) -> i64 { 4 } }\n"
                "impl Mark for (i64, i64) {}\n"
                "fn sample() -> Pair { ('A', 42) }\n"
                "fn borrowed(value: Pair) -> ref Pair { value }\n"
                "fn main() {\n"
                "    let pair = sample()\n"
                "    let nested = ((true, 'b'), pair)\n"
                "    let wide = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)\n"
                '    let text = "가😀"\n'
                "    println(0)\n}\n"
            )

            def tuple_fields(typed, source=tuples, suffix=""):
                found = completion_items(typed, source, suffix)
                return [(item["label"], item["detail"]) for item in found if item["kind"] == 5]

            expected_pair = [("0", "0: u8"), ("1", "1: i64")]
            for receiver in ("pair", "sample()", "borrowed(pair)", "nested.1"):
                assert tuple_fields(receiver + ".") == expected_pair, receiver
            assert tuple_fields("nested.0.") == [("0", "0: bool"), ("1", "1: u8")]
            assert tuple_fields("utf8.decode(text, 0).unwrap().") == [("0", "0: u32"), ("1", "1: i64")]
            assert tuple_fields("sample().", tuples.removesuffix("}\n")) == expected_pair
            assert tuple_fields("wide.1") == [("1", "1: i64"), ("10", "10: i64"), ("11", "11: i64")]
            numeric = complete("(1, 2).", tuples)
            assert {name: numeric.get(name, {}).get("kind") for name in
                    ("0", "1", "pair_mark", "flagged", "to_string")} == {
                        "0": 5, "1": 5, "pair_mark": 2, "flagged": 2, "to_string": 2}, numeric
            assert not {"pair_mark", "flagged"} & complete("sample().", tuples).keys()
            numbers = '("가😀", wide.1'
            suffix = "0)"
            edited = tuples.replace("    println(", "    let w = " + numbers + suffix + "\n    println(")
            lo = edited.encode().index(numbers.encode()) + len(numbers.encode()) - 1
            span = {"start": position(edited, lo, utf8), "end": position(edited, lo + 2, utf8)}
            items = completion_items(numbers, tuples, suffix)
            assert [c["label"] for c in items] == ["1", "10", "11"], items
            assert all(c["textEdit"] == {"range": span, "newText": c["label"]} for c in items), items
            for query in ("wide.12", "pair.01", "pair.0.1", "(4).1", "(1.5).1", "().0", "unknown.0"):
                assert complete(query, tuples) == {}, query
            assert complete("sample().0.to_ascii_l", tuples)["to_ascii_lowercase"]["kind"] == 2
            # A module's items; a type's functions, not its methods.
            assert sorted(complete("helper.")) == ["twice"]
            found = complete("Vec.")
            assert "new" in found and "push" not in found, sorted(found)
            assert {c["label"] for c in completion_items("Option.", fixed) if c["kind"] == 20} == {"None", "Some"}
            # Locals, items, the prelude's and keywords.
            assert sorted(complete("val")) == ["value"]
            assert complete("val")["value"]["kind"] == 6
            assert sorted(complete("Poi")) == ["Point"]
            assert "println" in complete("pri")
            assert complete("ret")["return"]["kind"] == 14
            completion_recovery(client, directory, utf8)
            # Signature help inside an unfinished call.
            assert client.capabilities["signatureHelpProvider"]["triggerCharacters"] == ["(", ","]

            def signature(typed, suffix="", tail="", declarations=""):
                label = "fn label(a: str, b: i64, c: i64) -> i64 { b + c }\n"
                text = fixed.replace("fn main()", label + declarations + "\nfn main()")
                text = text.replace("    println(", "    let w = " + typed + suffix + "\n    println(") + tail
                edit_scratch(text)
                offset = text.encode().index(b"let w = ") + 8 + len(typed.encode())
                return client.request("textDocument/signatureHelp", {
                    "textDocument": scratch, "position": position(text, offset, utf8)})
            found = signature("helper.twice(")
            assert found["signatures"][0]["label"] == "pub fn twice(x: i64) -> i64", found
            assert found["signatures"][0]["parameters"] == [{"label": "x: i64"}], found
            assert found["activeParameter"] == 0, found
            # A method's receiver is not a parameter; the second argument.
            found = signature("old.insert(0, ")
            assert [p["label"] for p in found["signatures"][0]["parameters"]] == ["i: i64", "sink x: T"], found
            assert found["activeParameter"] == 1, found
            # A generic's type parameter is inferred, not written.
            found = signature("mem.replace(&v, ")
            labels = [p["label"] for p in found["signatures"][0]["parameters"]]
            assert len(labels) == 2 and labels[0].startswith("inout"), found
            label_signature = "fn label(a: str, b: i64, c: i64) -> i64"
            for typed, active in [
                ('label("가😀,rice"', 0),
                ('label("가😀,rice",', 1),
                ('label("a)b", ', 1),
                (r'label("escaped \" and \\; (", ', 1),
                ('label("a;b";', 1),
                ("label(\"a\", ')' as i64,", 2),
                ('label("a" /* ; ( /* ], */ ) */ ,', 1),
                ('label /* other("(", ; */ ("a",', 1),
                ('label("a", // ) ; ,\n        ', 1),
                ('label("a"\n        1 +\n        2,', 2),
                ('label("a", [1, 2][0]', 1),
                ('label("unfinished,);', 0),
                ('label("unfinished\\', 0),
                ('label("a", /* unfinished ; ) ,', 1),
            ]:
                found = signature(typed)
                assert found and found["signatures"][0]["label"] == label_signature, (typed, found)
                assert found["activeParameter"] == active, (typed, found)
            for typed, suffix, active in [
                ('label("a"  ', '\n        2\n        3)', 0),
                ('label("a"\n    ', '    2\n        3)', 1),
                ('label("a"\n    ', '', 1),
                ('label("a" // separator\n    ', '', 1),
                ('label("a", 1 +\n    ', '    2, 3)', 1),
                ('label("a", 1 +\n    ', '', 1),
                ('label("a", 1 + /* continuation\n    ', ' */ 2, 3)', 1),
                ('label("a", [1] /* continuation\n    ', ' */ .len, 3)', 1),
            ]:
                found = signature(typed, suffix)
                assert found and found["activeParameter"] == active, (typed, suffix, found)
            found = signature('label("a", helper.twice(')
            assert found and found["signatures"][0]["label"] == "pub fn twice(x: i64) -> i64", found
            found = signature('helper.twice(label("a,b", ', "2, 3))")
            assert found and found["signatures"][0]["label"] == label_signature, found
            assert found["activeParameter"] == 1, found
            found = signature('label("a,)', 'b", 2, 3)')
            assert found and found["signatures"][0]["label"] == label_signature, found
            assert found["activeParameter"] == 0, found
            found = signature('label("a", ', tail='\n"unfinished')
            assert found and found["signatures"][0]["label"] == label_signature, found
            assert found["activeParameter"] == 1, found
            methods = (
                "struct Three {}\nstruct One {}\n"
                "impl Three { fn offer(self, a: i64, b: i64, c: i64) {} }\n"
                "impl One { fn offer(self, a: i64) {} }\n"
            )
            found = signature("missing_receiver.offer(1, 2,", declarations=methods)
            assert [len(s["parameters"]) for s in found["signatures"]] == [3, 1], found
            assert (found["activeSignature"], found["activeParameter"]) == (0, 2), found
            found = signature("Three {}.offer(1, ", "2, 3)", declarations=methods)
            assert [len(s["parameters"]) for s in found["signatures"]] == [3], found
            assert found["activeParameter"] == 1, found
            assert signature("1 + 2") is None
            # Unparsable text has no outline.
            edit_scratch("fn main( {\n")
            assert client.request("textDocument/documentSymbol", {"textDocument": scratch}) is None
            client.notify("textDocument/didClose", {"textDocument": scratch})

            # Inlay hints: the inferred types of `let`s and `var`s written
            # without one, after their names.
            assert client.capabilities["inlayHintProvider"] is True

            def inlay_hints(start, end):
                hints = client.request("textDocument/inlayHint", {
                    "textDocument": {"uri": uri(main_file)},
                    "range": {"start": {"line": start[0], "character": start[1]},
                              "end": {"line": end[0], "character": end[1]}}})
                return [(h["position"]["line"], h["position"]["character"], h["label"]) for h in hints]

            def after(name):
                name = name.encode()
                pos = position(fixed, src.index(name) + len(name), utf8)
                return (pos["line"], pos["character"])

            after_s, after_value, after_v = after("let s"), after("let value"), after("var v")
            string_hint = after_s + (": str",)
            value_hint = after_value + (": i64",)
            vector_hint = after_v + (": Vec(String)",)
            point_hint = after("let p") + (": Point",)
            shown = inlay_hints((0, 0), (100, 0))
            assert sorted(shown) == sorted([string_hint, value_hint, vector_hint, point_hint,
                                            after("let old") + (": Vec(String)",),
                                            after("let bag") + (": Bag",)]), shown
            # The multibyte string precedes the second hint on the same line.
            line, column = after_value
            assert inlay_hints(after_s, after_value) == [string_hint]
            assert inlay_hints(after_value, (line, column + 1)) == [value_hint]
            assert inlay_hints(after_value, after_value) == []
            # The range can end on the next line, including at a hint there.
            line, column = after_v
            assert inlay_hints(after_value, (line, 0)) == [value_hint]
            assert inlay_hints(after_value, after_v) == [value_hint]
            assert inlay_hints(after_value, (line, column + 1)) == [value_hint, vector_hint]
            line = point_hint[0]
            assert inlay_hints((line, 0), (line, 99)) == [point_hint]
            # Highlights: a name's occurrences in the document.
            assert client.capabilities["documentHighlightProvider"] is True
            found = client.request("textDocument/documentHighlight", {
                "textDocument": {"uri": uri(main_file)},
                "position": position(fixed, src.index(b"value") + 1, utf8)})
            starts = sorted((h["range"]["start"]["line"], h["range"]["start"]["character"]) for h in found)
            assert starts == sorted(r[1:] for r in uses + [at(declared)]), found
            # A quick fix: `let` to `var` for a binding that is changed.
            assert client.capabilities["codeActionProvider"] is True
            changed = "fn main() {\n    let total: i64 = 1\n    total += 2\n    println(total)\n}\n"
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 110},
                                                     "contentChanges": [{"text": changed}]})
            diagnostics = client.diagnostics(uri(main_file))
            assert diagnostics and "declare it with `var`" in diagnostics[0]["message"], diagnostics
            actions = client.request("textDocument/codeAction", {
                "textDocument": {"uri": uri(main_file)}, "range": diagnostics[0]["range"],
                "context": {"diagnostics": diagnostics}})
            assert len(actions) == 1 and actions[0]["kind"] == "quickfix", actions
            assert actions[0]["title"] == "Declare `total` with `var`", actions
            assert actions[0]["edit"]["changes"][uri(main_file)] == [{
                "range": {"start": {"line": 1, "character": 4}, "end": {"line": 1, "character": 7}},
                "newText": "var"}], actions
            # Other diagnostics have none.
            assert client.request("textDocument/codeAction", {
                "textDocument": {"uri": uri(main_file)}, "range": diagnostics[0]["range"],
                "context": {"diagnostics": [{"range": diagnostics[0]["range"], "message": "other"}]}}) == []
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 111},
                                                     "contentChanges": [{"text": fixed}]})
            assert client.diagnostics(uri(main_file)) == []
            # The comment above a declaration comes with it.
            assert "Puts v in the place" in hover("replace"), hover("replace")
            assert client.request("textDocument/hover", {
                "textDocument": {"uri": uri(main_file)},
                "position": {"line": 2, "character": 0}}) is None

            # A burst of edits that arrive together is checked once, with the last text.
            burst = b""
            for version in range(3, 8):
                text = fixed.replace("fn main() {", "fn main() {\n    let e%d = nope%d" % (version, version))
                body = json.dumps({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                    "textDocument": {"uri": uri(main_file), "version": version},
                    "contentChanges": [{"text": text}]}}).encode()
                burst += b"Content-Length: %d\r\n\r\n" % len(body) + body
            client.process.stdin.write(burst)
            client.process.stdin.flush()
            diagnostics = client.diagnostics(uri(main_file))
            assert [d["message"] for d in diagnostics] == ["unknown name `nope7`"], diagnostics

            # Formatting is one edit of the whole document.
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 9},
                                                     "contentChanges": [{"text": "fn main() {\n  let x=1\n}\n"}]})
            edits = client.request("textDocument/formatting", {"textDocument": {"uri": uri(main_file)},
                                                               "options": {"tabSize": 4, "insertSpaces": True}})
            assert edits == [{"range": {"start": {"line": 0, "character": 0},
                                        "end": {"line": 3, "character": 0}},
                              "newText": "fn main() {\n    let x = 1\n}\n"}], edits

            assert client.diagnostics(uri(main_file)) == []

            # An error inside a generic instance is shown at the use in the document.
            generic = (ROOT / "tests/fail/threads_instance_note.jh").read_text()
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(main_file), "version": 10},
                                                     "contentChanges": [{"text": generic}]})
            diagnostics = client.diagnostics(uri(main_file))
            assert len(diagnostics) == 1, diagnostics
            diagnostic = diagnostics[0]
            assert diagnostic["range"]["start"] == {"line": 8, "character": 4}, diagnostic
            assert "each_mut" in diagnostic["message"], diagnostic
            related = diagnostic["relatedInformation"]
            assert related[0]["location"]["uri"] == uri(ROOT / "lib/std/thread.jh"), related
            assert "in the instance" in related[1]["message"], related

            error = client.request_error("textDocument/semanticTokens/full", {
                "textDocument": {"uri": uri(main_file)}, "position": {"line": 0, "character": 0}})
            assert error["code"] == -32601, error

            # A long check runs aside: a request sent while the compiler's
            # own main.jh is checked is answered before its diagnostics.
            big = ROOT / "compiler/main.jh"
            client.notify("textDocument/didOpen", {"textDocument": {
                "uri": uri(big), "languageId": "jihoo", "version": 1, "text": big.read_text()}})
            time.sleep(0.2)
            client.next_id += 1
            client.send({"jsonrpc": "2.0", "id": client.next_id, "method": "textDocument/formatting",
                         "params": {"textDocument": {"uri": uri(main_file)},
                                    "options": {"tabSize": 4, "insertSpaces": True}}})
            order = []
            while len(order) < 2:
                message = client.receive()
                if message.get("id") == client.next_id:
                    order.append("reply")
                elif (message.get("method") == "textDocument/publishDiagnostics"
                      and message["params"]["uri"] == uri(big)):
                    order.append("diagnostics")
                    assert message["params"]["diagnostics"] == [], message
                else:
                    client.notifications.append(message)
            assert order == ["reply", "diagnostics"], order
            # An edit during a check cancels it: the first diagnostics after
            # it are for the new text, not the stale result.
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(big), "version": 2},
                                                     "contentChanges": [{"text": big.read_text()}]})
            time.sleep(0.2)
            broken = big.read_text() + "\nfn broken() { nope }\n"
            client.notify("textDocument/didChange", {"textDocument": {"uri": uri(big), "version": 3},
                                                     "contentChanges": [{"text": broken}]})
            diagnostics = client.diagnostics(uri(big))
            assert [d["message"] for d in diagnostics] == ["unknown name `nope`"], diagnostics
            client.notify("textDocument/didClose", {"textDocument": {"uri": uri(big)}})
            assert client.diagnostics(uri(big)) == []

            # Closing clears what the document published.
            client.notify("textDocument/didClose", {"textDocument": {"uri": uri(main_file)}})
            assert client.diagnostics(uri(main_file)) == []
            client.close()

        reversible_symbols(compiler, directory)
        erasure_symbols(compiler, directory)
        adjoint_symbols(compiler, directory)
        effect_diagnostics(compiler, directory)
        cubical_diagnostics(compiler, directory)
        queued_diagnostics(compiler, directory)
        diagnostic_versions(compiler, directory)
        diagnostic_aliases(compiler, directory)
        length_quick_fixes(compiler, directory)
        imported_length_quick_fixes(compiler, directory)

        # Requests before initialization fail; exit without shutdown is status 1.
        process = subprocess.Popen([str(compiler), "lsp"], stdin=subprocess.PIPE,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "shutdown"}).encode()
        exit_body = json.dumps({"jsonrpc": "2.0", "method": "exit"}).encode()
        output, errors = process.communicate(
            b"Content-Length: %d\r\n\r\n%s" % (len(body), body) +
            b"Content-Length: %d\r\n\r\n%s" % (len(exit_body), exit_body), timeout=30)
        assert process.returncode == 1 and not errors, errors
        assert b'"code":-32002' in output, output

        result = subprocess.run([str(compiler), "lsp", "main.jh"], capture_output=True)
        assert result.returncode == 2 and b"lsp takes no files" in result.stderr

    print("Language server: diagnostics, definitions, hover, references, rename, completion, signatures, highlights, inlay hints, quick fixes, outline, formatting and lifecycle passed")


if __name__ == "__main__":
    main()
