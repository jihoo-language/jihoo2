#!/usr/bin/env python3
"""Check affected-case selection against the real module loader in a small checkout."""

import argparse
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
DRIVER = """
import affected
import std.env

fn main() -> i32 {
    let args = env.args()
    if args[1] == "record" {
        match affected.record() {
            Ok(_) => return 0
            Err(e) => { eprintln(e); return 1 }
        }
    }
    match affected.select(args.as_slice()[3..], args[1] == "all", args[2]) {
        Ok(paths) => for path in paths { println(path) }
        Err(e) => { eprintln(e); return 1 }
    }
    0
}
"""


def check(compiler, work):
    def write(name, source=""):
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        return path

    def run(*names, mode="auto", context="local", error=None):
        result = subprocess.run([driver, mode, context, *names], cwd=work, env=settings,
                                capture_output=True, text=True, timeout=10)
        if error is not None:
            assert result.returncode == 1 and error in result.stderr, result
        else:
            assert result.returncode == 0 and not result.stderr, result
        return result.stdout.splitlines()

    settings = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "JIHOO_THREADS": "1",
                "JIHOO_PATH": str(ROOT / "lib")}
    driver = work / "select"
    subprocess.run([compiler, "build", "-I", ROOT / "scripts", write("select.jh", DRIVER),
                    "-o", driver], cwd=ROOT, env=settings, check=True, timeout=60)
    settings["JIHOO_PATH"] = str(work / "lib")
    state = work / "out/.dev"
    state.mkdir(mode=0o700, parents=True)
    local = work / "out/dev-jihoo"
    shutil.copy(compiler, local)
    for module in ("prelude", "derive", "env"):
        write(f"lib/std/{module}.jh")
    main = "tests/run/one.jh"
    test = "tests/test/one.jh"
    negative = "tests/fail/negative.jh"
    linked = "tests/run/ffi.jh"
    sample = "examples/with space.jh"
    library = "lib/pkg/tests.jh"
    cases = [linked, main, test, negative, sample, library]
    write(main, "import pkg.x\nfn main() {}\n")
    source = write("lib/pkg/x.jh", "pub const X = 1\n")
    write(negative, "import pkg.bad\n")
    broken = write("lib/pkg/bad.jh", "fn (")
    for path in (test, library):
        write(path, "#[test]\nfn example() {}\n")
    write(sample, "// input: examples/cubical/first.jhp\n"
                  "// input: examples/cubical/second.jhp\nfn main() {}\n")
    write("examples/cubical/first.jhp", "check true : Bool;\n")
    proof = write("examples/cubical/second.jhp", "eval false;\n")
    write(linked, "// link: tests/ffi/native.c\nfn main() {}\n")
    write("tests/ffi/native.c", '#include "header.h"\n')
    header = write("tests/ffi/header.h")

    assert run("one", "one.jh", main, sample) == [main, test, sample]
    for path in ("./" + main, "tests/run/../run/one.jh", "lib/pkg/x.jh", "missing"):
        run(path, error=path)
    package = work / "lib/duplicate"
    package.symlink_to("pkg")
    run("lib/duplicate/tests.jh", error="duplicate")
    package.unlink()
    alias = work / "tests/run/alias.jh"
    alias.symlink_to("one.jh")
    run("tests/run/alias.jh", error="alias.jh")
    run(error="alias.jh")
    alias.unlink()
    os.mkfifo(alias)
    run(error="alias.jh")
    alias.unlink()

    # A list or failed run does not publish the candidate baseline.
    assert run() == run() == cases
    run(mode="record")
    # A warm selection should not start the compiler at all.
    local.chmod(0o600)
    assert run() == []
    local.chmod(0o700)
    assert run(mode="all") == run(context="new toolchain") == cases
    assert run() == []
    previous = source.stat()
    source.write_text("pub const X = 2\n")
    os.utime(source, ns=(previous.st_atime_ns, previous.st_mtime_ns))
    assert run() == [main]
    broken.write_text("fn {")
    run(mode="record", error="changed")
    assert run() == [main, negative]
    run(mode="record")

    # Adding a preferred variant can change resolution without editing
    # any previous dependency. Deleting it must undo the change.
    shadow = write(f"tests/run/pkg/x.{platform.machine()}.native.jh")
    assert run() == [main]
    run(mode="record")
    source.write_text("pub const X = 3\n")
    assert run() == []
    run(mode="record")
    shadow.unlink()
    assert run() == [main]
    run(mode="record")
    header.write_text("// updated header\n")
    assert run() == [linked]
    run(mode="record")
    proof.write_text("eval true;\n")
    assert run() == [sample]
    run(mode="record")
    extra = "tests/run/new.jh"
    write(extra)
    assert run() == [extra]
    run(mode="record")
    assert run() == []
    (state / "affected-v1").write_bytes(b"damaged")
    assert sorted(run()) == sorted([*cases, extra])
    run(mode="record")
    # A C file outside tests/ffi can pull in headers outside the inventory.
    write(linked, "// link: tests/run/native.c\nfn main() {}\n")
    write("tests/run/native.c", '#include "../../api.h"\n')
    write("api.h")
    assert run() == [linked]
    run(mode="record")
    assert run() == [linked]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / "out/jihoo")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="jihoo-affected-") as work:
        check(args.compiler.resolve(), Path(work).resolve())
    print("Affected-case selection checks passed")
