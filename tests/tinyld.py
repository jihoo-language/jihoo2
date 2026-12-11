"""Exercise the in-process Linux linker using real ELF objects."""

import argparse
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


def run(command, *, env=None, status=0):
    result = subprocess.run(command, env=env, capture_output=True, check=False)
    assert result.returncode == status, (command, result)
    return result


def static(compile, directory, env):
    host = platform.machine()
    for machine, value in [("x86_64", 62), ("aarch64", 183)]:
        output = directory / ("freestanding-" + machine)
        compile("build", "-g", "--target", machine, "examples/freestanding.jh", "-o", output)
        header = output.read_bytes()[:64]
        assert header[:7] == b"\x7fELF\x02\x01\x01"
        assert int.from_bytes(header[16:18], "little") == 2
        assert int.from_bytes(header[18:20], "little") == value
        segments = run(["readelf", "-Wl", output]).stdout
        assert b"GNU_STACK" in segments and b"INTERP" not in segments
        assert b" RWE " not in segments
        lines = run(["readelf", "--debug-dump=decodedline", output]).stdout
        assert b"freestanding.jh" in lines
        if machine == host:
            assert run([output]).stdout == b"5050\n"
        elif machine == "aarch64" and (qemu := shutil.which("qemu-aarch64")):
            assert run([qemu, output]).stdout == b"5050\n"

    source = directory / "main.jh"
    source.write_text(
        "#![freestanding]\n"
        "extern fn update() -> i32\n"
        "export fn increment() -> i32 { 3 }\n"
        "fn main() -> i32 { unsafe { update() + update() - 9 } }\n"
    )
    c_file = directory / "helper.c"
    c_file.write_text(
        "int counter;\n"
        "extern int increment(void);\n"
        "int update(void) { counter += increment(); return counter; }\n"
    )
    obj = directory / "helper.o"
    cc = env.get("JIHOO_CC", "cc")
    run([cc, "-ffreestanding", "-fPIC", "-fcommon", "-c", c_file, "-o", obj])
    exe = directory / "combined"
    compile("build", source, obj, "-o", exe)
    run([exe])
    data = exe.read_bytes()

    bad = directory / "bad.o"
    bad.write_bytes(b"\x7fELF")
    result = compile("build", source, bad, "-o", exe, status=1)
    assert b"ELF64" in result.stderr
    assert exe.read_bytes() == data

    result = compile("build", source, "-o", exe, status=1)
    assert b"undefined symbol update" in result.stderr
    assert exe.read_bytes() == data


def native(compile, directory, env):
    hello = directory / "hello"
    compile("build", "examples/hello.jh", "-o", hello)
    assert run([hello]).stdout == b"Hello, jihoo!\n"
    assert b"INTERP" in run(["readelf", "-Wl", hello]).stdout
    assert b"libc.so.6" in run(["readelf", "-Wd", hello]).stdout

    cc = env.get("JIHOO_CC", "cc")
    library = directory / "library.c"
    library.write_text(
        "extern int jihoo_callback(void);\n"
        "int shared_number = 3;\n"
        "int shared_call(void) { return jihoo_callback() + shared_number; }\n"
    )
    dso = directory / "libfixture.so"
    run([cc, "-fPIC", "-shared", "-Wl,-soname,libfixture.so", library, "-o", dso])
    helper = directory / "c_native.c"
    helper.write_text(
        "extern int shared_number;\n"
        "extern int shared_call(void);\n"
        "static int total;\n"
        "__attribute__((constructor(150))) static void second(void) { total *= 2; }\n"
        "__attribute__((constructor(110))) static void first(void) { total = 5; }\n"
        "static int (*volatile callback)(void) = shared_call;\n"
        "int calculate(void) { return total + callback() + shared_number; }\n"
    )
    source = directory / "native.jh"
    source.write_text(
        "extern fn calculate() -> i32\n"
        "export fn jihoo_callback() -> i32 { 7 }\n"
        "fn main() -> i32 { unsafe { calculate() - 23 } }\n"
    )
    exe = directory / "lib-program"
    compile("build", source, helper, "-L" + str(directory), "-lfixture", "-o", exe)
    assert b"libfixture.so" in run(["readelf", "-Wd", exe]).stdout
    relocs = run(["readelf", "-Wr", exe]).stdout
    assert b"shared_number" in relocs and b"shared_call" in relocs
    run([exe])


def test(compiler, directory):
    env = {
        **os.environ,
        "JIHOO_BACKEND": "tinyasm",
        "JIHOO_LINKER": "tinyasm",
        "JIHOO_LLVM": "/no-libllvm.so",
        "JIHOO_LD": "/no-external-linker",
    }

    def compile(*args, status=0):
        return run([compiler, *args], env=env, status=status)

    static(compile, directory, env)
    native(compile, directory, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="jihoo-tinyld-") as work:
        test(args.compiler, Path(work))


if __name__ == "__main__":
    main()
