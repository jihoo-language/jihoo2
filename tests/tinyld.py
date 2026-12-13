"""Exercise the in-process Linux and kaguyaOS linkers using real ELF objects."""

import argparse
import os
from pathlib import Path
import platform
import shutil
import struct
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

    # Stripped startup fragments can have allocatable sections but no symbols.
    fragment = directory / "fragment.s"
    fragment.write_text('.section .rodata\n.ascii "stripped startup fragment"\n')
    stripped = fragment.with_suffix(".o")
    run([cc, "-c", fragment, "-o", stripped])
    run(["objcopy", "--strip-all", stripped])
    assert b".symtab" not in run(["readelf", "-WS", stripped]).stdout
    with_fragment = directory / "with-fragment"
    compile("build", source, obj, stripped, "-o", with_fragment)
    assert b"stripped startup fragment" in with_fragment.read_bytes()
    run([with_fragment])

    # Relocations still require a symbol table. Hide the helper's SHT_SYMTAB.
    broken = bytearray(obj.read_bytes())
    start = int.from_bytes(broken[40:48], "little")
    count = int.from_bytes(broken[60:62], "little")
    for section in range(start, start + count * 64, 64):
        if int.from_bytes(broken[section + 4:section + 8], "little") == 2:
            broken[section + 4:section + 8] = bytes(4)
    missing = directory / "missing-symtab.o"
    missing.write_bytes(broken)
    result = compile("build", source, missing, "-o", exe, status=1)
    assert b"no symbol table" in result.stderr
    assert exe.read_bytes() == data

    # The helper comes before the member that needs it. An unused member
    # contains an unresolved symbol and would make the link fail if loaded.
    archive = directory / "libupdates.a"
    members = []
    for name, code in [
        ("dependency_with_a_long_archive_member_name",
         "int step(void) { return 3; }\n"),
        ("update", "extern int step(void); int update(void) { return step() + 1; }\n"),
        ("unused", "extern int missing(void); int unused(void) { return missing(); }\n"),
    ]:
        c_path = directory / (name + ".c")
        c_path.write_text(code)
        object_path = c_path.with_suffix(".o")
        run([cc, "-ffreestanding", "-fPIC", "-c", c_path, "-o", object_path])
        members.append(object_path)
    run(["ar", "rcs", archive, *members])
    archive_source = directory / "archive.jh"
    archive_source.write_text(
        "#![freestanding]\n"
        "extern fn update() -> i32\n"
        "fn main() -> i32 { unsafe { update() - 4 } }\n"
    )
    linked_archive = directory / "archives"
    compile("build", archive_source, "-L" + str(directory), "-lupdates", "-o", linked_archive)
    run([linked_archive])
    symbols = run(["readelf", "-Ws", linked_archive]).stdout
    assert b" step" in symbols and b" unused" not in symbols

    bad = directory / "bad.o"
    bad.write_bytes(b"\x7fELF")
    result = compile("build", source, bad, "-o", exe, status=1)
    assert b"ELF64" in result.stderr
    assert exe.read_bytes() == data

    result = compile("build", source, "-o", exe, status=1)
    assert b"undefined symbol update" in result.stderr
    assert exe.read_bytes() == data


def image_base(compile, directory, env):
    exe = directory / "high"
    source = "examples/freestanding.jh"
    # kaguyaOS leaves low firmware mappings in place on x86-64.
    for machine, base in [("x86_64", 0x400000000000), ("aarch64", 0x100000000)]:
        args = ["build", "--target", machine, "-g", source, "-o", exe]
        compile(*args)
        entry = int.from_bytes(exe.read_bytes()[24:32], "little")
        compile(*args, base=hex(base))
        data = exe.read_bytes()
        assert int.from_bytes(data[24:32], "little") == entry - 0x400000 + base
        loads = [line.split() for line in run(["readelf", "-Wl", exe]).stdout.splitlines()
                 if line.strip().startswith(b"LOAD")]
        assert loads and all(int(row[2], 16) == base + int(row[1], 16) for row in loads)
        if machine == platform.machine():
            assert run([exe]).stdout == b"5050\n"
        compile(*args, base=str(base))
        assert exe.read_bytes() == data

    # Check the entire image, including segments beyond the first page.
    for invalid in ("", "-1", "0x", "0x1z", "0x10000000000001000", "0", "4097",
                    "0x800000000000", "0x7ffffffff000"):
        result = compile("build", "--target", "x86_64", source, "-o", exe, base=invalid, status=1)
        assert b"JIHOO_ELF_BASE" in result.stderr
        assert exe.read_bytes() == data

    # The object-file path must honor input alignment and range-check
    # an absolute 32-bit relocation even when the program fits at 4 MiB.
    assembly = directory / "pointer.s"
    assembly.write_text(".data\n.balign 131072\n.long _start\n")
    obj = assembly.with_suffix(".o")
    run([env.get("JIHOO_CC", "cc"), "-c", assembly, "-o", obj])
    args = ["build", source, obj, "-o", exe]
    compile(*args)
    previous = exe.read_bytes()
    result = compile(*args, base="0x410000", status=1)
    assert b"JIHOO_ELF_BASE" in result.stderr and b"131072" in result.stderr
    result = compile(*args, base="0x100000000", status=1)
    assert b"relocation overflow" in result.stderr
    assert exe.read_bytes() == previous
    assembly.write_text(".data\n.quad _start\n")
    run([env.get("JIHOO_CC", "cc"), "-c", assembly, "-o", obj])
    compile(*args, base="0x100000000")
    assert int.from_bytes(exe.read_bytes()[24:32], "little") >= 0x100000000
    assert run([exe]).stdout == b"5050\n"


def kaguya(compile, directory):
    # Build an x86-64 startup object on either supported host. Leave room
    # before _start so the test observes a nonzero KEF entry offset.
    runtime = directory / "entry.jh"
    runtime.write_text(
        "extern fn kaguya_main(args: *u8, count: i64) -> never\n"
        "export fn padding() { trap() }\n"
        "export fn _start(args: *u8, count: i64) -> never { unsafe { kaguya_main(args, count) } }\n"
    )
    sdk = directory / "sdk"
    sdk.mkdir()
    obj = sdk / "runtime.o"
    emit = ["emit-obj", "--lib", "--freestanding", "--no-prelude", runtime, "-o", obj]
    compile(*emit, "--target", "x86_64")
    source = directory / "app.jh"
    source.write_text(
        'static WORD: str = "kaguya marker"\n'
        "static BIG: [u8; 1048576] = zeroed([u8; 1048576])\n"
        "export fn kaguya_main(args: *u8, count: i64) -> never {\n"
        "    unsafe { BIG[0] = WORD[0] }\n"
        "    trap()\n"
        "}\n"
    )
    image = directory / "app.kef"
    build = ["build", "--target", "kaguya", source, "-o", image]
    compile("check", "--target", "kaguya", source)
    assert b"runtime.o" in compile(*build, status=1).stderr
    compile(*build, obj, "-O0")
    compile(*build, "-I", sdk, base="ignored")
    data = image.read_bytes()
    magic, entry, start, memory, stored = struct.unpack_from("<4sIIII", data)
    assert magic == b"KEF\x01" and start == 32 and data[20:32] == bytes(12)
    assert 0 < entry < stored < 1048576 and start + stored == len(data)
    assert memory >= stored + 1048576
    payload = data[start:]
    pointer = 0x400000000000 + payload.index(b"kaguya marker")
    assert struct.pack("<QQ", pointer, len(b"kaguya marker")) in payload

    local = directory / "runtime.o"
    local.write_bytes(obj.read_bytes())
    compile(*build)
    assert image.read_bytes() == data
    local.write_bytes(b"\x7fELF")
    assert b"ELF64" in compile(*build, status=1).stderr
    compile(*build, obj)  # an explicit input overrides the local runtime
    compile(*emit, "--target", "aarch64")
    assert b"different architecture" in compile(*build, obj, status=1).stderr
    runtime.write_text("export fn other() { trap() }\n")
    compile(*emit, "--target", "x86_64")
    assert b"_start" in compile(*build, obj, status=1).stderr
    for text in [
        "fn main() {}",
        "fn kaguya_main(args: *u8, count: i64) -> never { trap() }",
        "export fn kaguya_main(args: *u8, count: i64) {}",
        "export fn kaguya_main(args: *i32, count: i64) -> never { trap() }",
    ]:
        source.write_text(text + "\n")
        assert b"export fn kaguya_main" in compile(*build, status=1).stderr
    source.write_text("export fn kaguya_main(a: *u8, n: i64) -> never { println(n); trap() }\n")
    assert b"Linux system calls" in compile(*build, status=1).stderr
    assert b"kaguyaOS" in compile("run", "--target", "kaguya", source, status=2).stderr
    assert image.read_bytes() == data


def zero_statics(compile, directory):
    source = directory / "globals.jh"
    source.write_text(
        "static HEAD: u32 = 0\n"
        "static WORD: str = \"ready\"\n"
        "static BIG: [u8; 1048576] = zeroed([u8; 1048576])\n"
        "static NEG: f64 = -0.0\n"
        "static END: [u8; 7] = [0; 7]\n"
        "static EMPTY: str = \"\"\n"
        "fn main() {\n"
        "    unsafe {\n"
        "        assert(HEAD == 0 && BIG[0] == 0 && BIG[1048575] == 0 && END[6] == 0, \"zero\")\n"
        "        HEAD = 12\n"
        "        BIG[1048575] = 34\n"
        "        END[0] = 56\n"
        "        assert(HEAD == 12 && BIG[0] == 0 && BIG[1048575] == 34 && END[0] == 56, \"overlap\")\n"
        "        assert(NEG.to_bits() == 0x8000000000000000, \"negative zero\")\n"
        "        assert(EMPTY.len == 0 && EMPTY.as_bytes().ptr != null, \"empty view\")\n"
        "        println(WORD)\n"
        "    }\n"
        "}\n"
    )
    obj = directory / "globals.o"
    compile("emit-obj", "-g", source, "-o", obj)
    sections = run(["readelf", "-WS", obj]).stdout.splitlines()
    assert any(b".bss " in line and b"NOBITS" in line for line in sections)
    assert obj.stat().st_size < 1048576

    exe = directory / "globals"
    for options in [[], ["-pie"], ["--freestanding"]]:
        compile("build", "-g", *options, source, "-o", exe)
        assert exe.stat().st_size < 1048576
        assert run([exe]).stdout == b"ready\n"
        assert b"globals.jh" in run(["readelf", "--debug-dump=decodedline", exe]).stdout

    # Reject an impossible image before allocating its initialized data.
    for profile in ["", "#![uefi]\n"]:
        source.write_text(
            profile + "const LEN: i64 = 9223372036854775807\n"
            "static HUGE: [u8; LEN] = zeroed([u8; LEN])\n"
            "fn main() { unsafe { println(HUGE[0]) } }\n"
        )
        result = compile("emit-obj", source, "-o", obj, status=1)
        assert b"static storage is too large" in result.stderr


def decimal_output(compile, directory):
    # Printing a machine word must not pull in the compiler runtime for
    # 128-bit division. This also matters for the bootstrap manager itself.
    source = directory / "decimal.jh"
    source.write_text(
        "fn main() {\n"
        "    let low: i64 = -9223372036854775808\n"
        "    let high: u64 = 18446744073709551615\n"
        "    println(low)\n"
        "    println(high)\n"
        "}\n"
    )
    obj = directory / "decimal.o"
    for target in ("x86_64", "aarch64"):
        for level in ("-O0", "-O2"):
            compile("emit-obj", level, "--target", target, source, "-o", obj)
            symbols = run(["readelf", "-Ws", obj]).stdout
            assert b"__udivti3" not in symbols and b"__umodti3" not in symbols, (target, level)
    exe = directory / "decimal"
    compile("build", source, "-o", exe)
    assert run([exe]).stdout == b"-9223372036854775808\n18446744073709551615\n"


def native(compile, directory, env):
    hello = directory / "hello"
    compile("build", "examples/hello.jh", "-o", hello, base="ignored")
    assert int.from_bytes(hello.read_bytes()[16:18], "little") == 2
    assert run([hello]).stdout == b"Hello, jihoo!\n"
    assert b"INTERP" in run(["readelf", "-Wl", hello]).stdout
    tags = run(["readelf", "-Wd", hello]).stdout
    assert b"libc.so.6" in tags and b"ld-linux-" not in tags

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

    obj = directory / "c_native.o"
    run([cc, "-fPIC", "-c", helper, "-o", obj])
    archive = directory / "libcfixture.a"
    run(["ar", "rcs", archive, obj])
    for options in [[], ["-pie"]]:
        compile("build", *options, source, "-L" + str(directory), "-lcfixture", dso, "-o", exe)
        run([exe])

    # A non-PIC object uses a direct reference. A copy relocation makes the
    # executable and the library refer to the same copy of shared_number.
    direct = directory / "direct.c"
    direct.write_text(
        "extern int shared_number;\n"
        "extern int shared_call(void);\n"
        "int calculate(void) { shared_number = 8; return shared_call() + shared_number; }\n"
    )
    direct_object = direct.with_suffix(".o")
    run([cc, "-fno-pic", "-fno-pie", "-c", direct, "-o", direct_object])
    compile("build", source, direct_object, dso, "-o", exe)
    assert b"_COPY" in run(["readelf", "-Wr", exe]).stdout
    run([exe])


def versions(compile, directory, env):
    cc = env.get("JIHOO_CC", "cc")
    library = directory / "versions.c"
    library.write_text(
        "int old_value(void) { return 1; }\n"
        "int new_value(void) { return 2; }\n"
        '__asm__(".symver old_value,versioned_value@VALUE_1");\n'
        '__asm__(".symver new_value,versioned_value@@VALUE_2");\n'
    )
    script = directory / "versions.map"
    script.write_text("VALUE_1 {};\nVALUE_2 {} VALUE_1;\n")
    dso = directory / "libversions.so"
    run([cc, "-fPIC", "-shared", "-Wl,-soname,libversions.so",
         "-Wl,--version-script=" + str(script), library, "-o", dso])
    helper = directory / "explicit_version.c"
    helper.write_text(
        "extern int old_version(void);\n"
        '__asm__(".symver old_version,versioned_value@VALUE_1");\n'
        "int explicit_version(void) { return old_version(); }\n"
    )
    source = directory / "use_versions.jh"
    source.write_text(
        "extern fn explicit_version() -> i32\n"
        "extern fn versioned_value() -> i32\n"
        "fn main() -> i32 { unsafe { explicit_version() * 10 + versioned_value() - 12 } }\n"
    )
    exe = directory / "use-versions"
    for options in [[], ["-pie"]]:
        compile("build", *options, source, helper, dso, "-o", exe)
        run([exe])
        info = run(["readelf", "-WV", exe]).stdout
        assert b"GLIBC_" in info and b"VALUE_1" in info and b"VALUE_2" in info


def loader_symbols(compile, directory, env):
    # glibc exports __tls_get_addr from the loader on both hosts. On
    # AArch64 the stack protector also needs __stack_chk_guard from there.
    helper = directory / "protected.c"
    helper.write_text(
        "extern void *__tls_get_addr(void *);\n"
        "static void *(*volatile resolve)(void *) = __tls_get_addr;\n"
        "int protected_call(void) { return resolve == 0; }\n"
    )
    obj = helper.with_suffix(".o")
    cc = env.get("JIHOO_CC", "cc")
    run([cc, "-fPIC", "-fstack-protector-all", "-c", helper, "-o", obj])
    source = directory / "protected.jh"
    source.write_text(
        "extern fn protected_call() -> i32\n"
        "fn main() -> i32 { unsafe { protected_call() } }\n"
    )
    exe = directory / "protected"
    for options in [[], ["-pie"]]:
        compile("build", *options, source, obj, "-o", exe)
        assert b"ld-linux-" in run(["readelf", "-Wd", exe]).stdout
        relocs = run(["readelf", "-Wr", exe]).stdout
        assert b"__tls_get_addr@GLIBC_" in relocs and b"__stack_chk_fail" in relocs
        if platform.machine() == "aarch64":
            assert b"__stack_chk_guard@GLIBC_" in relocs
        run([exe])


def thread_local(compile, directory, env):
    cc = env.get("JIHOO_CC", "cc")
    library = directory / "tls_library.c"
    library.write_text("_Thread_local int shared_tls = 9;\n")
    dso = directory / "libtlsfixture.so"
    run([cc, "-fPIC", "-shared", "-Wl,-soname,libtlsfixture.so", library, "-o", dso])

    local = directory / "tls_local.c"
    local.write_text(
        "_Thread_local int local_tls = 5;\n"
        "int increment_local(void) { return ++local_tls; }\n"
    )
    obj = local.with_suffix(".o")
    run([cc, "-fno-pic", "-ftls-model=local-exec", "-c", local, "-o", obj])

    helper = directory / "tls_helper.c"
    helper.write_text(
        "#include <pthread.h>\n"
        "extern _Thread_local int shared_tls;\n"
        "extern int increment_local(void);\n"
        "static _Thread_local int value = 7;\n"
        "static _Alignas(64) _Thread_local int zero;\n"
        "static int child_ok;\n"
        "static void *child(void *arg) {\n"
        "  child_ok = ++value == 8 && ++zero == 1 && ++shared_tls == 10\n"
        "             && increment_local() == 6;\n"
        "  return arg;\n"
        "}\n"
        "int check_tls(void) {\n"
        "  pthread_t thread;\n"
        "  value = 30; zero = 40; shared_tls = 50;\n"
        "  if (increment_local() != 6 || pthread_create(&thread, 0, child, 0) != 0) return 1;\n"
        "  if (pthread_join(thread, 0) != 0) return 2;\n"
        "  return !(child_ok && value == 30 && zero == 40 && shared_tls == 50\n"
        "           && increment_local() == 7);\n"
        "}\n"
    )
    source = directory / "use_tls.jh"
    source.write_text(
        "extern fn check_tls() -> i32\n"
        "fn main() -> i32 { unsafe { check_tls() } }\n"
    )
    exe = directory / "use-tls"
    for options in [[], ["-pie"]]:
        compile("build", *options, source, helper, obj, dso, "-o", exe)
        assert b" TLS " in run(["readelf", "-Wl", exe]).stdout
        run([exe])


def pie(compile, directory, env):
    cc = env.get("JIHOO_CC", "cc")
    source = directory / "pie.jh"
    source.write_text(
        "static NAME: str = \"position independent\"\n"
        "extern fn check_pointers() -> i32\n"
        "export fn name_length() -> i32 { unsafe { NAME.len as i32 } }\n"
        "fn main() -> i32 { unsafe { check_pointers() } }\n"
    )
    helper = directory / "pie.c"
    helper.write_text(
        "#include <stdint.h>\n"
        "extern int name_length(void);\n"
        "static const int values[] = {1, 2, 3};\n"
        "static const int *volatile interior = values + 2;\n"
        "static int (*volatile callback)(void) = name_length;\n"
        "_Alignas(65536) static volatile int aligned;\n"
        "int check_pointers(void) {\n"
        "  return !(interior == values + 2 && *interior == 3 && callback() == 20\n"
        "           && ((uintptr_t)&aligned & 65535) == 0);\n"
        "}\n"
    )
    exe = directory / "pie"
    compile("build", "-pie", "-g", source, helper, "-o", exe)
    run([exe])
    assert int.from_bytes(exe.read_bytes()[16:18], "little") == 3
    assert b"INTERP" in run(["readelf", "-Wl", exe]).stdout
    tags = run(["readelf", "-Wd", exe]).stdout
    assert b"Flags: PIE" in tags and b"TEXTREL" not in tags
    relocs = run(["readelf", "-Wr", exe]).stdout
    assert b"_RELATIVE" in relocs
    assert b"pie.jh" in run(["readelf", "--debug-dump=decodedline", exe]).stdout

    existing = exe.read_bytes()
    assembly = directory / "absolute.s"
    obj = assembly.with_suffix(".o")
    for section, directive in [(".rodata", ".quad"), (".data", ".long")]:
        assembly.write_text(f".section {section}\n{directive} name_length\n")
        run([cc, "-c", assembly, "-o", obj])
        result = compile("build", "-pie", source, helper, obj, "-o", exe, status=1)
        assert b"is incompatible with -pie" in result.stderr
        assert exe.read_bytes() == existing


def test(compiler, directory):
    env = {
        **os.environ,
        "JIHOO_BACKEND": "tinyasm",
        "JIHOO_LINKER": "tinyasm",
        "JIHOO_LLVM": "/no-libllvm.so",
        "JIHOO_LD": "/no-external-linker",
    }

    env.pop("JIHOO_ELF_BASE", None)

    def compile(*args, status=0, base=None):
        settings = env if base is None else {**env, "JIHOO_ELF_BASE": base}
        return run([compiler, *args], env=settings, status=status)

    static(compile, directory, env)
    image_base(compile, directory, env)
    kaguya(compile, directory)
    zero_statics(compile, directory)
    decimal_output(compile, directory)
    native(compile, directory, env)
    versions(compile, directory, env)
    loader_symbols(compile, directory, env)
    thread_local(compile, directory, env)
    pie(compile, directory, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="jihoo-tinyld-") as work:
        test(args.compiler, Path(work))


if __name__ == "__main__":
    main()
