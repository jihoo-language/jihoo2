"""End-to-end tests for the tinyasm backend without libLLVM."""

import argparse
import json
import os
import platform
from pathlib import Path
import re
import resource
import shutil
import struct
import subprocess
import tempfile


COMPAT = os.environ.get("JIHOO_COMPAT") == "1"


PROGRAM = """\
extern fn putchar(c: i32) -> i32

fn sum_to(n: i64) -> i64 {
    var i = 0
    var sum = 0
    while i < n {
        i += 1
        sum += i
    }
    sum
}

fn last(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) -> i64 {
    a + b + c + d + e + f
}

fn greater(a: u64, b: u64) -> bool {
    a > b
}

fn main() -> i32 {
    unsafe { putchar(65) }
    if sum_to(10) == 55 && last(1, 2, 3, 4, 5, 6) == 21 &&
        greater(18446744073709551615, 1) { 7 } else { 1 }
}
"""


LIBRARY = """\
fn update(a: i32, b: i32) -> i32 {
    a * b
}

export fn product(a: i32, b: i32) -> i32 {
    update(a, b)
}

export fn low(a: u64) -> u32 {
    a as u32
}

export fn before(a: i64, b: i64) -> bool {
    a < b
}
"""


C_CLIENT = """\
#include <stdbool.h>
#include <stdint.h>

extern int32_t product(int32_t a, int32_t b);
extern uint32_t low(uint64_t a);
extern bool before(int64_t a, int64_t b);

int main(void) {
    return product(-6, 7) == -42 && low(UINT64_C(0x12345678fedcba98)) == UINT32_C(0xfedcba98)
        && before(-1, 2) && !before(2, -1) ? 0 : 1;
}
"""


def run(command, *, env=None, status=0):
    result = subprocess.run(command, env=env, capture_output=True, check=False)
    assert result.returncode == status, (command, result)
    return result


def debug_info(compile, directory):
    executable = directory / "debug"
    source = "tests/ffi/debug_info.jh"
    compile("build", "-g", *(["--keep-ll"] if COMPAT else []), source, "-o", executable)
    if COMPAT:
        assert executable.with_suffix(".ll").read_bytes() == compile("emit-llvm", "-g", source).stdout
    assert run([executable]).stdout == b"42\n"
    flags = ["--wide", "--debug-dump=info", "--debug-dump=decodedline"]
    dump = run(["readelf", *flags, executable])
    assert dump.stderr == b"", dump.stderr
    assert re.search(rb"debug_info\.jh\s+7\s+0x[0-9a-f]+", dump.stdout), dump.stdout
    for field in [b"twice", b"pair", b"DW_OP_fbreg", b"DW_TAG_variant_part", b"Nothing"]:
        assert field in dump.stdout, field
    assert b"gdb.inlined-script.jihoo" in executable.read_bytes()

    library = directory / "debug_library.jh"
    main = directory / "debug_client.jh"
    obj = directory / "debug_library.o"
    library.write_text("export fn identity(n: i32) -> i32 { n }\n")
    main.write_text("extern fn identity(n: i32) -> i32\nfn main() -> i32 { unsafe { identity(0) } }\n")
    compile("emit-obj", "--lib", "-g", library, "-o", obj)
    compile("build", "-g", main, obj, "-o", executable)
    run([executable])
    dump = run(["readelf", *flags, executable])
    assert dump.stderr == b"", dump.stderr
    for path in [b"debug_library.jh", b"debug_client.jh"]:
        assert re.search(path + rb"\s+\d+\s+0x[0-9a-f]+", dump.stdout), path


def virtual_storage(image):
    data = image.read_bytes()
    pe, = struct.unpack_from("<I", data, 60)
    sections, = struct.unpack_from("<H", data, pe + 6)
    full_size, = struct.unpack_from("<I", data, pe + 24 + 56)
    last = pe + 24 + 240 + (sections - 1) * 40
    name, size, rva, raw, offset = struct.unpack_from("<8sIIII", data, last)
    assert name.rstrip(b"\0") == b".bss" and size >= 65537
    assert raw == offset == 0 and rva + size <= full_size
    assert len(data) < rva + 4096  # Only the optional DWARF string table can follow.


def check_pe(image, machine):
    image_bytes = image.read_bytes()
    pe = int.from_bytes(image_bytes[60:64], "little")
    assert image_bytes[:2] == b"MZ"
    assert image_bytes[pe:pe + 6] == b"PE\0\0" + machine
    assert image_bytes[pe + 24:pe + 26] == b"\x0b\x02"  # PE32+
    assert image_bytes[pe + 92:pe + 94] == b"\x0a\x00"  # EFI application
    assert int.from_bytes(image_bytes[pe + 180:pe + 184], "little") > 0  # base relocations


def pe_fixups(data):
    """Decode tinyasm's PE sections and DIR64 sites with their target RVAs."""
    pe, = struct.unpack_from("<I", data, 60)
    count, = struct.unpack_from("<H", data, pe + 6)
    optional, = struct.unpack_from("<H", data, pe + 20)
    base, = struct.unpack_from("<Q", data, pe + 24 + 24)
    sections = {}
    for i in range(count):
        header = pe + 24 + optional + i * 40
        name, size, rva, raw, offset = struct.unpack_from("<8sIIII", data, header)
        if raw:
            assert offset == rva and size <= raw <= len(data) - offset
        sections[name.rstrip(b"\0")] = (rva, size)

    pos, size = struct.unpack_from("<II", data, pe + 24 + 152)
    assert (pos, size) == sections[b".reloc"]
    end = pos + size
    fixups = []
    while pos < end:
        page, length = struct.unpack_from("<II", data, pos)
        assert page % 4096 == 0 and length >= 12 and length % 4 == 0 and pos + length <= end
        for at in range(pos + 8, pos + length, 2):
            entry, = struct.unpack_from("<H", data, at)
            if entry == 0:  # IMAGE_REL_BASED_ABSOLUTE padding
                assert at == pos + length - 2
                continue
            assert entry >> 12 == 10  # IMAGE_REL_BASED_DIR64
            site = page + (entry & 0xfff)
            pointer, = struct.unpack_from("<Q", data, site)
            fixups.append((site, pointer - base))
        pos += length
    return sections, fixups


def coff_pointer(obj):
    """Locate the fixture's sole .data ADDR64 site and COFF symbol record."""
    symbols, = struct.unpack_from("<I", obj, 8)
    section = 20 + 2 * 40
    assert obj[section:section + 5] == b".data"
    records, count = struct.unpack_from("<I4xH", obj, section + 24)
    site, symbol, kind = struct.unpack_from("<IIH", obj, records)
    assert count == 1 and kind == 1
    return site, symbols + symbol * 18


def aarch64(compile, source, directory):
    obj = directory / "arm-linux.o"
    compile("emit-obj", "--target", "aarch64", "-g", source, "-o", obj)
    data = obj.read_bytes()
    assert data[:7] == b"\x7fELF\x02\x01\x01"
    assert data[16:20] == b"\x01\x00\xb7\x00"  # ET_REL, EM_AARCH64
    relocs = run(["readelf", "--wide", "-r", obj]).stdout
    assert b"R_AARCH64_CALL26" in relocs and b"putchar" in relocs
    assert b"R_AARCH64_ADR_PREL_PG_HI21" in relocs
    assert b"R_AARCH64_ADD_ABS_LO12_NC" in relocs
    assert b"DW_OP_reg29" in run(["readelf", "--debug-dump=info", obj]).stdout

    firmware = "tests/uefi/services.jh"
    obj = directory / "arm-firmware.obj"
    compile("emit-obj", "--target", "aarch64", "-g", firmware, "-o", obj)
    assert obj.read_bytes()[:4] == b"\x64\xaa\x06\x00"  # ARM64, three code/data and three DWARF sections

    if COMPAT:
        app = directory / "arm-firmware.efi"
        compile("build", "--target", "aarch64", "-g", firmware, "-o", app)
        check_pe(app, b"\x64\xaa")
    exe = directory / "arm-freestanding"
    compile("build", "--target", "aarch64", "examples/freestanding.jh", "-o", exe)
    assert exe.read_bytes()[16:20] == b"\x02\x00\xb7\x00"
    if platform.machine() == "aarch64":
        assert run([exe]).stdout == b"5050\n"
    elif qemu := shutil.which("qemu-aarch64"):
        assert run([qemu, exe]).stdout == b"5050\n"


def uefi(compile, directory):
    source = "tests/uefi/services.jh"
    obj = directory / "services.obj"
    compile("emit-obj", "--target", "x86_64", source, "-o", obj)
    assert obj.read_bytes()[:4] == b"\x64\x86\x03\x00"  # AMD64, three sections
    relocs = run(["objdump", "-r", obj]).stdout
    assert b"IMAGE_REL_AMD64_REL32" in relocs
    assert b"IMAGE_REL_AMD64_ADDR64" in relocs
    compile("emit-obj", "-g", "--target", "x86_64", source, "-o", obj)
    relocs = run(["objdump", "-r", obj]).stdout
    assert b"IMAGE_REL_AMD64_SECREL  .debug_abbrev" in relocs

    # The multi-object and retained IR checks below need the optional COFF
    # linker and compatibility driver. Direct PE images are checked in test().
    if not COMPAT:
        return
    image = directory / "services.efi"
    compile("build", "-g", "--keep-ll", "--target", "x86_64", source, "-o", image)
    ir = compile("emit-llvm", "-g", "--target", "x86_64", source).stdout
    assert image.with_suffix(".ll").read_bytes() == ir
    check_pe(image, b"\x64\x86")
    dump = run(["objdump", "--dwarf=info", "--dwarf=decodedline", image])
    assert dump.stderr == b"", dump.stderr
    deep = next(i for i, line in enumerate(Path(source).read_text().splitlines(), 1)
                if line.startswith("fn deep("))
    assert re.search(rf"services\.jh\s+{deep}\s+0x14[0-9a-f]+".encode(), dump.stdout), dump.stdout
    assert b"DW_OP_fbreg" in dump.stdout

    library = directory / "firmware_library.jh"
    client = directory / "firmware_client.jh"
    library.write_text("#![uefi]\nexport fn wide_div(n: u128, d: u128) -> i32 { (n / d) as i32 }\n")
    client.write_text(
        "#![uefi]\nextern fn wide_div(n: u128, d: u128) -> i32\n"
        "fn main() -> i32 { unsafe { wide_div(18446744073709551616, 9223372036854775808) } - 2 }\n"
    )
    compile("emit-obj", "--lib", "-g", library, "-o", obj)
    compile("build", "-g", client, obj, "-o", image)
    dump = run(["objdump", "--dwarf=decodedline", image])
    assert dump.stderr == b"", dump.stderr
    for path in [b"firmware_library.jh", b"firmware_client.jh"]:
        assert re.search(path + rb"\s+\d+\s+0x14[0-9a-f]+", dump.stdout), path


def firmware_link(compiler, directory, env):
    # Build two COFF inputs without requiring a Windows assembler or lld.
    root = directory / "client.jh"
    root.write_text("#![uefi]\nextern fn external_service() -> i32\n"
                    "fn main() -> i32 { unsafe { external_service() } }\n")
    client = directory / "client.obj"
    run([compiler, "emit-obj", "--target", "x86_64", root, "-o", client], env=env)
    shim, helper = directory / "shim.obj", directory / "helper.obj"
    for obj, source in [
        (shim, "extern fn helper() -> i32\n"
               "static PAD: [u8; 4096] = [42; 4096]\n"
               'static LABEL: str = "COFF pointer"\n'
               "export fn external_service() -> i32 {\n"
               "    unsafe { helper() + PAD[0] as i32 + LABEL.len as i32 - 54 }\n}"),
        (helper, "export fn helper() -> i32 { 0 }"),
    ]:
        path = obj.with_suffix(".jh")
        path.write_text("#![uefi]\n" + source + "\n")
        run([compiler, "emit-obj", "--lib", "--target", "x86_64", path, "-o", obj], env=env)

    image = directory / "linked.efi"
    external = dict(env, JIHOO_LD="/no-external-linker")
    internal = dict(external, JIHOO_LINKER="tinyasm", TMPDIR=str(directory / "missing"))

    def link(*inputs, status=0, target="x86_64", settings=internal):
        return run([compiler, "build", "--target", target, root, *inputs, "-o", image],
                   env=settings, status=status).stderr

    assert b"/no-external-linker" in link(shim, helper, settings=external, status=1)
    link(shim, helper)
    check_pe(image, b"\x64\x86")
    expected = image.read_bytes()
    sections, fixups = pe_fixups(expected)
    # The root's sole .data relocation is the entry pointer. Get its offsets
    # independently from the unlinked COFF file, before PE address assignment.
    obj = client.read_bytes()
    site, symbol = coff_pointer(obj)
    entry, number = struct.unpack_from("<IH", obj, symbol + 8)
    assert number == 1  # .text
    # The input object's string pointer is on another 4 KiB page. Each
    # block needs a padding entry, and REL32 sites must not be rebased.
    assert fixups == [
        (sections[b".data"][0] + site, sections[b".text"][0] + entry),
        (expected.index(b"*" * 4096) + 4096, expected.index(b"COFF pointer")),
    ]
    assert b"undefined UEFI symbol helper" in link(shim, status=1)
    assert b"duplicate UEFI symbol helper" in link(shim, helper, helper, status=1)
    assert b"x86_64" in link(shim, helper, target="aarch64", status=1)

    data = shim.read_bytes()
    reloc, = struct.unpack_from("<I", data, 20 + 24)
    assert reloc > 0
    broken = directory / "broken.obj"
    for offset, width, message in [
        (0, 2, b"expected an x86_64 COFF object"),
        (20 + 16, 4, b"invalid COFF section bounds"),
        (reloc + 8, 2, b"unsupported AMD64 COFF relocation"),
        (reloc + 4, 4, b"invalid COFF relocation"),
        (reloc, 4, b"invalid COFF relocation"),
    ]:
        broken.write_bytes(data[:offset] + b"\xff" * width + data[offset + width:])
        assert b"broken.obj: " + message in link(broken, helper, status=1)
    broken.write_bytes(data[:-1])
    assert b"broken.obj: invalid COFF string table" in link(broken, helper, status=1)
    assert image.read_bytes() == expected

    # The compiler emits _fltused as a four-byte common in the root object.
    # Redirect the shim's pointer to an undefined external of that name.
    assert struct.pack("<8sIHHBB", b"_fltused", 4, 0, 0, 2, 0) in obj
    assert b".bss" not in sections
    reference = bytearray(data)
    _, record = coff_pointer(reference)
    struct.pack_into("<8sIHHBB", reference, record, b"_fltused", 0, 0, 0, 2, 0)
    shim.write_bytes(reference)
    link(shim, helper)
    linked = image.read_bytes()
    resolved, pointers = pe_fixups(linked)
    assert resolved[b".bss"] == (len(linked), 4)
    assert pointers == [fixups[0], (fixups[1][0], len(linked))]


def firmware_objects(compile, directory):
    # The Jihoo side of each mixed-language firmware fixture can be compiled
    # on either host without a cross C compiler or an external COFF linker.
    aggregates = directory / "aggregates.jh"
    aggregates.write_text("#![uefi]\n" + Path("tests/run/ffi_aggregates.jh").read_text())
    obj = directory / "firmware.obj"
    for target, machine in [("x86_64", b"\x64\x86"), ("aarch64", b"\x64\xaa")]:
        for source, reference in [(aggregates, b"abi_mixed"),
                                  ("tests/uefi/memory_runtime.jh", b"test_memory_runtime")]:
            compile("emit-obj", "--target", target, source, "-o", obj)
            data = obj.read_bytes()
            assert data.startswith(machine) and b".text" in data and reference in data, (target, source)


def unused_functions(compile, directory):
    source = directory / "unused.jh"
    source.write_text(
        "extern fn missing()\n"
        "fn unused() { unsafe { missing() } }\n"
        "export fn keep(n: i32) -> i32 { n + 1 }\n"
        "fn main() -> i32 { keep(6) - 7 }\n"
    )
    executable = directory / "unused"
    rejected = compile("build", "-O0", source, "-o", executable, status=1)
    assert b"missing" in rejected.stderr
    compile("build", "-O2", source, "-o", executable)
    run([executable])
    symbols = run(["nm", executable]).stdout
    assert b" T keep\n" in symbols
    assert not re.search(rb"\.unused\.\d+\b", symbols)


def release_optimizations(compile, directory):
    executable = directory / "release"
    for case in ("recurrence", "stores", "reduction", "vectorize", "words"):
        source = Path(f"tests/run/tinyasm_{case}.jh")
        expected = b"".join(line[4:] + b"\n" for line in source.read_bytes().splitlines()
                            if line.startswith(b"//> "))
        compile("build", "-O2", "--release", source, "-o", executable)
        assert run([executable]).stdout == expected, case
        if platform.machine() == "x86_64" and case in ("reduction", "vectorize"):
            code = run(["objdump", "-d", executable]).stdout
            assert (b"psadbw" if case == "reduction" else b"addpd") in code, case
        if platform.machine() == "x86_64" and case == "words":
            raw = run(["objdump", "-d", "--disassemble=combine", executable]).stdout
            checked = run(["objdump", "-d", "--disassemble=mixed", executable]).stdout
            invert = run(["objdump", "-d", "--disassemble=invert", executable]).stdout
            cycle = run(["objdump", "-d", "--disassemble=cycle_bits", executable]).stdout
            moves = run(["objdump", "-d", "--disassemble=cycle_words", executable]).stdout
            update = run(["objdump", "-d", "--disassemble=update_words", executable]).stdout
            dependent = run(["objdump", "-d", "--disassemble=read_back", executable]).stdout
            assert all(op in raw for op in (b"pand ", b"por ", b"pxor ")), case
            assert b"cpuid" not in raw and b"cpuid" not in invert, case
            assert b"pxor " in checked and b"addpd " in checked, case
            assert b"pxor " in invert and b"pand " in invert, case
            assert b"pxor " in cycle and b"pand " in cycle, case
            assert all(op in cycle for op in (b"cpuid", b"xgetbv", b"vmovupd ",
                                             b"vandpd ", b"vxorpd ", b"vzeroupper")), case
            assert b"vorpd " in update and b"vandpd " in update, case
            assert b"vmovupd " in moves and b"movdqu " in moves, case
            assert b"<read_back>:" in dependent, case
            assert b"pxor " not in dependent and b"vxorpd " not in dependent, case

    # A short input must still raise the original bounds error, whether
    # the invalid read is in a packed group or in the scalar tail.
    source = directory / "short_words.jh"
    source.write_text("""\
import std.env

fn main() {
    let n = env.args()[1].parse_int().unwrap()
    var x = Vec(u64).filled(n, 7)
    var dst = Vec(u64).filled(17, 0)
    for i in 0..17 { dst[i] = x[i] ^ 1 }
    println(dst[16])
}
""")
    compile("build", "-O2", "--release", source, "-o", executable)
    assert run([executable, "17"]).stdout == b"6\n"
    for length in ("15", "16"):
        failure = subprocess.run([executable, length], capture_output=True, check=False)
        assert failure.returncode != 0 and b"index out of bounds" in failure.stderr, failure

    source = directory / "invalid_range.jh"
    source.write_text("""\
import std.env

fn main() {
    let n = env.args()[1].parse_int().unwrap()
    var bytes = Vec(u8).filled(33, 119)
    var i = 0
    let step = 3
    while i < n {
        bytes[i] = 11
        i += step
    }
    var sum = 0
    for j in 0..n { sum += bytes[j] as i64 }
    println(sum)
}
""")
    compile("build", "-O2", "--release", source, "-o", executable)
    for limit in ("34", "37"):
        failure = subprocess.run([executable, limit], capture_output=True, check=False)
        assert failure.returncode != 0 and b"index out of bounds" in failure.stderr, failure


def block_layout(compile, directory):
    source = directory / "blocks.jh"
    source.write_text("""\
extern fn missing() -> i64

export fn step(x: i64) -> i64 {
    if x == 0 { return 42 } else { return x }
    unsafe { missing() }
}

export fn twice(x: i64) -> i64 { step(step(x)) }
fn main() { println(twice(0) + twice(4)) }
""")
    exe = directory / "blocks"
    # The unreachable call must not require a definition at link time.
    for options in [[], ["--freestanding"]]:
        compile("build", "-O2", *options, source, "-o", exe)
        assert run([exe]).stdout == b"46\n"
    # The two calls form a straight line even with unused MIR blocks in between.
    code = run(["objdump", "-d", "--disassemble=twice", exe]).stdout
    assert b"<twice>:" in code and not re.search(rb"\t(?:jmp|ud2|b|udf)\b", code), code


def optimized_lowering(compile, directory):
    source = directory / "optimized.jh"
    source.write_text("""\
#![freestanding]
import std.env

fn checked(n: i64) -> i64 {
    if n < 0 { panic("negative input") }
    n + 1
}

fn update(inout a: [[i64; 2]; 2], i: i64, j: i64) -> i64 {
    a[i][j] += 1
    a[i][j]
}

fn spilled(
    a0: i64, f0: f64, a1: i64, f1: f64, a2: i64, f2: f64, a3: i64, f3: f64,
    a4: i64, f4: f64, a5: i64, f5: f64, a6: i64, f6: f64, f7: f64, f8: f64, a7: i64
) -> i64 {
    a0 + a6 * 10 + a7 * 100 + (f0 + f8) as i64
}

enum Packet { Data(u8, i64, u16), Empty }

// The hidden result pointer takes the first GP register. Float arguments
// spill to the stack while the remaining GP registers are still available.
fn packet(
    f0: f64, f1: f64, f2: f64, f3: f64, f4: f64, f5: f64, f6: f64, f7: f64, f8: f64,
    left: u8, n: i64, right: u16
) -> Packet {
    Packet.Data(left, n + (f0 + f8) as i64, right)
}

fn main() -> i32 {
    if env.args().len() > 1 { let _ = checked(-1) }
    var array = [[4, 5], [6, 7]]
    if checked(2) + checked(3) != 7 || update(&array, 1, 0) != 7 || array[0][0] != 4 {
        return 1
    }
    let sum = spilled(1, 10.0, 2, 20.0, 3, 30.0, 4, 40.0, 5, 50.0, 6, 60.0,
        7, 70.0, 80.0, 90.0, 8)
    if sum != 971 { return 2 }
    let p = packet(1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 13, 32, 601)
    let Data(l, n, r) = p else { return 3 }
    if l == 13 && n == 42 && r == 601 { 0 } else { 4 }
}
""")
    executable = directory / "optimized"
    for opt in ("-O0", "-O2"):
        compile("build", opt, source, "-o", executable)
        run([executable])
        failed = compile("run", opt, source, "--", "trap", status=134)
        assert failed.stderr == b"panic: negative input\n", failed
        symbols = run(["nm", executable]).stdout
        assert bool(re.search(rb"\.checked\.\d+\b", symbols)) == (opt == "-O0")
    if platform.machine() != "aarch64" and (qemu := shutil.which("qemu-aarch64")):
        compile("build", "-O2", "--target", "aarch64", source, "-o", executable)
        run([qemu, executable])


def sanitizer_link_errors(compiler, directory, env):
    # A PATH with just cc catches accidental fallbacks to clang. Simulate
    # missing GCC runtimes and an unrelated linker failure independently.
    driver = directory / "cc"
    driver.write_text('#!/bin/sh\nprintf "%s\\n" "$@" "$LINK_ERROR" >&2\nexit 1\n')
    driver.chmod(0o755)
    env = dict(env, PATH=str(directory))
    env.pop("JIHOO_CC", None)
    env.pop("JIHOO_LINKER", None)
    exe = directory / "missing"
    for mode, error, library in [
        ("address", "ld: cannot find -lasan: No such file or directory", "libasan"),
        ("thread", "ld: cannot find /usr/lib/libtsan.so.2.0.0: No such file or directory", "libtsan"),
        ("address", "ld: cannot find missing.o: No such file or directory", None),
    ]:
        result = run(
            [compiler, "build", f"--sanitize={mode}", "examples/hello.jh", "-o", exe],
            env=dict(env, LINK_ERROR=error), status=1,
        )
        assert f"-fsanitize={mode}".encode() in result.stderr.splitlines(), result
        assert error.encode() in result.stderr and not exe.exists(), result
        if library:
            assert f"install {library} for cc".encode() in result.stderr and b"JIHOO_CC" in result.stderr, result
        else:
            assert b"install libasan" not in result.stderr, result


def sanitizers(compiler, directory):
    env = {**os.environ, "JIHOO_BACKEND": "tinyasm", "JIHOO_LLVM": "/no-libllvm.so"}
    if not COMPAT:
        sanitizer_link_errors(shutil.which(compiler), directory, env)
    stack = directory / "stack.jh"
    stack.write_text(
        "fn main() {\n"
        "    var bytes = [10 as u8, 20, 30]\n"
        "    let p = &bytes[0] as *u8\n"
        "    println(unsafe { p[3] })\n"
        "}\n"
    )
    global_ = directory / "global.jh"
    global_.write_text(
        "static BYTES: [u8; 3] = [10, 20, 30]\n"
        "fn main() {\n"
        "    unsafe {\n"
        "        let p = &BYTES[0] as *u8\n"
        "        println(p[3])\n"
        "    }\n"
        "}\n"
    )
    for mode, source, diagnostic in [
        ("address", "tests/ffi/sanitize_use_after_free.jh", b"AddressSanitizer: heap-use-after-free"),
        ("address", stack, b"AddressSanitizer: use-after-poison"),
        ("address", global_, b"AddressSanitizer: global-buffer-overflow"),
        ("thread", "tests/ffi/sanitize_race.jh", b"ThreadSanitizer: data race"),
    ]:
        for _ in range(3 if mode == "thread" else 1):
            result = subprocess.run(
                [compiler, "run", "-g", f"--sanitize={mode}", source], env=env, capture_output=True,
            )
            if result.returncode and diagnostic in result.stderr:
                break
        else:
            raise AssertionError((source, diagnostic, result))

    for mode, source in [
        ("address", "tests/run/maps.jh"),
        ("address", "tests/run/closures.jh"),
        ("thread", "tests/run/threads.jh"),
        ("thread", "tests/run/channels.jh"),
        ("thread", "tests/run/sync_stress.jh"),
    ]:
        plain = run([compiler, "run", source], env=env)
        checked = run([compiler, "run", f"--sanitize={mode}", source], env=env)
        assert checked.stdout == plain.stdout and b"Sanitizer" not in checked.stderr, checked

    result = run(
        [compiler, "build", "--sanitize=address", "examples/freestanding.jh"],
        env=env, status=1,
    )
    assert b"--sanitize needs a native program" in result.stderr


def sanitizer_objects(compile, directory):
    # Tinyasm emits its own runtime calls. Their object-file ABI can be
    # checked on both targets even on hosts with no sanitizer runtimes.
    obj = directory / "instrumented.o"
    for mode, source, hooks in [
        ("address", "tests/ffi/sanitize_use_after_free.jh",
         [b"__asan_init", b"__asan_loadN", b"__asan_storeN", b"__asan_poison_memory_region"]),
        ("thread", "tests/ffi/sanitize_race.jh",
         [b"__tsan_init", b"__tsan_func_entry", b"__tsan_read_range_pc", b"__tsan_write_range_pc"]),
    ]:
        for target in ("x86_64", "aarch64"):
            args = ["emit-obj", source, "--target", target, "-o", obj]
            compile(*args)
            plain = run(["readelf", "-Wr", obj]).stdout
            compile(*args, "--sanitize=" + mode)
            instrumented = run(["readelf", "-Wr", obj]).stdout
            for hook in hooks:
                assert hook in instrumented and hook not in plain, (mode, target, hook)
    refused = compile("build", "--sanitize=address", "examples/freestanding.jh", "-o", obj, status=1)
    assert b"--sanitize needs a native program" in refused.stderr


def freestanding_flag(compiler, directory, env):
    def compile(*args, status=0):
        return run([compiler, *args, "--freestanding"], env=env, status=status)

    source = directory / "static.jh"
    source.write_text(
        "import profile_choice\n"
        "fn main() { println(profile_choice.answer()) }\n"
        '#[test] fn profile() { assert(profile_choice.answer() == 42, "profile") }\n'
    )
    (directory / "profile_choice.jh").write_text("pub fn answer() -> i64 { 0 }\n")
    (directory / "profile_choice.freestanding.jh").write_text("pub fn answer() -> i64 { 42 }\n")
    manifest = json.loads(compile("deps", "--manifest", source).stdout)
    assert manifest["profile"] == "freestanding"
    assert any(m["path"].endswith("/sys.freestanding.jh") for m in manifest["modules"])
    batch = compile("deps", "--manifest-batch", source, "examples/uefi.jh").stdout.splitlines()
    assert json.loads(batch[0]) == manifest
    assert "conflicts with #![uefi]" in json.loads(batch[1])["error"]
    assert b"conflicts with #![uefi]" in compile("check", "examples/uefi.jh", status=1).stderr
    assert b"1 passed" in compile("test", source).stdout
    assert compile("run", "examples/freestanding.jh").stdout == b"5050\n"
    assert compile("run", "tests/run/ffi_strings.jh").stdout == b"C strings passed\n"
    for arch in ("x86_64", "aarch64"):
        exe = directory / f"static-{arch}"
        # The built-in linker can consume the object entirely in memory.
        run([compiler, "build", "--target", arch, "--freestanding", source, "-o", exe],
            env=dict(env, TMPDIR=str(directory / "missing")))
        headers = run(["readelf", "-l", exe]).stdout
        assert b"INTERP" not in headers and b"DYNAMIC" not in headers
        if arch == platform.machine():
            assert run([exe], env=env).stdout == b"42\n"


def test(compiler, directory):
    scratch = directory / "scratch"
    scratch.mkdir()
    tool_env = {**os.environ, "JIHOO_BACKEND": "tinyasm", "JIHOO_LLVM": "/no-libllvm.so", "TMPDIR": str(scratch)}
    cc = tool_env.get("JIHOO_CC", "cc")
    source = directory / "program.jh"
    source.write_text(PROGRAM)

    def compile(*args, status=0):
        return run([compiler, *args], env=tool_env, status=status)

    obj = directory / "program.o"
    another = directory / "another.o"
    compile("emit-obj", source, "--target", "x86_64", "-o", obj)
    compile("emit-obj", source, "--target", "x86_64", "-o", another)
    data = obj.read_bytes()
    assert data == another.read_bytes()
    assert data[:7] == b"\x7fELF\x02\x01\x01"
    assert data[16:20] == b"\x01\x00\x3e\x00"  # ET_REL, EM_X86_64

    # The default firmware path must work even when no COFF linker exists.
    standalone = {**tool_env, "PATH": "/no-tools"}
    for key in ("JIHOO_LD", "JIHOO_LINKER", "JIHOO_CC"):
        standalone.pop(key, None)
    freestanding_flag(shutil.which(compiler), directory, standalone)
    firmware_link(shutil.which(compiler), directory, standalone)
    for arch, machine_id in (("x86_64", b"\x64\x86"), ("aarch64", b"\x64\xaa")):
        image = directory / f"direct-{arch}.efi"
        run([shutil.which(compiler), "build", "-g", "--target", arch,
             "tests/uefi/services.jh", "-o", image], env=standalone)
        check_pe(image, machine_id)
        virtual_storage(image)
        data = image.read_bytes()
        assert b".debug_line" in data and b".debug_info" in data and b"services.jh" in data
        # A host binutils build may understand only its native PE target.
        if arch == platform.machine() == "x86_64":
            dump = run(["objdump", "--dwarf=decodedline", image])
            assert b"services.jh" in dump.stdout and not dump.stderr

    aarch64(compile, source, directory)
    sanitizer_objects(compile, directory)
    firmware_objects(compile, directory)

    machine = platform.machine()
    if machine not in ("aarch64", "x86_64"):
        return

    if machine == "x86_64":
        uefi(compile, directory)
    bare_source = directory / "memory_runtime.jh"
    memory_obj = directory / "memory_runtime.o"
    firmware_source = Path("tests/uefi/memory_runtime.jh").read_text()
    bare_source.write_text(firmware_source.replace("#![uefi]", "#![freestanding]", 1))
    run([cc, "-ffreestanding", "-fno-builtin", "-c", "tests/ffi/memory_runtime.c", "-o", memory_obj])
    compile("run", bare_source, memory_obj)
    exe = directory / "program"
    compile("build", *(["--keep-ll"] if COMPAT else []), source, "-o", exe)
    if COMPAT:
        llvm_ir = exe.with_suffix(".ll")
        assert llvm_ir.read_bytes() == compile("emit-llvm", source).stdout
    assert run([exe], status=7).stdout == b"A"
    assert compile("run", source, status=7).stdout == b"A"

    library = directory / "library.jh"
    library.write_text(LIBRARY)
    client = directory / "client.c"
    client.write_text(C_CLIENT)
    compile("emit-obj", library, "--lib", "-o", obj)
    run([cc, client, obj, "-o", exe], env=tool_env)
    run([exe])

    # Shells report SIGILL as 132. The runner surfaces that status for `run`.
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    for ty, expr, value, expected in [
        ("i32", "a + 1", "2147483647", "-2147483648"),
        ("i64", "a - 1", "-9223372036854775808", "9223372036854775807"),
        ("u64", "a * 2", "9223372036854775808", "0"),
        ("u32", "a + 1", "4294967295", "0"),
    ]:
        source.write_text(
            f"fn f(a: {ty}) -> {ty} {{ {expr} }}\n"
            f"fn main() -> i32 {{ if f({value}) == {expected} {{ 19 }} else {{ 21 }} }}\n"
        )
        checked = compile("run", source, status=132)
        assert checked.stderr == b"panic: integer overflow\n"
        wrapped = compile("run", source, "--release", status=19)
        assert wrapped.stderr == b""

    source.write_text(
        "fn f(a: i32) -> i32 { a +% 1 }\n"
        "fn main() -> i32 { if f(2147483647) == -2147483648 { 19 } else { 21 } }\n"
    )
    assert compile("run", source, status=19).stderr == b""

    # Match patterns whose discriminants share the low 64 bits.
    source.write_text(
        "fn classify(x: u128) -> i32 { match x { 0 => 1, "
        "18446744073709551616 => 2, _ => 3 } }\n"
        "fn main() -> i32 { if classify(0) == 1 && classify(18446744073709551616) == 2 "
        "&& classify(36893488147419103232) == 3 { 0 } else { 1 } }\n"
    )
    assert compile("run", source).stderr == b""

    atomics = Path("tests/ffi/tinyasm_atomic128.jh").read_text()
    wide_atomics = machine == "aarch64" or "cx16" in Path("/proc/cpuinfo").read_text().split()
    for profile in ["", "#![freestanding]\n"]:
        source.write_text(profile + atomics)
        if wide_atomics:
            result = compile("run", source)
            assert result.stdout == b"wide atomics passed\n" and result.stderr == b"", result
        else:
            result = compile("run", source, status=132)
            assert result.stderr == b"panic: 128-bit atomics require CMPXCHG16B\n"

    for path, extra, output, status in [
        ("examples/hello.jh", [], b"Hello, jihoo!\n", 0),
        ("examples/freestanding.jh", [], b"5050\n", 0),
        ("tests/run/numeric_casts.jh", [], b"", 0),
        ("tests/run/int128_runtime_freestanding.jh", [], b"7398245854977381201\n", 0),
        ("tests/run/panic_handler_overflow.jh", [], b"integer overflow\n", 5),
        ("tests/run/dyn_threads_freestanding.jh", [], b"24\n", 0),
        ("tests/run/ffi_aggregates.jh", ["tests/ffi/aggregates.c"], b"C aggregates passed\n", 0),
    ]:
        result = compile("run", path, *extra, status=status)
        assert result.stdout == output and result.stderr == b"", result
    if machine == "x86_64":
        port_tests = compile("test", "compiler/tinyasm/tests.jh")
        assert b"test result: ok." in port_tests.stdout
    debug_info(compile, directory)
    unused_functions(compile, directory)
    block_layout(compile, directory)
    optimized_lowering(compile, directory)
    release_optimizations(compile, directory)
    assert not list(scratch.iterdir())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--sanitizers-only", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="jihoo-tinyasm-test-") as tmp:
        if args.sanitizers_only:
            sanitizers(args.compiler, Path(tmp))
        else:
            test(args.compiler, Path(tmp))


if __name__ == "__main__":
    main()
