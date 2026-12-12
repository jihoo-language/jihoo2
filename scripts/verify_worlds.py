#!/usr/bin/env python3
"""Verify checked indexing and unchecked branded projection in unoptimized dumps."""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path


def function(text, heading):
    match = re.search(rf"^{heading}[^\n]*\{{\n(.*?)^\}}", text, re.MULTILINE | re.DOTALL)
    if match is None:
        raise AssertionError(f"missing function matching {heading}")
    return match[1]


def lookup(mir, llvm, name, projections, calls, mutable=False):
    body = function(mir, rf"fn {name}\(")
    borrow = r"&mut " if mutable else r"&"
    assert len(re.findall(rf"{borrow}\(\*_\d+\)\.WorldElem\(_\d+\)", body)) == projections, body
    assert len(re.findall(r"\bcall ", body)) == calls, body
    assert not re.search(r"\b(assert|switch)\b|panic|WorldBuffer", body), body

    if llvm is None:
        return
    ir = function(llvm, rf'define [^\n]*@"main\.{name}_')
    assert len(re.findall(r"\bzext i32 .+ to i64", ir)) == projections, ir
    assert len(re.findall(r"\bmul i64\b", ir)) == projections, ir
    assert len(re.findall(r"getelementptr .* i64 %", ir)) == projections, ir
    assert len(re.findall(r"\bcall\b", ir)) == calls, ir
    assert not re.search(r"\b(icmp|fcmp|load i64|br i1)\b|panic|llvm\.assume", ir), ir
    if calls:
        assert re.search(r"call .*std\.vec\.Vec_WorldId_.*\.index\.", ir), ir
        assert re.search(r"call [^\n]+\n(?:[^\n]+\n)*?\s*%\w+ = load i32", ir), ir


def checked_index(mir, llvm, element_mir, element_llvm):
    body = function(mir, rf"fn Vec\({element_mir}\)\.index ")
    assert "switch " in body and 'index out of bounds' in body, body
    if llvm is None:
        return
    ir = function(llvm, rf'define [^\n]*@"std\.vec\.Vec_{element_llvm}\.index\.')
    assert "load i64" in ir and "icmp uge i64" in ir and "br i1" in ir and "panic" in ir, ir


def native(compiler, source, flags, target):
    # The direct world projections have no runtime dependencies. For a
    # nested lookup only the ordinary Vec index may call a checked helper.
    with tempfile.TemporaryDirectory(prefix="jihoo-worlds-") as tmp:
        obj = Path(tmp) / "worlds.o"
        subprocess.run([compiler, "emit-obj", *flags, "--target", target, source, "-o", obj],
                       env=dict(os.environ, JIHOO_BACKEND="tinyasm"), check=True)
        symbols = subprocess.check_output(["readelf", "-Ws", obj], text=True, env=dict(os.environ, LC_ALL="C"))
        relocations = subprocess.check_output(["readelf", "-Wr", obj], text=True, env=dict(os.environ, LC_ALL="C"))
    section = relocations.partition("Relocation section '.rela.text'")[2].split("\n\n")[0]
    edges = [(int(offset, 16), name) for offset, name in re.findall(
        r"^([0-9a-f]+)\s+\w+\s+R_\w+\s+\w+\s+([\w.$]+)", section, re.MULTILINE)]

    def references(pattern):
        functions = re.findall(rf"^\s*\d+: ([0-9a-f]+)\s+(\d+) FUNC\s+\w+\s+\w+\s+\d+ {pattern}\.\d+$",
                               symbols, re.MULTILINE)
        assert len(functions) == 1, (pattern, functions)
        address, size = functions[0]
        start = int(address, 16)
        return [symbol for offset, symbol in edges if start <= offset < start + int(size)]

    for name in ("read_world", "write_world"):
        assert references(rf"main\.{name}_world_\d+_") == [], (name, target)
    for pattern, callee in [(r"main\.read_edge_world_\d+_", r"Vec_WorldId_\d+__"),
                            (r"std\.arena\.Arena_i64_\.index", "Vec_i64_")]:
        calls = references(pattern)
        assert len(calls) == 1 and re.fullmatch(rf"std\.vec\.{callee}\.index\.\d+", calls[0]), calls
        checked = references(rf"std\.vec\.{callee}\.index")
        assert any(".panic." in name for name in checked), checked


def verify(compiler, release, compat):
    source = Path(__file__).resolve().parent.parent / "tests/run/worlds_mir.jh"
    flags = ["-O0", *(["--release"] if release else [])]
    mir = subprocess.check_output([compiler, "emit-mir", *flags, source], text=True)
    for target in ("x86_64", "aarch64"):
        native(compiler, source, flags, target)
    llvm = subprocess.check_output([compiler, "emit-llvm", *flags, source], text=True) if compat else None

    lookup(mir, llvm, "read_world", 1, 0)
    lookup(mir, llvm, "write_world", 1, 0, mutable=True)
    lookup(mir, llvm, "read_edge", 2, 1)
    ordinary = function(mir, r"fn Arena\(i64\)\.index ")
    assert "call Vec(i64).index(" in ordinary, ordinary
    if llvm is not None:
        ordinary_ir = function(llvm, r'define [^\n]*@"std\.arena\.Arena_i64_\.index\.')
        assert re.search(r'call ptr @"std\.vec\.Vec_i64_\.index\.', ordinary_ir), ordinary_ir
    checked_index(mir, llvm, r"WorldId\(\d+\)", r"WorldId_\d+__")
    checked_index(mir, llvm, "i64", "i64_")
    mode = "--release" if release else "debug"
    print(f"{mode} -O0 MIR, x86_64 and aarch64 objects" + (", LLVM IR" if compat else "") + " passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", nargs="?", default="out/dev-jihoo")
    parser.add_argument("--llvm", action="store_true", help="also check the optional LLVM IR")
    args = parser.parse_args()
    for release in (False, True):
        verify(args.compiler, release, args.llvm)


if __name__ == "__main__":
    main()
