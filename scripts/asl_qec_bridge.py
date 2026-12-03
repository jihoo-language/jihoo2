#!/usr/bin/env python3
"""Compare the std.qec snapshots with a sibling ASL checkout."""

import argparse
import ast
from fractions import Fraction
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


REPO = Path(__file__).resolve().parents[1]
C2 = """rvgroup G[2];
rvdwcoeff P[G,2];
rvdouble T[P](rvPostnikovK[P]);
let k=rvPostnikovCochain[P,3]{1};
rvdouble D[P](k);
"""
CASES = (
    ("toric_data", "T", (0, 1, 2, 3), {"rough": "0", "smooth": "0,1"}),
    ("double_semion_data", "D", (0, 2, 3, 1), {"electric": "0"}),
    ("twisted_z3_data", "D", tuple(range(9)), {"electric": "0"}),
)


def require(condition, context, expected, actual):
    if not condition:
        raise ValueError(f"{context}: expected {expected!r}, got {actual!r}")


def compare(context, expected, actual):
    require(expected == actual, context, expected, actual)


def snapshot(library, name):
    body = library.split(f"pub fn {name}() -> AnyonData {{", 1)[1].split("\n}", 1)[0]
    records = [ast.literal_eval(line.strip().removesuffix(",")) for line in body.splitlines()
               if line.strip().startswith('"')]
    return [record.split() for record in records]


def pairs(line, double):
    prefix = f"RVDouble({double}){{"
    require(line.startswith(prefix) and line.endswith("}"), "fusion output", prefix, line)
    return ast.literal_eval(line[len(prefix):-1])


def terms(tokens, separator):
    return [tuple(map(int, token.split(":"))) for token in tokens.split(separator)]


def root_power(conductor, exponent):
    """Reduce z^exponent in the ASL power basis for these snapshots."""
    modulus = {4: [1, 0, 1], 9: [1, 0, 0, 1, 0, 0, 1]}[conductor]
    coefficients = [0] * exponent + [1]
    for i in range(exponent, len(modulus) - 2, -1):
        high = coefficients[i]
        for j, coefficient in enumerate(modulus):
            coefficients[i - len(modulus) + 1 + j] -= high * coefficient
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def verify(binary, scratch, library, spec, source):
    name, double, permutation, subgroups = spec
    rows = snapshot(library, name)
    compare(f"{name} exchange version", ["asl-double", "1"], rows[0])
    _, order, conductor, count = rows[1]
    order, conductor, count = map(int, (order, conductor, count))
    compare(f"{name} sector count", count, len(permutation))
    queries = [f"rvDoubleData[{double}];"]
    for a in permutation:
        queries.append(f"rvDoubleSector[{double},{a}];")
        for b in permutation:
            queries.extend((f"show rvDoubleS[{double},{a},{b}];",
                            f"show rvDoubleFuse(rvDoubleBasis[{double},{a}],rvDoubleBasis[{double},{b}]);"))
    for index, subgroup in enumerate(subgroups.values()):
        queries.extend((f"rvdoubleboundary QecB{index}[{double}]{{{subgroup}}};",
                        f"show rvDoubleCondensate[QecB{index}];"))

    program = scratch / f"{name}.asl"
    program.write_text(source + "\n" + "\n".join(queries) + "\n", encoding="utf-8")
    output = subprocess.run([binary, program], check=True, text=True, stdout=subprocess.PIPE)
    # The C3 fixture runs its own assertions and prints a few diagnostics first.
    expected_lines = 1 + count * (1 + 2 * count) + len(subgroups)
    lines = iter(output.stdout.splitlines()[-expected_lines:])
    data = next(lines)
    header = re.match(r"rvDoubleData\[\w+\] = group_order=(\d+), conductor=(\d+), simples=(\d+),", data)
    require(header is not None and data.endswith("modular_relations=true"),
            f"{name} ASL data", "certified double", data)
    actual_order, asl_conductor, actual_count = map(int, header.groups())
    compare(f"{name} ASL order and count", (order, count), (actual_order, actual_count))
    compare(f"{name} conductor divides ASL's conductor", 0, asl_conductor % conductor)
    scale = asl_conductor // conductor
    remap = {old: new for new, old in enumerate(permutation)}

    for i, old in enumerate(permutation):
        line = next(lines)
        match = re.fullmatch(rf"rvDoubleSector\[{double},{old}\] = flux=(\d+), dimension=(\d+),"
                             r" radical_phases=\[.*\], dual=(\d+), twist=(\d+)", line)
        require(match is not None, f"{name} sector {i}", "ASL sector report", line)
        flux, dim, dual, twist = map(int, match.groups())
        _, sector, _, f, d, exp, dual_id = rows[2 + i]
        compare(f"{name} sector {i}", (i, flux, dim, twist, remap[dual]),
                (int(sector), int(f), int(d), int(exp) * scale, int(dual_id)))
        s_row = rows[2 + count + i][2:]
        f_row = rows[2 + 2 * count + i][2:]
        for j, (entry, product) in enumerate(zip(s_row, f_row, strict=True)):
            num, exp = map(int, entry.split(":"))
            s_line = next(lines)
            match = re.fullmatch(rf"RVCycloQ\({asl_conductor}\)\{{(\[.*\]) / (\d+)\}}", s_line)
            require(match is not None, f"{name} S[{i},{j}]", "ASL cyclotomic rational", s_line)
            expected = [Fraction(num * c, order) for c in root_power(asl_conductor, exp * scale)]
            actual = [Fraction(c, int(match[2])) for c in ast.literal_eval(match[1])]
            compare(f"{name} S[{i},{j}]", expected, actual)
            actual = sorted((remap[k], m) for k, m in pairs(next(lines), double))
            compare(f"{name} fusion[{i},{j}]", terms(product, ","), actual)

    boundaries = {row[1]: terms(" ".join(row[2:]), " ") for row in rows[2 + count * 3:]}
    actual = {boundary: sorted((remap[k], m) for k, m in pairs(next(lines), double))
              for boundary in subgroups}
    compare(f"{name} condensates", boundaries, actual)
    print(f"{name}: ASL sectors, twists, modular S, fusion and condensates agree")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--asl-dir", type=Path, default=REPO.parent / "asl")
    parser.add_argument("--asl-bin", type=Path, help="use an existing ASL interpreter")
    args = parser.parse_args()
    fixture = args.asl_dir / "examples" / "twisted-drinfeld-double.asl"
    if not fixture.is_file():
        if args.asl_dir != REPO.parent / "asl":
            parser.error(f"ASL example missing at {fixture}")
        print(f"ASL example missing at {fixture}. Skipping optional comparison.")
        return
    library = (REPO / "lib" / "std" / "qec.jh").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="asl-qec-") as tmp:
        scratch = Path(tmp)
        binary = args.asl_bin
        if binary is None:
            candidates = [args.asl_dir / "target" / profile / "asl" for profile in ("release", "debug")]
            binary = next((candidate for candidate in candidates if candidate.is_file()), None)
        if binary is None:
            cargo = shutil.which("cargo")
            if cargo is None:
                parser.error("install Cargo or supply an ASL interpreter with --asl-bin")
            target = scratch / "target"
            subprocess.run([cargo, "build", "--offline", "--manifest-path", args.asl_dir / "Cargo.toml",
                            "--target-dir", target], check=True)
            binary = target / "debug" / "asl"
        for case in CASES:
            source = fixture.read_text(encoding="utf-8") if case[0] == "twisted_z3_data" else C2
            verify(binary.resolve(), scratch, library, case, source)


if __name__ == "__main__":
    main()
