# LangArena ports

Eighteen benchmarks of [LangArena](https://github.com/kostya/LangArena)
written in jihoo, following its Rust versions (`rust/src/benchmarks/`):
the same algorithms, data structures, parameters (from its `run.js`) and
checksums, and the same harness: prepare, warm up (a fifth of the
iterations, or the configured number), reset the random generator, then time
the measured iterations. Each program prints `Name: OK in 1.234s` as
LangArena's C harness does, and fails on a wrong checksum.

```sh
python3 benchmarks/langarena/run.py                 # all, best of three
python3 benchmarks/langarena/run.py sort hash       # some files
LANGARENA=../LangArena C_BINS=gcc=../LangArena/c-gcc-bench,clang=../LangArena/c-clang-bench \
    python3 benchmarks/langarena/run.py             # next to its C build
```

The C binaries are LangArena's `c/` built with `make prod` (`-O2`, with its
`deps/` cloned and `uthash`, `pcre2` from Debian's `uthash-dev` and `libpcre2-dev`), once
with `CC=gcc` and once with `CC=clang`. Left out: the benchmarks of libraries
(Base64, JSON, CSV, regular expressions), threads (`Matmul::T4`...), and the
larger programs (compression, graphs, mazes, calculators, text).

## Results

x86_64, WSL2, best of three, 2026-12-03: jihoo from this checkout
(`-O2 --release`, bounds checks on), GCC 16.2.0 and clang 21.1.8 `-O2`.

| benchmark | jihoo | gcc | clang | / gcc | / clang |
| --- | ---: | ---: | ---: | ---: | ---: |
| Binarytrees::Obj | 1.354 | 1.813 | 1.933 | 0.75 | 0.70 |
| Binarytrees::Arena | 0.349 | 0.272 | 0.337 | 1.28 | 1.04 |
| Brainfuck::Array | 0.902 | 0.988 | 0.870 | 0.91 | 1.04 |
| Brainfuck::Recursion | 1.327 | 0.941 | 1.345 | 1.41 | 0.99 |
| Etc::CacheSimulation | 0.607 | 0.567 | 0.584 | 1.07 | 1.04 |
| CLBG::Fannkuchredux | 0.885 | 1.025 | 1.006 | 0.86 | 0.88 |
| Etc::GameOfLife | 1.740 | 1.560 | 1.466 | 1.12 | 1.19 |
| Hash::SHA256 | 0.711 | 0.778 | 0.678 | 0.91 | 1.05 |
| Hash::CRC32 | 0.198 | 1.018 | 0.829 | 0.19 | 0.24 |
| CLBG::Mandelbrot | 0.749 | 0.772 | 0.748 | 0.97 | 1.00 |
| Matmul::Single | 3.295 | 3.115 | 3.055 | 1.06 | 1.08 |
| CLBG::Nbody | 0.771 | 0.779 | 0.762 | 0.99 | 1.01 |
| Etc::Sieve | 1.443 | 1.503 | 1.543 | 0.96 | 0.94 |
| Sort::Quick | 1.121 | 1.075 | 1.013 | 1.04 | 1.11 |
| Sort::Merge | 1.360 | 1.240 | 0.937 | 1.10 | 1.45 |
| Sort::Self | 0.740 | 1.631 | 1.626 | 0.45 | 0.46 |
| CLBG::Spectralnorm | 0.743 | 0.763 | 0.759 | 0.97 | 0.98 |
| Etc::Words | 0.747 | 1.729 | 1.702 | 0.43 | 0.44 |

What the numbers say:

- Most are within 10% of clang, which shares jihoo's backend.
- `Sort::Merge`: clang compiles C's merge loop without a branch (`cmov`);
  jihoo checks `a[k]` in both arms of the comparison, which keeps the
  branch, and it mispredicts on random data. LangArena's Rust has the same
  checks and the same gap.
- `Etc::GameOfLife`: C keeps pointers to the neighbours, the Rust version
  (and this port) `(x, y)` pairs, which take two loads each.
- `Sort::Self` sorts with `t.sort()`, inlined, against C's `qsort`;
  `Etc::Words` uses `Map(str, u32)` with string views as keys, against
  C's copies in uthash. C's `Hash::CRC32` loop is compiled differently, not
  investigated.

Found while porting, and fixed:

- A temporary for an argument (`v.push((x, y))`) had its `alloca` in the
  block of the call, so a loop took more stack each time around and
  `Etc::GameOfLife` crashed (`tests/run/loop_temporary_stack.jh`).
  `llvm.jh` now allocates temporaries in the entry block.
- `Etc::CacheSimulation` was 1.8× C's time. Integers formatted with a
  128-bit division per digit (`__udivti3`) and a `String` for every number;
  decimal now divides in 64 bits by a constant and writes straight to the
  output. `Map` compared every probed key, a load from another allocation
  each; a slot now keeps seven bits of the hash, and a table full of
  deleted slots is rehashed at its size instead of doubled. 1.01 s → 0.61 s.
- `Sort::Quick`: `Vec.swap` checked its indices with signed comparisons
  (`i < 0 || i >= len`) and skipped `i == j` with a branch, four branches
  that the loads of `a[i]` and `a[j]` before it had already decided. It now
  compares unsigned as `index` does, which LLVM removes after those loads,
  and has no `i == j` branch. 1.18 s → 1.09 s (clang: 1.00 s).
- `Etc::GameOfLife` masked every `bool` it read (`and $1`): a load of a
  `bool` is now `trunc nuw`, so LLVM knows the byte is 0 or 1. 1.61 s →
  1.57 s (clang: 1.48 s).

Tried and left out: LLVM's `irce` (inductive range check elimination) in
the function pipeline after the first loop passes, with LICM and a second
`irce` after it, takes both checks out of `Matmul::Single`'s inner loop
(3.28 s → 3.04 s, below clang) but makes `CLBG::Fannkuchredux`, whose loops
run a few times over 32-element arrays, 15% slower.
