# jihoo

A systems programming language that is as fast as C and memory-safe without
lifetime annotations or a garbage collector.

- **Ownership without lifetimes.** Every value has one owner. Functions
  borrow their arguments (`x: T`), borrow them to change them (`inout x: T`)
  or take them (`sink x: T`). Borrows are scoped to a function body, so the
  compiler sees all of them and needs no annotations.
- **No hidden costs.** No GC, no reference counting, no implicit copies of
  anything that owns memory: those move, and `.clone()` copies them.
- **Native code through tinyasm.** jihoo emits x86_64 and aarch64 objects directly.
  The [C benchmarks](benchmarks/versus-c/README.md) include historical timings.
- **Generics at compile time**, as in Zig: `comptime T: type` parameters,
  inferred at calls, with traits as bounds.
- **A standard library written in jihoo** (`Vec`, `String`, `Map`, `Box`,
  sorting, files, processes), with or without libc.

The [documentation](https://jihoo-language.github.io/jihoo2/) is built from
[docs/](docs) and [examples/](examples). See the [roadmap](docs/internals/roadmap.md#next)
for the next steps.

```jihoo
enum Expr {
    Num(i64)
    Add(Box(Expr), Box(Expr))
}

fn eval(e: Expr) -> i64 {
    match e {
        Num(n) => n
        Add(a, b) => eval(a) + eval(b)
    }
}

fn main() {
    var counts = Map(String, i64).new()
    for w in "a b a".split(" ") {
        match counts.get_mut(w) {
            Some(n) => n += 1
            None => {
                counts.insert(w.to_string(), 1)
            }
        }
    }
    println(counts["a"])                                        // 2
    println(eval(Expr.Add(Box.new(Expr.Num(2)), Box.new(Expr.Num(3)))))  // 5
}
```

```jihoo
fn main() {
    var v = Vec(i64).new()
    v.push(1)
    for x in v {
        v.push(x)   // error: `v` is changed here while it is borrowed
    }
}
```

## Install

The [Linux releases](https://github.com/jihoo-language/jihoo2/releases)
include the compiler and its standard library for x86_64 and aarch64.
Starting with 0.6.0, add the archive's `bin/` directory to your `PATH` and
run `jihoo --version`. Keep `share/jihoo/` under the same prefix so the
compiler can find its library. The native `jihoo` compiler runs on glibc
Linux and links ordinary programs itself. The archive also includes
`jihoo-static` for Linux without glibc, a WASI compiler and the optional
`jihoo-compat` driver for LLVM users.

## Build from source

A Linux checkout includes both seed archives and their SHA-256 pins.
`./dev` verifies and extracts the host seed offline. It needs Bash, GNU
coreutils, tar, gzip, awk, util-linux (`flock`, `taskset`) and the glibc
runtime. The commands below need no development headers, startup objects,
C compiler, external linker, LLVM or Python.

```sh
./dev check examples/hello.jh        # use the bundled seed
./dev                                # build or reuse out/dev-jihoo
out/dev-jihoo run examples/hello.jh
./dev test tests/run/basics.jh       # one exact case
./dev test basics                    # all cases with this file stem
```

Runs share about half of one CPU by default. Use `./dev --fast` to remove
pauses. `./dev test` selects cases affected since the last passing local
run. It selects the whole local set on the first run. Use `./dev test --list`
to preview the selection. Linked C fixtures require `cc`. See
[Testing](docs/internals/testing.md#focused-local-feedback) for the cache,
CPU controls, suite dependencies and validation commands.

### Self-hosting

```sh
./dev --fast bootstrap
out/jihoo run examples/hello.jh
out/jihoo build --freestanding --release compiler/main.jh -o out/jihoo-static
out/jihoo-static run --freestanding examples/hello.jh
```

The seed and every bootstrap stage use the built-in Linux linker by
default. Stages 2 and 3 must be byte-identical before `./dev` publishes
`out/jihoo`. To install it, copy `out/jihoo` to `bin/jihoo` and the checkout's
`lib/` to `share/jihoo/lib/` under the same prefix.

The new compiler uses tinyasm and the built-in Linux linker. Ordinary
Linux programs and standalone UEFI images need no external compiler or
linker. With [`JIHOO_LINKER=tinyasm`](docs/reference/command-line.md#the-tinyasm-backend)
the UEFI linker also accepts simple x86-64 COFF assembly objects.
The static compiler uses Linux system calls. Both compilers can
produce [WebAssembly](docs/language/webassembly.md) directly.

### Optional LLVM compatibility

Run `./dev compat` for `out/jihoo-compat` and its `out/jihoo-llvm` alias.
Install them next to `jihoo` to use `emit-llvm`, `--keep-ll`, explicit LLVM
or clang backends, and external WebAssembly linking. The alias selects
LLVM 23 by default. Generating textual IR only needs the driver. Compiling
through the LLVM C API also needs libLLVM 23 and a linker driver. Mixed
C and UEFI builds use a COFF toolchain. See the
[command line](docs/reference/command-line.md#environment).

## Layout

| path | what |
|------|------|
| `compiler` | parser, type checker, MIR, borrow checker, compiler service, tinyasm and direct WebAssembly backends |
| `kernel` | [Standalone dependent type checker](docs/internals/dependent-kernel.md), [higher inductive types](docs/internals/higher.md) and proofs in Lean |
| `extras/llvm` | optional LLVM IR writer, C API and clang drivers |
| `dev`, `scripts/*.jh` | offline seed launcher, local build and test selection |
| `lib/std` | the standard library, in jihoo |
| `lib/gpu` | opt-in Vulkan compute and SPIR-V for quantum circuits on Linux |
| `bootstrap` | checksum-pinned release archives used as the self-hosting seed |
| `tests/run`, `tests/fail` | programs and their expected output or error; `tests/runner.jh` runs them |
| `examples` | example programs, which the website shows |
| `benchmarks` | backend, iterator fusion and [versus C](benchmarks/versus-c/README.md) benchmarks, with recorded measurements |
| `docs` | the documentation, one Markdown file per page |
| `site` | the website ([site/README.md](site/README.md)) |

## Status

The [latest release](https://github.com/jihoo-language/jihoo2/releases/latest)
includes Linux downloads for x86_64 and aarch64 with SHA-256 checksums.

jihoo2 continues [jihoo](https://github.com/jihoo-language/jihoo)'s development
after 0.5.0, with versions starting again at 0.1.0
([release history](docs/internals/roadmap.md#completed-milestones)).
0.2 adds to 0.1 the library ordinary programs reach for first (`Map`
iteration, `Set`, iterator adapters, `Option` and `Result` combinators,
string methods, correctly rounded `parse_float`), "did you mean" notes and
notes on Rust's syntax in diagnostics, and a fix for `sink` parameters moved
on only some paths,
which were not dropped on the others. 0.2.1 fixes two holes in borrow
checking that 0.2.0 had: a part of a view (`s[a..b]`) and a slice of an
array carried no loans, so they could outlive what they point into. 0.3.0
builds with LLVM 23 instead of LLVM 21; its language and library are
0.2.1's. It keeps jihoo's 0.1
rewrite, which broke compatibility with everything
before it ([why](docs/internals/redesign.md)), with a self-hosted compiler
and checking, testing, diagnostic and formatting tools. The compiler can
now build itself as a static Linux executable. It supports native (libc) and
freestanding (no libc, static) programs for x86_64 and aarch64 Linux, and
[UEFI applications](docs/language/profiles.md#uefi) (PE32+ images) for
both machines. [WebAssembly](docs/language/webassembly.md) commands and
libraries use `--target wasm32` with WASI Preview 1. Standalone modules
need no external toolchain. The compiler can
[run and rebuild itself inside WASI](docs/internals/self-hosting.md#webassembly).

```sh
out/dev-jihoo build --target wasm32 examples/hello.jh -o out/hello.wasm
node scripts/wasi.cjs out/hello.wasm
```

The [compiler service](docs/reference/command-line.md#compiler-service)
reuses parsed modules across jobs and the last checked MIR or semantic
diagnostic for unchanged inputs. The local runner batches compilation and
reuses eligible passing tests. Use `JIHOO_THREADS` to cap worker counts.
The optional LLVM driver can also reuse objects with `JIHOO_CACHE_DIR`.
[Compiler options](docs/reference/command-line.md#compiler-caches) ·
[Incremental tests](docs/internals/testing.md#incremental-local-runs)

Integer [range loops](docs/language/data.md#loops) now accept `lo..=hi`
to include both ends, even when `hi` is the type's maximum. `inline for`
and reversible functions accept this spelling too.

The [standalone kernel](docs/internals/dependent-kernel.md) checks
dependent functions, pairs, paths and cube boundaries in a separate
Lean project. Its proofs cover erasure and the specialization of
three-input Boolean functions to bitwise expressions. Ordinary Jihoo
builds have no dependency on Lean. The [groupoid model](docs/internals/kan.md)
also supports transport, path composition and univalence for sets.
Use [path files](docs/internals/path-files.md) to check reversible paths
and generate ordinary Jihoo functions for three arrays of words.

The [higher checker](docs/internals/higher.md) supports dependent paths,
Glue, transport and higher inductive declarations. It checks a proof of
univalence at arbitrary universe levels, including for types with
nontrivial higher paths. Try `./kernel/higher kernel/samples/circle.sexp`.
The examples include [the fundamental group of the circle](kernel/samples/winding.sexp),
pushouts, set quotients and a
[universe loop specialized to Jihoo code](docs/internals/higher.md#generating-jihoo-code).
`./kernel/replay` verifies the [univalence theorem](kernel/Examples/Univalence.lean)
with Lean and Nanoda. Cubical Agda can independently replay the examples.

[Certified slice extents](docs/language/extents.md) use shape guards and
unsigned coordinate cuts to check `extent_at` and `extent_slice` at compile
time. The opt-in `std.extent` module provides matrix, partition and tensor
helpers.

Functions marked `#[reversible(inv)]` synthesize an ordinary callable
inverse. The reversible subset supports integer updates, whole-value
swaps of owned state, and a `sink` slot threaded through paired calls
and the result. The compiler checks for surviving drops in both
directions. [Reversible functions](docs/language/reversible.md)

`#[erasure(budget, record, undo)]` enumerates small scalar function domains
and generates undo with the exact minimum number of extra bits for each
output. An eight-channel telemetry frame needs zero bits when all channels
are clear and 13 when all report alarms. A zero-bit budget certifies
injectivity. [Exact erasure budgets](docs/language/erasure.md)

`std.quantum` records unitary circuits for the threaded CPU simulator and
the optional hardware Vulkan backend in `lib/gpu/`. The Vulkan backend
uses `f32` by default and supports `f64` on devices with `shaderFloat64`.
Run `scripts/gpu_check.sh` on a discrete or integrated GPU to compare
both simulators and benchmark up to 24 qubits.
[Quantum circuits and Vulkan execution](docs/language/quantum.md)

`std.stabilizer` simulates Clifford circuits on thousands of qubits with
bit-packed tableaux. It checks projective Clifford equivalence exactly,
canonicalizes stabilizer states, and enumerates the one- and two-qubit
Clifford groups. [Clifford circuits and stabilizers](docs/language/stabilizer.md)

`std.tcount` extracts and synthesizes phase-polynomial blocks of Clifford+T
circuits. It minimizes the T-count of blocks on up to five wires with exact
punctured Reed–Muller decoding and uses TODD on larger blocks.
[Phase polynomials and T-count optimization](docs/language/tcount.md)

`std.gridsynth` synthesizes exact one-qubit Clifford+T circuits with minimum
T-count. It also approximates Z rotations through `1e-8` using Ross–Selinger
grid search, with exact matrix and `CpuSim` verification.
[Exact single-qubit synthesis and Z rotations](docs/language/gridsynth.md)

`std.zx` reduces quantum circuits with ZX-calculus graph rewrites and
extracts executable circuits using binary Gaussian elimination. It also
discovers one- and two-wire rewrite rules with an e-graph and verifies
them on `CpuSim`. [ZX-calculus rewriting and circuit extraction](docs/language/zx.md)

`std.qec` completes the eight-step reversible and quantum compilation
ladder. It includes rotated surface codes with exact Blossom decoding,
logical ZZ lattice surgery, a 15-to-1 Reed–Muller distillation factory,
and an ASL data bridge for toric and planar stabilizer codes.
[Error correction and the ASL bridge](docs/language/qec.md)

`std.pebble` plans clean XOR computations with Bennett reversible chain
pebbling and reverse adjoint sweeps with Revolve binomial checkpointing.
Plans can be built at run time or materialized as static action slices at
compile time, and `RevolveStream` streams optimal schedules on the stack under
`#[no_alloc]`. [Pebbling and checkpointing](docs/language/pebbling.md)

`#[adjoint(name)]` and `#[adjoint(name, C)]` synthesize `#[no_alloc]`
reverse-mode VJP companions in MIR: zero checkpoints for bit-exact signed
permutations and reverse-dead linear accumulators, and stack-only Revolve
checkpointing via `std.pebble.RevolveStream` for nonlinear stateful loops.
[Reverse-mode automatic differentiation](docs/language/adjoint.md)

Experimental observer-indexed history types ask how two resource schedules
can be told apart. `history.Observe(H, S)` computes the final observation
at a slot. `history.Separation(H, K, S)` computes the fewest ordered samples
that can distinguish the schedules, yielding results such as `Apart(3)`.
The checker validates reads and transfers throughout both histories.
[Observer-indexed history types](docs/language/observed-histories.md)

Experimental graph divisor types describe placements related by local
exchanges. On a triangle a single credit at one vertex and a single credit
at its neighbor have different types, while three at either vertex have
the same class. The compiler computes that minimum of three as a type.
[Graph divisor types](docs/language/divisor-classes.md)

Ordinary modules can compute a type by matching another type against the
equations of a closed type family. For example, `Dual(Client)` derives the
server side of a protocol, including the payload and order of its replies.
The result uses the layout and move rules of the type it reduces to.
[Closed type families](docs/language/type-families.md)

The compiler uses its own threads: it elaborates, infers borrow effects and
checks borrows one function per thread, the costliest first, and emits
large programs in parallel code generation units, with the same output as
one thread. With 8 CPUs, jihoo 0.3.0 took 0.53 s to check itself and 15.2 s
for a full `-O2` build, down from 17.0 s and 36.8 s in jihoo 0.2.1
([phase timings](docs/reference/command-line.md#phase-timings),
[roadmap](docs/internals/roadmap.md#4-parallel-compilation-03)).

Done: ownership with moves, destructors and drop flags; borrowing with
parameter conventions, projections and views, checked by a separate borrow
kernel; integers up to 128 bits; structs, enums, tuples, arrays, slices;
`match` with exhaustiveness, `|` patterns that bind names, `let ... else`,
and `match`es that are views of the borrowed parts they give; generics
with inference; traits with default
methods and generic impls; closures that borrow, `comptime` closures
that inline, and `move fn` closures that own their captures without
allocating, returned as `-> impl Iterator` or `-> impl fn(A) -> R`; `Option`, `Result` and `?`; `unsafe` pointers, `static`
globals, C functions and callbacks (including structs by value, 128-bit
integers and variadic function pointers on both targets), dynamic libraries
(`std.ffi`), system calls, atomics and volatile accesses for device
registers; [panic handlers](docs/language/errors.md#panic-handlers) for
library objects that another operating system links, and
[kernel code generation](docs/language/profiles.md#kernel-code-generation)
without the red zone or vector registers; the standard library,
including running other programs.

[Compile-time evaluation](docs/language/comptime.md) runs ordinary functions
and blocks in a separate MIR interpreter for `const` values, `comptime`
expressions, array lengths and compile-time arguments. It supports loops,
recursion, aggregates and the heap: `Vec`, `String`, `Map` and destructors
work, and a `String` or `Vec` result becomes a static `str` or slice.
External calls remain unavailable during evaluation.
[`--comptime-report PATH`](docs/reference/command-line.md#compile-time-resource-reports)
records evaluator steps, cumulative allocations and per-function costs;
failures report resource use and the originating compile-time obligation.

[Effect attributes](docs/language/effects.md) are checked on elaborated MIR
after ownership checking. `#[no_alloc]` rules out allocation and
`#[no_panic]` rules out panic checks and traps through the call graph.
Certified slice accesses can be used in functions marked `#[no_panic]`.

`std.modint` has the integers modulo `N`, and `Box.map` rewrites a value
in its own allocation. [Benchmarks against C](benchmarks/versus-c/README.md)
compare with clang and GCC on the programs Ruach and Shalem use.

Buffered UTF-8 input (`std.io.BufRead`, `StrReader`, `BufReader`) and
Unicode scalar decoding/iteration (`std.utf8`) support streaming parsers.
[`std.os`](docs/reference/standard-library.md#files-and-errors) reports
failures as an errno-based `os.Error`, which `std.fs` and `std.process`
also return, and reads and writes bytes with one system call each, so
partial operations, the end of input, interrupted calls and nonblocking
readiness are explicit, in both profiles.
[`std.fmt`](docs/reference/standard-library.md#formatting) formats several
values with patterns such as `"{:>8.2} {:#x}"`, checked while compiling
when they are literals ([`#[literal_check]`](docs/language/comptime.md#checking-literal-arguments)),
and floats print the shortest text that reads back as the same value.
The borrow kernel infers argument escape effects for direct calls, including
recursive functions, so methods on views keep only the borrows they can
actually retain; unknown calls and raw memory effects remain conservative.

[Reflection](docs/language/reflection.md): `inline for` and `inline if`
unroll and select code at compile time, and builtins name a type's fields
and variants. `#[derive(Clone, Eq, Ord, Hash, Show, Default)]` is library code
written with them, in `std/derive.jh`, and keeps privacy.

[Threads](docs/language/threads.md): `std.thread.scope`, `join`, `each`, `map` and
`each_mut` run work on several threads that borrows what the caller owns,
in native and freestanding programs; the `_uneven` forms hand out one item
at a time, for work of very different sizes.
Scopes start any number of workers, collect results with `handle.join()`
and join every remaining worker before the body's locals go away.
The borrow rules and a compile-time check of the closures rule out data
races. `std.sync.Atomic`, `Mutex`, `Channel` and `Once` are shared through
plain borrows.

[Data by index](docs/language/data-oriented.md): `std.arena` has typed ids
and arenas, generational handles and pools, and `Soa(T)`, a
struct-of-arrays vector that reflection lays out from `T`'s fields.

[Closed monotone arena worlds](docs/language/worlds.md) give a function
one append-only arena per call. Branded IDs stay valid through buffer
growth and support bounds-check-free lookup even after being loaded
from a container.

[Dynamic dispatch](docs/language/dyn.md): `dyn Trait` values own a value of
any type with the trait and call it through a table of functions;
`dyn fn` closures own what they capture, so they can be returned and
stored.

[Iterator pipelines](docs/language/iterators.md) compose `map`, `filter`,
`take`, `zip` and `fold` without intermediate collections. Callback types
are inferred, and compile-time closures can be named, captured and forwarded.
Supported pipelines also run in the compile-time interpreter.

Tinyasm emits native objects without loading LLVM. Plain native and freestanding Linux
builds use the in-process ELF linker unless a linker is configured.
For freestanding executables, [`JIHOO_ELF_BASE`](docs/reference/command-line.md#the-tinyasm-backend)
sets the load address when the target reserves low memory.
[`jihoo build --target kaguya`](docs/reference/command-line.md#native-kaguyaos-programs)
links a native x86-64 KEF executable with the kaguyaOS runtime object.
With the optional driver, `JIHOO_BACKEND=llvm` selects LLVM 23's C API, with loop and SLP
vectorization at `-O2`/`-O3`. `JIHOO_BACKEND=clang` selects the IR-file
pipeline. [Backend benchmarks](docs/internals/testing.md#backend-performance)
compare compilation time and generated program speed.
[Compilation baselines](docs/internals/testing.md#compilation-time-and-memory)
measure checking and full compilation of the compiler and compile-time
generation workloads, with elapsed time and peak memory, and compare them
with a recorded report.

The compiler is written in jihoo and
[self-hosted](docs/internals/self-hosting.md). It reproduces its own native
executable byte for byte. The Rust compiler that first bootstrapped it
is in the history up to v0.1.1.

Errors come several per run, in source order, with notes on where a
moved value went and where a conflicting borrow started.

[`jihoo check`](docs/reference/command-line.md#checking-without-code-generation)
checks types, moves, borrows and compile-time obligations without generating
code or requiring LLVM or a linker. `--lib` checks modules without `main`.
`--error-format=json` reports source errors with byte ranges and related
notes for editor integration, and every other failure (usage, files, the
backend and linker) in the same document; text remains the default.
[`jihoo fmt`](docs/reference/command-line.md#source-formatting) formats
source files while preserving comments, literals and meaningful line breaks.
Long argument, parameter and field lists, one-line blocks and `match`es
wrap at a soft width of 100 byte columns, and longer expressions break
after their loosest operators; `--width N` adjusts it. `--check` checks layout without printing
formatted source and `--write` rewrites files, including every `.jh` file in
the directories given. The output is reparsed and must retain the same syntax tree.

[`-g`](docs/reference/command-line.md#debug-information) writes DWARF line
tables, so gdb, lldb, perf and valgrind name the source line of each
frame and instruction, and every variable with its type and scope; gdb
shows `str`, `String`, `Vec`, slices and `Map` by their contents.
[`--sanitize=address|thread`](docs/reference/command-line.md#sanitizers)
instruments a native program for memory errors or data races. Tinyasm
links the sanitizer runtime with the host C driver, including GCC.

[`jihoo lsp`](docs/reference/command-line.md#language-server) is a language
server built on the same checking and diagnostics: errors in unsaved
documents, go to definition and hover (members by the type the compiler
resolved), references, rename (refused when the renamed program would not
check), completion of names and members, signature help, highlights,
inferred types as inlay hints, a quick fix for `let` bindings that are
changed, document outlines and formatting.

The next work is application-driven library development and using newer
language features in the compiler as the seed gains them.
[Roadmap](docs/internals/roadmap.md) · [Bootstrap seed](bootstrap/README.md)
