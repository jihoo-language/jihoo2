# Testing

## Focused local feedback

For normal iteration, run the smallest set that covers the edit. A
documentation-only edit needs no compiler build or tests.

```sh
./dev check examples/hello.jh
./dev
./dev test tests/run/basics.jh tests/fail/borrow_mut_twice.jh
./dev test basics
./dev test --list
./dev test
```

The [launcher](../../dev) runs on x86_64 and aarch64 Linux. It checks
the [bundled seed](../../bootstrap/README.md) and builds a small
[Jihoo manager](../../scripts/dev.jh) using the archive's standard
library. The checkout includes everything specific to jihoo. Host tools
are Bash, GNU coreutils, util-linux (`flock` and `taskset`), awk, tar,
gzip and the glibc runtime. The bundled seed has its own Linux linker.
Install `cc` for C inputs. Ordinary dev commands work offline without
external build tools, LLVM or Python. The old `python3 scripts/dev.py` entry
point forwards arguments to the same launcher.

| Command | Work performed |
| --- | --- |
| `./dev check [FILE...]` | Check with the seed. The default file is `compiler/main.jh`. |
| `./dev` | Prepare `out/dev-jihoo` only. |
| `./dev test PATH...` | Run those exact cases. The `test` word is optional before explicit `.jh` paths. |
| `./dev test basics` | Match the exact file stem, including both `tests/run/basics.jh` and `tests/test/basics.jh`. |
| `./dev test` | Run affected local cases since the last successful selection. A missing baseline selects all local cases. |
| `./dev test --list` | Print one selected path per line without advancing the baseline. |
| `./dev test --all` | Run the entire local set without using the pass cache. |
| `./dev test --suite fail` | Use the verified self-hosted compiler for the named suite. Repeat `--suite` to combine suites. |
| `./dev test --full` | Run all native suites uncached, including the backend and self-hosting checks. |

Local cases are direct `.jh` files in `tests/run/`, `tests/test/`,
`tests/fail/` and `examples/`, plus library files with `#[test]` functions.
Use canonical checkout-relative paths. The selector rejects symlinks and
special files. Case names deduplicate in request order. Explicit cases use
the [runner cache](#incremental-local-runs) and leave the affected baseline
alone. Use suites for compiler unit tests, LSP, formatting, cross-target
comparisons, UEFI and other integration checks.

A local case that reads a fixture at run time can declare its checkout-relative
path on a `// input: tests/run/data/sample.txt` line. Use one line per file.
This gives the affected-case selector the dependency even though the fixture
is outside the import graph. Keep such cases out of `tests/cache-pure.txt`.

### Slice bounds

Run `out/dev-jihoo test compiler/extent.jh` to check the extent solver
against small matrix dimensions and invalid shape constraints. Use
`./dev test tests/run/extents.jh tests/run/extents_mir.jh` to check
the library and generated code.

### Standalone type checker

For changes in `kernel/`, run `./kernel/replay` to build the
[dependent type checker](dependent-kernel.md#recheck-the-proofs), run its
tests and recheck its proofs. This uses a separate Lean toolchain.
The Jihoo test runner has no dependency on it.
For changes to word specialization or the Jihoo printer,
[`./kernel/bench --check-only`](dependent-kernel.md#native-comparison)
compares the generated loops with a C oracle. Use `--llvm` to also
check the optional backend.

### CPU budget

Commands hold a per-checkout lock. By default the launcher uses one CPU
from the inherited affinity mask and lowers scheduling priority. Once
the manager starts, `--quiet` runs its worker process group for about
50 ms and pauses it for a comparable interval. This gives a sustained
CPU-bound job about half a core. Short jobs and initial seed extraction
and manager compilation can burst above that rate. The supervisor sleeps
between signals. It resumes and terminates the group on interruption.
Limiting CPU share can double elapsed time. Avoiding unnecessary jobs
and sharing frontend work reduce CPU seconds.

```sh
./dev --quiet test basics
./dev --fast test basics
JIHOO_THREADS=2 ./dev test basics
```

`--fast` removes pauses and still defaults to one allowed CPU.
Setting `JIHOO_THREADS` requests fast mode and caps the number of allowed
CPUs. An explicit `--quiet` wins. The local runner uses `-O0` for run cases.
Set `JIHOO_TEST_OPT` to `-O0`, `-O1`, `-O2` or `-O3` to change that.

### Tool and case invalidation

The seed builds `out/dev-jihoo` and, only for local tests,
`out/dev-runner` at `-O0` with tinyasm. The new compiler checks the
cases. Each tool has a separate record of its compiler, build arguments,
toolchain files, executable digest and actual `deps` inputs. The manager
checks import search paths for new names, target variants and changed
symlink destinations. It can refresh a graph without rebuilding the tool.
Source contents are hashed even when size and timestamps match. A failed
build or a change during compilation leaves the last working tool intact.

Local commands use a clean environment with `JIHOO_PATH` set to the
checkout's `lib/` and `PATH=/usr/bin:/bin`. To choose a trusted alternate
compiler, set `JIHOO_DEV_SEED` to its absolute executable path. It must
support tinyasm and be separate from the dev outputs. Explicit `JIHOO_CC`
and `JIHOO_LD` overrides accept absolute paths or names on that system path.

To try another compiler as a local seed, save a copy after a successful
`./dev --fast bootstrap` and use it for focused commands.

```sh
cp out/jihoo out/verified-compiler
JIHOO_DEV_SEED="$PWD/out/verified-compiler" ./dev test tests/run/basics.jh
```

Changing the seed invalidates the tool cache. This override depends on
the saved compiler and the checkout's library. Keep the override local
to the command so explicit validation still uses the bundled release.

The [case selector](../../scripts/affected.jh) records the files the loader
actually opens, including partial loads for negative tests, harness inputs
and linked fixtures. Changes under `tests/ffi/` also select linked cases.
Link inputs outside that directory stay selected because the headers they
use can live outside the inventory. New or deleted files trigger
fresh name resolution to account for shadowing. A passing selection only
publishes its snapshot under `out/.dev/` if the inputs still match. A
failure, interruption or listing cannot mark cases as passing. Selection
tracks source dependencies and build settings. Use explicit paths to rerun
cases after changing external services or other runtime state.

## Explicit suite and release validation

```sh
./dev --fast bootstrap
./dev --fast test --suite check --suite fail
./dev --fast test --full
```

The explicit [bootstrap](self-hosting.md#stages) builds from the seed each
time. Suite commands automatically prepare or reuse a verified `out/jihoo`.
They use the host `PATH` for external tools. For full validation install
Python 3.11+, the C toolchain and binutils, GDB, Node.js 24 and the
[UEFI tools](#the-runner) for firmware execution on x86_64. GNU `time`
is used by the compilation benchmarks. The separate sanitizer execution
check needs the host address and thread runtimes.

```sh
python3 tests/tinyasm.py --compiler out/jihoo --sanitizers-only
python3 tests/wasm_host.py --compiler out/jihoo --selfhost
```

To check the optional driver, including the static and WASI IR writers,
use Node.js 24. These checks run without LLVM installed.

```sh
./dev --fast compat
python3 tests/compat.py --compiler out/jihoo --hosts
```

For the optional compatibility suites, install matching LLVM 23, clang,
lld, compiler-rt and LLVM tools. Put their unversioned commands on `PATH`.
Set `JIHOO_LLVM` to the shared library path when necessary. Use absolute
`JIHOO_CC` and `JIHOO_LD` paths for versioned executables.

```sh
./dev --fast compat
JIHOO_COMPAT=1 ./dev --fast test --suite check --suite backend --suite uefi
```

Use the runner directly for a substring filter or a custom environment.

```sh
JIHOO_TEST=maps JIHOO_COMPILER=out/dev-jihoo out/dev-jihoo run tests/runner.jh -- run
```

## CI

[The test workflow](../../.github/workflows/test.yml) runs the seed and
release script tests, plus two tiers of native validation.

- **Core** runs on pull requests on x86_64. It bootstraps, checks the
  compiler service and case selection and runs format, check, run, test,
  fail and lsp.
- **Full** runs on main and on pull requests labeled `full-ci`, on x86_64
  and aarch64. It runs all suites, WASI self-hosting, GCC sanitizer checks
  and benchmark checks. The x86_64 job boots the UEFI images under QEMU.

Add the `full-ci` label to pull requests affecting the backend, targets,
threads, UEFI or seed. The label also requests the separate LLVM 23 job.
A manual workflow run can opt into this job with the `compat` input.

## The runner

[`tests/runner.jh`](../../tests/runner.jh) tests a compiler:
`JIHOO_COMPILER`, else `compiler/main.jh` built by the `jihoo` that runs
the runner. Its suites:

- **format**: `tests/format.py` formats the compiler, standard library,
  development scripts, examples, tests and benchmarks into a temporary tree. It checks exact
  comment bytes, syntax trees with positions removed, idempotence, golden
  output, `fmt --check` and rejection of invalid syntax. Emitted native objects must
  agree before and after formatting on both targets for the compiler, runtime
  corpus and examples. Profile cases also check that spaces, line breaks and
  leading block comments do not change the freestanding attribute's meaning.
  `--external ../banana` additionally checks that
  project's source files and compares its entry point's objects. Source files in
  the checkout and external project are read without modification.
  The files of `compiler/`, `lib/` and `scripts/` must already be formatted
  (`fmt --check`); replace a file the suite names with the output of
  `out/jihoo fmt`.
  Wrapping cases cover narrow widths, nested lists, comments, tuple and enum
  forms, and deterministic generated lists. A separate syntax-comparison
  fixture checks that return, call and index newlines and parameter modes
  remain distinct when positions are omitted. A 40-column golden and object
  comparisons check the parameter, array and field layout together.
- **run**: every file in `tests/run/` is built and run, and its output
  compared. `//> text` lines are the expected standard output in order,
  `// exit: N` the exit status (default 0; a trap is 132), `// args: a b`
  the program's arguments, and `// link: tests/ffi/native.c` adds link
  inputs relative to the checkout.
  Then [`tests/differential.py`](#differential-testing) runs its fixed
  seeds.
- **check**: every file in `tests/run/` and `examples/` passes `jihoo check`
  with LLVM, C compiler, linker and backend settings pointing to unavailable
  tools. Success is silent. Additional cases cover both targets, modules
  without `main`, unresolved externals, rejected output/link/run options,
  and absence of generated files. `tests/diagnostics.py` uses Python's JSON
  parser to validate structured errors against the negative corpus and text
  diagnostics, checking both ends of source ranges, related notes, Unicode,
  invalid UTF-8, escaping and truncation. The test script uses Python.
  The installed compiler has no Python dependency.
- **test**: `jihoo test` runs every file in `tests/test/`, with the
  directives of `tests/run`: the expected output is the list of tests,
  failures and the summary, and `// args:` holds `--` and names. Modules
  they import are in `tests/test/lib`. Every file of `lib/` with
  `#[test]` functions must then pass `jihoo test`. The suite also runs the
  compiler unit tests with `jihoo test -O1 compiler/main.jh`.
- **fail**: every file in `tests/fail/` must not compile, and each
  `// error: text` must appear in the error message and no `// no-error: text`
  may. Checked `emit-mir` and `check` must report the same diagnostics,
  including when `check` runs with `JIHOO_NO_ELAB` set.
- **examples**: the programs in `examples/` build and run.
- **backend** exercises native C calls from `-O0` through `-O3`, library
  objects, cross-compilation, linker diagnostics, DWARF, kernel options,
  sanitizer hooks and direct WebAssembly emission. With Node.js 24,
  `tests/wasm.py` runs generated commands, exports and WASI file operations.
  The compatibility job adds LLVM and clang, linked C and relocatable
  WebAssembly, IR, cache and sanitizer checks.
- **selfhost** compares native objects, exit status and both output streams
  from a compiler and its rebuild on the same input for both Linux targets.
  See [Self-hosting](self-hosting.md#bootstrap-and-packaging).
- **uefi** checks standalone PE images for suitable programs in
  `tests/uefi/` and `tests/run/` on x86_64, plus aarch64 cross-builds.
  Compatibility mode exercises mixed C and COFF links and LLVM output.
  With the three environment variables below, one x86_64 QEMU boot runs
  the images using a generated `startup.nsh`. The runner compares output
  and exit codes. Without firmware tools, it reports build-only coverage.

For example, with the Debian firmware and EFI shell package layout, run

```sh
JIHOO_QEMU="$(command -v qemu-system-x86_64)" \
JIHOO_OVMF=/usr/share/ovmf/OVMF.fd \
JIHOO_UEFI_SHELL=/usr/share/efi-shell-x64/shellx64.efi \
  ./dev --fast test --suite uefi
```

Unit tests of the standard library are `#[test]` functions at the end of
its files (`out/dev-jihoo test lib/std/string.jh`).

Add a `tests/run` program for every feature and every bug fixed, and a
`tests/fail` one for every error the compiler should give, in particular
every way the borrow rules can be broken.

For a `tests/run` fixture with `// run-release`, the run suite also compiles
and executes the same fixture with `--release`.

## Incremental local runs

`./dev` sets `JIHOO_BATCH=1`. The runner queues uncached compatible builds
and checks through a [foreground service](../reference/command-line.md#compiler-service).
It runs each generated program separately. Test harnesses, linked inputs,
release reruns and explicitly selected alternate backends keep their CLI
invocations. Set `JIHOO_BATCH=1` to opt in when using the runner directly.

The direct runner also accepts `--cache`. For example, run

```sh
JIHOO_TEST=maps JIHOO_COMPILER=out/dev-jihoo out/dev-jihoo run tests/runner.jh -- --cache run
```

`--cache` or `JIHOO_TEST_CACHE=1` stores passing actions under
`out/.test-cache`. The runner keys an action by the compiler executable,
case and runner inputs, invocation environment, and a freshly resolved manifest. The runner batches cases with the same
loader flags using `jihoo deps --manifest-batch`, which shares source reads,
parsing, and hashing across those cases. Expected diagnostics can be cached when loading
succeeds. Cases with unresolved dependencies run normally. For linked
cases, the runner hashes every file in `tests/ffi/`, including headers.
Links outside that directory and nested or special files in the directory
disable pass reuse for the linked case.

Only cases listed in `tests/cache-pure.txt` can skip execution. Keep that
list limited to programs with known build and runtime inputs. With the
default built-in linker, pure Jihoo cases remain eligible even on a
system without `cc` or `ld`. Linked fixtures and scripts need identified
external tools before the runner can reuse their results.
With `JIHOO_BACKEND=llvm`, listed
`run` and `examples` cases without extra link inputs can use a matching build key to
reuse a previous pass even when the compiler executable has changed.
That key depends on the fresh LLVM IR and build recipe. The runner also
keys the prior result by the expected outputs, arguments and environment.

With `--cache`, standalone compiler calls use the configured
`JIHOO_CACHE_DIR`, or `out/.jihoo-cache` if it is unset. The local launcher
chooses `out/.dev/compiler-cache`. Batch jobs share frontend work in memory.
For the direct runner, set the variable to an empty string to disable the
object cache while retaining the runner cache. Fixed diagnostic
and differential checks can reuse passing results when their compiler,
toolchain and local checkout inputs match. This shortcut requires a direct
checkout compiler and `JIHOO_PATH` pointing to its single checkout library.

The default runner executes every selected case and clears inherited
`JIHOO_CACHE_DIR`. Backend and selfhost children always run with compiler
caching cleared. An incremental selfhost still builds stage 2, and batches
manifests by stage, target, and loader flags before checking previous passes.
Use the uncached invocation for CI and explicit full validation.

## Differential testing

[`tests/differential.py`](../../tests/differential.py) writes random
programs of integer functions `fK(a: i64, b: i64) -> i64`: wrapping
arithmetic, bit operations, shifts, division by values that are never
zero (sometimes `-1`), conversions between every integer type, `if`,
`match` on ranges, `for` loops, arrays, a struct changed in place and
read through a method and a borrowing function, an enum matched with
bindings and a guard, `Vec(i64)` pushed, changed and iterated, closures
that capture the variables around them, a `String` grown and read,
generic functions instantiated at every integer type, `f64` arithmetic,
`%`, comparisons and the math builtins (back to integers by a saturating
`as` or by their bits, every NaN as one value), `Option` matched,
`Result` through `?`, `while` loops ended by `break`, a `Map` filled in
a loop, trait objects (`Vec(dyn Op)`) called through a default method,
`std.sort`, a variable changed through `inout` arguments, a generic
`Pair(T)` swapped through `inout self`, `Box`, and calls to earlier
functions.
Each function's results on six inputs are computed three ways that must
agree: by a model of jihoo's integer semantics in Python, by the
compile-time interpreter (a `const` table) and by compiled code, given
inputs it cannot know while compiling. Compiled code is built at `-O0`,
at `-O2`, at `-O2 --release`, and for the freestanding profile. Nothing overflows a checked operation, and
calls stay within the interpreter's step limit. Programs are checked in
parallel. When `JIHOO_THREADS` is set to an integer, the differential
pool shares that budget across compiler processes.

The `run` suite checks 12 seeds; more find more:

```sh
python3 tests/differential.py --compiler out/jihoo --seed 1000 --count 500 --keep failed
python3 tests/differential.py --print --seed 1007     # the program of a seed
```

[`tests/run/float_libc.jh`](../../tests/run/float_libc.jh) does the same
for float text: 20,000 floats from random bits, written by `std.float`
with an exponent and with fixed digits, must match glibc's `printf`, and
the shortest text must read back through `strtod` and `strtof` as the same
value.

`--keep` saves the programs that fail. It found that the interpreter and
constant folding rejected `MIN / -1` and `MIN % -1` as overflow, which
compiled code wraps as [documented](../language/types.md#integers)
(`tests/run/min_div.jh`).

## Broken programs

[`scripts/fuzz_compiler.py`](../../scripts/fuzz_compiler.py) checks that
the compiler reports errors in programs rather than crashing on them. It
changes the files of `tests/run`, `tests/fail` and
`examples` at random (a number or an operator replaced, which mostly
keeps a program well formed, or a token deleted, doubled or swapped, or
the file cut short) and runs `check` and `emit-llvm` on each. A trap, a
signal, the compiler's own `panic:` or a case that does not end within a
minute is a crash; `--keep` saves those cases.

```sh
scripts/fuzz_compiler.py --compiler out/jihoo                      # 2000 cases
scripts/fuzz_compiler.py --seed 7 --count 20000 --keep crashes
```

`--valgrind` tests safety rather than robustness: programs of `tests/run`
without `unsafe`, `extern`, threads, processes or input get one to three
numbers or operators replaced, or a statement swapped with the next,
doubled or deleted (which makes a use follow a move, or a borrow overlap a
change), and each the compiler accepts runs under
valgrind at `-O0`. A program that compiles without `unsafe` must not
touch memory it does not own, nor lose memory it allocated (valgrind's
"definitely lost": a drop that was skipped); panics and traps are fine,
since what they leave is still reachable.

```sh
scripts/fuzz_compiler.py --valgrind --count 500        # requires Valgrind on PATH
```

`--threads` does the same for data races: the programs of `tests/run` that
start threads get those edits, and each the compiler accepts is built with
[`--sanitize=thread`](../reference/command-line.md#sanitizers) and run; a
ThreadSanitizer report is kept. Safe code must not race.

```sh
scripts/fuzz_compiler.py --threads --count 400
```

## Memory

Programs should neither leak nor touch memory they do not own. Build with
`-O0` and run them under valgrind:

```sh
out/dev-jihoo build -O0 tests/run/maps.jh -o /tmp/maps
valgrind --leak-check=full --error-exitcode=9 /tmp/maps
```

## Banana

[`scripts/banana_regression.py`](../../scripts/banana_regression.py)
checks and tests a checkout of Banana, the sibling terminal, with the
compiler under development: the `jihoo` commands of Banana's own
`tools/test.sh` (checking `src/main.jh` and its plugin, and running its
terminal parser, selection, style and PTY tests) with `--compiler` in
place of Banana's pinned compiler, so the commands follow Banana's tests
as they change. None needs a display. The ordinary suite does not depend
on it.

```sh
scripts/banana_regression.py --banana ../banana --compiler out/jihoo
```

`tests/format.py --external ../banana` and `scripts/benchmark_compile.py
--external` cover Banana's formatting and compilation time.

## Other machines

`jihoo build --target aarch64` cross-compiles with LLVM or tinyasm. Freestanding programs run
under `qemu-aarch64` (`qemu-aarch64 ./program` with qemu-user installed). The aggregate C ABI test can
also run without libc on either target; the C oracle only needs Clang's
freestanding headers:

```sh
{ echo '#![freestanding]'; cat tests/run/ffi_aggregates.jh; } > /tmp/ffi-aggregates.jh
clang --target=aarch64-linux-gnu -ffreestanding -fno-stack-protector -O2 \
  -c tests/ffi/aggregates.c -o /tmp/ffi-c.o
out/jihoo build --target aarch64 /tmp/ffi-aggregates.jh /tmp/ffi-c.o -o /tmp/ffi-arm
qemu-aarch64 /tmp/ffi-arm
```

`compiler/cabi.jh` implements the classification described by the
[AMD64 psABI](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex),
[AAPCS64](https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst)
and, for UEFI on x86_64, the
[Microsoft x64 convention](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention);
the uefi suite runs `ffi_aggregates.jh` against the C oracle compiled for
Windows.

A UEFI program for aarch64 runs in `qemu-system-aarch64 -M virt` with
ARM firmware, such as the `edk2-aarch64-code.fd` that QEMU ships, whose
internal shell runs `startup.nsh` from the first FAT disk:

```sh
out/jihoo build --target aarch64 examples/uefi.jh -o esp/uefi.efi
printf 'fs0:\r\nuefi.efi\r\nreset -s\r\n' > esp/startup.nsh
qemu-system-aarch64 -M virt -cpu max -nographic \
  -bios $QEMU/share/qemu/edk2-aarch64-code.fd \
  -drive format=raw,file=fat:rw:esp,if=virtio
```
The C oracle exercises mixed register classes, homogeneous aggregates,
register exhaustion and rollback, stack alignment, independent argument
copies, callbacks, dynamic symbols, and variadic promotions and aggregates.

## Backend performance

This optional comparison needs libLLVM 23 and clang on the host.

```sh
./dev --fast compat
python3 scripts/benchmark_backends.py --compiler out/jihoo --selfhost --json /tmp/backends.json
python3 scripts/benchmark_backends.py --compiler out/dev-jihoo --tinyasm --case matrix
python3 scripts/benchmark_backends.py --compiler out/dev-jihoo --tinyasm --max-tinyasm-regression 0.10
```

The script builds the same runtime workloads through LLVM's C API and
clang at `-O2 --release`, keeps bounds checks, checks their output, warms
up both executables, and alternates run order. It reports median runtime
for recursion, a sieve, matrix multiplication and floating point loops,
and median compilation time. `--selfhost` also builds the compiler with
each backend using the compatibility entry point and compares its IR and
frontend runtime. Runtime regressions
above `--max-regression` (10% by default) for LLVM versus clang cause failure.
`--tinyasm` includes tinyasm in the output checks and reports its time
relative to LLVM. With `--max-tinyasm-regression 0.10`, each selected workload
must also run within 10% of LLVM's median or faster. This optional limit
excludes compilation and self-hosting. The recursion case can use a rolling
window and finish close to process startup time. Repeat `--case` to time a subset of the workloads.
Use an idle machine and the same LLVM/clang version and linker driver for
all paths. Repeat measurements to confirm small differences.

## Functional pipelines

```sh
python3 benchmarks/functional-fusion/run.py --compiler out/jihoo --iterations 128
```

This compares ordinary higher-order functions, comptime producers, the
public iterator API, eager vectors, a handwritten jihoo loop, and C. It
checks randomized results at O0/O2 with checked/wrapping arithmetic, records
allocations and native relocation dependencies, and measures interleaved runtimes. See the
[benchmark](../../benchmarks/functional-fusion/README.md) for the method,
recorded results, and the filter/fold fusion optimization. The program
suite additionally checks callback order, trap order, ownership,
streaming parsers using `take` and `zip`, and compile-time use.

`--check-only` runs the correctness, allocation and object checks
without timing samples or thresholds. The optional `--llvm` mode checks
optimized IR. CI runs the native checks with the self-hosted compiler
on x86_64 and aarch64 Linux and keeps `out/functional-fusion/results`.

## Compilation time and memory

Measure CPU consumed by the CLI and the service on identical inputs with

```sh
python3 scripts/benchmark_dev.py --compiler out/jihoo --edits --objects --json out/compile/dev.json
```

The script pins one allowed CPU and compares the status and both output
streams for 16 negative cases in two diagnostic formats. `--count` changes
the sample size. The optional edit experiment uses a private copy of
`compiler/main.jh`, changes one byte while preserving size and timestamps,
then checks it again unchanged. It reports CPU seconds, elapsed time,
parsed-module reuse and checked MIR hits. Live CPU times use Linux process
clock ticks.

With `--objects`, three fresh processes build the same compiler. The first
disables the [object cache](../reference/command-line.md#compiler-caches),
the second populates a private directory and the third reuses the checked
object and links it again. The script checks the recorded phases and
compares all three executables byte for byte. The measurements have no
machine-specific pass thresholds.

To measure the effect of batching in the local runner, first build both
dev tools with a focused test. The benchmark runs an equal sample of
ordinary and negative cases twice in each mode, reversing the order
for the second pair. Each invocation uses one CPU and disables pass and
object caches. The JSON report includes the paths and all four samples.

```sh
./dev test tests/run/basics.jh
python3 scripts/benchmark_dev.py --compiler out/dev-jihoo --runner out/dev-runner \
  --json out/compile/dev-runner.json
```

For per-workload wall time and memory, use

```sh
./dev --fast bootstrap
python3 scripts/benchmark_compile.py --compiler out/jihoo --json /tmp/compile.json \
  --baseline benchmarks/compile/baseline-x86_64.json
```

The script measures each workload twice: `jihoo check` (loading, types,
compile-time evaluation, moves, drops and borrows) and full compilation
(`build` at `-O2` for the host, `emit-obj` for another `--target` or a
module without `main`). The built-in workloads are the compiler itself,
[a compile-time generation program](../../benchmarks/compile/comptime.jh)
(tables, maps, sorting and derived code evaluated by the interpreter),
[200 calls of `std.fmt`](../../benchmarks/compile/format.jh) whose literal
patterns are each checked while compiling, and the fusion benchmark's
iterator kernels. `--external NAME=ENTRY[:INCLUDE...]` adds any other
program, such as Banana's entry point; its revision is recorded too.

Every sample is a new compiler process run through GNU `time`, which
measures its peak resident memory independently of the Python driver. Samples of all cases are interleaved. The
report records the compiler's revision (marked `-dirty` when `compiler/`,
`lib/` or `benchmarks/` differ from it) and version, each case's command,
target and options, the host, every sample and the medians.

`--baseline` compares median elapsed time and median peak memory with a
recorded report and fails when either grows by more than 10%
(`--max-time-regression`, `--max-memory-regression`); time differences under
20 ms are ignored. Compare only reports taken on the same idle host;
`benchmarks/compile/baseline-x86_64.json` is one such recording, a reference
for that host rather than a threshold for others. `--check-only` runs every
case once and checks that it succeeds, that `check` prints nothing and
creates no files, and that full compilation writes its output, without
thresholds. CI runs it for both targets with the self-hosted compiler.

`--time-passes` adds the compiler's own
[phase timings](../reference/command-line.md#phase-timings) to every sample
and their medians to each case, and prints them; against a baseline that
recorded them too, each phase's elapsed ratio is printed, without
thresholds. Use it to see which phase a change moved: the totals stay the
measure that `--baseline` checks.

```sh
python3 tests/time_passes.py --compiler out/jihoo
```

The check suite validates the table, that its phases add up to the total,
and that output, objects, statuses and diagnostics are the same without it.

## Compile-time resource measurements

```sh
python3 tests/comptime_report.py --compiler out/jihoo
```

The check suite validates the report schema and source spans, accounting
totals, unchanged MIR and step, memory, depth and invalid-memory failures.
The compatibility job also compares LLVM IR.
