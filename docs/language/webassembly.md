# WebAssembly

`--target wasm32` selects 32-bit WebAssembly with WASI Preview 1.
`wasm32-wasip1` is an alias. The compiler writes a complete module
directly from checked MIR. A standalone build needs no LLVM installation,
external linker, WASI SDK or C library. Both Linux compilers and the
[WASI compiler](#run-the-compiler-inside-wasi) can build these modules.

## Run a command

From a checkout with the development compiler built, compile a program
with a `main` function and run it with a WASI host.

```sh
out/dev-jihoo build --target wasm32 examples/hello.jh -o out/hello.wasm
wasmtime out/hello.wasm
```

Without `-o`, the output name is the input stem with a `.wasm` suffix.
On Linux, `run` and `test` invoke `wasmtime` by default. Set
`JIHOO_WASM_RUNNER` to another executable that accepts the module path
followed by its arguments. For trusted programs you can use the
checkout's runner with Node.js 24.

```sh
export JIHOO_WASM_RUNNER="$PWD/scripts/wasi.cjs"
out/dev-jihoo run --target wasm32 examples/hello.jh
out/dev-jihoo test --target wasm32 tests/test/filter.jh -- map
```

The runner passes arguments and connects standard input, output and error.
A nonzero return from `main` becomes the command's exit status. Each test
runs in a fresh instance.

### Files and environment

The Node runner passes no host directories or environment variables by
default. When calling it directly, put `--dir GUEST=HOST` and
`--env NAME=VALUE` options before the module. Repeat either as needed.
Arguments after the module name go to the program.

```sh
mkdir -p out/data
node scripts/wasi.cjs --dir /data=out/data --env MODE=demo out/hello.wasm
```

This lets the program use `std.fs` under `/data` and read `MODE` with
`std.env.get`. Each directory exposed to the program is a WASI preopen.
The longest matching path prefix wins at a component boundary. Relative
names use a relative preopen such as `.`, independently of `/`. The
runtime rejects embedded zero bytes and `..` components. File operations
depend on the rights the host supplies.

## Export a library

Save this as `sum.jh`.

```jihoo
export fn add(a: i32, b: i32) -> i32 {
    a + b
}
```

```sh
out/dev-jihoo build --target wasm32 --lib sum.jh -o out/sum.wasm
node -e 'const fs = require("node:fs")
const mod = new WebAssembly.Module(fs.readFileSync("out/sum.wasm"))
const instance = new WebAssembly.Instance(mod)
console.log(instance.exports.add(19, 23))'
```

This prints `42`. The module exports linear memory and `add`. It has
no `_start` function and needs no host imports. A failed checked addition
traps. Libraries using system services can require imports from
`wasi_snapshot_preview1`. Use `WebAssembly.Module.imports(mod)` to inspect
the actual list.

Exported functions use the wasm32 C ABI. The [export tests](../../tests/wasm/export_abi.jh)
and their [JavaScript caller](../../tests/wasm/export_abi.cjs) cover empty
arguments, scalar wrappers, larger records and 128-bit values. JavaScript
callers pass `BigInt` for `i64` and `u64` arguments.

## Backend selection and C inputs

Standalone `build`, `run` and `test` use the direct emitter by default.
`JIHOO_BACKEND=wasm` requires this path. With the default setting,
`-g`, `--keep-ll`, extra link inputs and `emit-obj` select the clang
driver. Setting `JIHOO_BACKEND=clang` or `JIHOO_BACKEND=llvm` also selects
this driver for wasm32. Run `./dev compat` to build the optional driver
and put clang 23 and wasm-ld on `PATH`. Set `JIHOO_CC` to override the
default `clang` executable.

```sh
out/dev-jihoo build --target wasm32 tests/wasm/abi.jh tests/wasm/abi.c -o out/abi.wasm
out/dev-jihoo emit-obj --target wasm32 --lib sum.jh -o out/sum.o
```

The first command links a [Jihoo program](../../tests/wasm/abi.jh)
and a [C file](../../tests/wasm/abi.c) with no system libraries. The
second emits a relocatable WebAssembly object. `emit-llvm` prints the
LLVM module with target triple `wasm32-unknown-wasip1`.

## Layout and runtime

Pointers, references and function pointers occupy four bytes. A closure
or an owned trait object occupies eight. A string or slice has an `i64`
length at byte offset eight, with four padding bytes after the pointer.
Its size is 16 and alignment is eight. Compile-time evaluation uses these
layouts too.

The linear stack grows down from the first MiB boundary by default.
`--wasm-stack-size BYTES` changes the reservation in multiples of 16 bytes.
Static data follows it. The direct emitter skips large zero-filled regions
when writing data segments. The allocator grows memory in 64 KiB pages
and reuses freed blocks.

The runtime has one execution thread. Jobs run synchronously. Waiting for
another thread cannot make progress. Linux system calls, process creation,
native sanitizers and kernel code generation flags are unavailable.

The target name for [module selection](modules.md#files-per-target-and-profile)
is `wasm32`, and the profile is `wasi`. Use `module.wasm32.jh` for a
target-specific implementation or `module.wasm32.wasi.jh` for the most
specific match. The Linux `--freestanding` option and the `#![freestanding]`
and `#![uefi]` attributes conflict with this target.

## Run the compiler inside WASI

The compiler can build itself with the default 1 MiB linear stack.
The release workflow reserves 32 MiB for more deeply nested input.
From the checkout root, the following commands use the release setting
and expose only the library, examples and output directories to the compiler.

```sh
out/dev-jihoo build --target wasm32 --wasm-stack-size 33554432 --release \
  compiler/main.jh -o out/jihoo.wasm
node scripts/wasi.cjs --dir lib=lib --dir examples=examples --dir out=out \
  --env JIHOO_PATH=lib out/jihoo.wasm build examples/hello.jh -o out/guest.wasm
node scripts/wasi.cjs out/guest.wasm
```

From the root of an unpacked release archive, use the bundled compiler
and runner to compile a file in the current directory.

```sh
node share/jihoo/wasi.cjs --dir .=. --dir lib=share/jihoo/lib \
  --env JIHOO_PATH=lib share/jihoo/jihoo.wasm build hello.jh -o hello.wasm
node share/jihoo/wasi.cjs hello.wasm
```

The hosted compiler defaults to `wasm32`. It can also write native
objects, standalone UEFI images and static Linux executables
with `--target x86_64 --freestanding` or `--target aarch64 --freestanding`.
Set the executable bit on Linux before running an ELF file written by WASI.
Start compiled programs from the host. WASI Preview 1 cannot start
child processes for `run`, `test` or external toolchains. For `emit-llvm`
inside WASI, build the [optional IR writer](../internals/self-hosting.md#webassembly).

To reproduce the compiler's byte-for-byte self-build check, see
[Self-hosting](../internals/self-hosting.md#webassembly).
