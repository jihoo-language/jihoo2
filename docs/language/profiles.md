# Profiles and targets

A program is compiled for one of four profiles.

- **native** is the default on Linux. It links with the C library. `std.sys` uses
  `malloc`, `write` and the other libc functions, and C functions can be
  called directly.
- **freestanding** (`#![freestanding]` or `--freestanding`): no C
  library. `std.sys` uses Linux system calls and its own allocator, and the
  result is a small static executable. It supports collections, files, threads
  and processes. Calls into libc and dynamic loading require a native build.
- **uefi** (`#![uefi]`): a UEFI application, which firmware starts before
  any operating system. The result is a PE32+ image (`.efi`); `std.sys`
  uses the firmware's boot services ([below](#uefi)).
- **wasi** (`--target wasm32`) builds a [WebAssembly](webassembly.md)
  command or library for a WASI Preview 1 host. The built-in emitter
  writes standalone modules without a C library or external tools.

Use `jihoo run --freestanding examples/hello.jh` to run an ordinary root
without libc. The option also applies to checking, test harnesses, dependency
manifests and code generation. It selects the same modules as the source
attribute and conflicts with `#![uefi]`.

Module attributes follow the normal token and comment rules: spaces or line
breaks between `#!`, `[`, `freestanding` and `]`, and leading block comments,
do not change the selected profile.

```jihoo
#![freestanding]

fn main() {
    var v = Vec(i64).new()
    v.push(42)
    println(v[0])
}
```

A freestanding program starts at `_start`, which the compiler writes: it
records the arguments for `env.args()`, calls `main` and exits with its
result. It also writes `jihoo_clone`, which starts a thread on a new stack
for [`std.thread`](threads.md#profiles). What the C runtime would provide, LLVM's helpers for 128-bit
division and float conversion and the C math functions it calls for float
`%` and, where the machine has no instruction for them, `floor`, `ceil`,
`trunc` and `round` (`fmod`, `floor`, ... and their `f32` forms), comes
from `std/rt.jh`;
functions nothing calls are left out of the executable.

## UEFI

```jihoo
#![uefi]

fn main() {
    println("Hello from UEFI")
}
```

`jihoo build hello.jh` writes `hello.efi`. Tinyasm generates the PE32+
application directly when no linker or extra inputs are specified.
Use `--target aarch64` for ARM64 firmware. For simple x86-64 COFF
assembly objects, [`JIHOO_LINKER=tinyasm`](../reference/command-line.md#the-tinyasm-backend)
links the extra inputs directly. By default, additional objects,
an explicit `JIHOO_LD` or the LLVM backend select lld's COFF mode
(`-flavor link`). Copy the image to `EFI/BOOT/BOOTX64.EFI` (or
`BOOTAA64.EFI`) on a FAT disk, or start it from the UEFI shell. `jihoo run`
does not run UEFI programs.

The compiler writes the entry point, `efi_main(image, system_table)`: it
keeps both for `efi_image()` and `efi_system_table()`, calls `main`, and
returns its exit status as the image's EFI status: 0 for 0, otherwise the
code with the error bit set, so that the shell's `%lasterror%` shows the
code. A trap ends the image with status 132, as it would end a Linux
program with SIGILL, instead of halting the firmware.

The standard library's `std.sys` writes standard output to the firmware's
console (`ConOut`) and standard error to `StdErr`, converting UTF-8 to
UCS-2 and line breaks to CR LF, and allocates from the boot services'
memory pool. There are no files, processes, threads or program arguments;
those calls fail with `ENOSYS`, and `std.thread` is not available. Everything
else (`Vec`, `String`, `Map`, formatting, closures, `dyn`) works as in the
other profiles.

[`std.uefi`](../reference/standard-library.md#uefi) describes the system
table, the boot and runtime services and the text consoles, with helpers
for the common calls. Calls through the firmware's function pointers are
`unsafe`:

```jihoo
#![uefi]

import std.uefi

fn main() {
    var t = unsafe { zeroed(uefi.Time) }
    unsafe { (*uefi.runtime_services()).get_time(&t, null) }
    println(t.year)
}
```

UEFI uses the Microsoft x64 calling convention on x86_64, so `extern fn`,
`export fn` and C-compatible `fnptr` types follow it there; on aarch64 it
is AAPCS64, as on Linux. Each image also defines the memory functions,
`__chkstk` (which Windows conventions call before a frame larger than a
page) and `_fltused`. C code linked in must be compiled for the same
convention, for example with
`clang -target x86_64-unknown-windows -ffreestanding -c`.

## Embedding in another system

An object built with `jihoo emit-obj --lib` has no entry point and can be
linked into a program of another operating system, a kernel included.
Failed checks and panics still have to stop somewhere: by default
`jihoo.panic`, which the object keeps to itself, writes the message with
Linux's `write` system call (UEFI's console in `#![uefi]`) and traps. A
[`#[panic_handler]`](errors.md#panic-handlers) takes its place, so that the
object reports a bug through the host's own functions and calls no system
service by itself:

```jihoo
#![freestanding]

extern fn host_panic(msg: *u8, len: i64) -> never

#[panic_handler]
fn on_panic(msg: str) -> never {
    unsafe { host_panic(msg.ptr, msg.len) }
}

export fn checked_byte(bytes: *u8, count: i64, index: i64) -> u8 {
    unsafe {
        let view = make_slice(bytes, count)
        view[index]
    }
}
```

Bounds checks stay, and with `--release` too. `#![freestanding]` keeps the C
library out: the object then refers to the `extern fn`s it declares, here
`host_panic`, and to `memcpy`, `memmove` and `memset`, which the host
provides as it does for C code, since C compilers call them the same way.
It defines LLVM's helpers for 128-bit arithmetic and the C math
functions above (`std/rt.jh`) as global symbols; a host that links libm
gets the same results from either. The rest of `std.sys` still means Linux, so allocation (`Vec`,
`String`, `Box`) and input and output make Linux system calls; such a
library uses what does not allocate (slices, `Option`, `Result`, iterators
over borrowed data) and calls the host through `extern fn`s. `nm` on the
object shows what it needs.

### Kernel code generation

The compiler follows the Linux ABI of each machine, which lets a function
keep data in the 128 bytes below the stack pointer on x86_64 (the red zone)
and lets the optimizer use vector registers for copies and fills of plain
integers. In a kernel, an interrupt taken on the same stack overwrites the
red zone, and the floating-point and vector registers may be neither
enabled nor saved between tasks. Two options, for any profile and both
machines, turn these off:

```sh
jihoo emit-obj --lib -mno-red-zone -mgeneral-regs-only kernel.jh -o kernel.o
```

- `-mno-red-zone` gives every function LLVM's `noredzone`: a function
  moves the stack pointer before it stores anything on the stack.
- `-mgeneral-regs-only` turns off MMX, SSE and AVX on x86_64 (with
  `soft-float`, so no x87 either) and NEON and floating point on aarch64,
  as Rust's `x86_64-unknown-none` and `aarch64-unknown-none-softfloat`
  do: copies and fills use general registers. A program
  then has no floats: a function that keeps an `f32` or `f64`, or a
  value holding one, is an error (`` `half` uses a floating-point value
  ``), once per function and only for functions that are compiled. A
  pointer to a float is allowed. `std/rt.jh`'s conversions between floats
  and 128-bit integers (`__floattidf`, `__fixdfti`, ...) and its float
  math (`fmod`, `floor`, ...) are left out; its 128-bit division stays.

Each applies to every function the compiler writes, generic instances,
`std.rt`'s helpers, `jihoo.panic` and the memory functions of a
freestanding program included, as attributes in the IR, so `emit-llvm`
shows them (`attributes #0`) and `JIHOO_BACKEND=clang` gets the same code.
Assembly in `module asm` and `asm` expressions is not changed. Enabling
and saving the vector registers, if a kernel does, is the kernel's work;
the options only keep the compiler from using them.

## Targets

jihoo compiles for x86_64 and aarch64 Linux, UEFI on both machines, and
[wasm32](webassembly.md) with WASI Preview 1.
`--target aarch64` (or `x86_64`) compiles for the other machine;
freestanding and UEFI programs need nothing else for that, native ones need
the other machine's C library.

A module can have a file per target, per profile, or both
([Modules](modules.md#files-per-target-and-profile)): `std/sysno.x86_64.jh`
and `std/sysno.aarch64.jh` hold each machine's system call numbers, and
`std/sys.uefi.jh` is the UEFI profile's operating system.
