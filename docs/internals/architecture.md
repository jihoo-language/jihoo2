# Architecture

```text
source.jh ─► lex ─► parse ─► load ─► sema ─► MIR ─► elab ─► borrow checks ─► effect attributes ─► tinyasm ─► .o ─► linker ─► program
```

The default entry point, `compiler/main.jh`, has no imports from
`extras/llvm/`. The [compiler service](../reference/command-line.md#compiler-service)
uses the same loader, semantic analysis, ownership checks and native
backend as individual commands. `load.Session` reuses parsed trees when
canonical file names, source bytes and file indices match. Re-resolving
imports on every job keeps edits and changes of search order visible.
A single retained checked result can supply a later object build or a
different diagnostic rendering. The optional Linux
[object cache](../reference/command-line.md#compiler-caches) uses the same
ordered compiler inputs, plus the compiler and code generation settings,
to identify a checked ELF object across processes.

[WebAssembly](../language/webassembly.md) uses 32-bit pointers with 64-bit
lengths for strings and slices. The built-in emitter walks reachable
functions and drop glue from the command entry and exported functions.
It maps scalars to WebAssembly locals and keeps aggregates and addressable
values on a downward-growing linear stack. The control-flow pass orders
reachable MIR blocks in reverse postorder, using nested blocks for forward
branches and loops for back edges. A dispatch table handles graphs with
entries into the middle of loops. Large zero-filled statics take space in
linear memory without adding data segments. The WASI runtime supplies
explicit imports, an allocator and arithmetic helpers written in jihoo.
For relocatable objects, C inputs and debug information, `extras/llvm/wasm.jh` invokes
clang and wasm-ld on LLVM IR.

The default backend, tinyasm, takes checked MIR from the same frontend and emits
an x86-64 or AArch64 ELF or COFF object directly. Plain host and freestanding
Linux builds default to the in-process ELF linker when no driver is
configured. For native programs, `linux_link.jh` finds host runtime libraries
and `tinyasm/elf_start.jh` supplies the entry point that hands the program's
`main` and arguments to glibc. The backend uses the language's type
layouts for stack slots, aggregate fields, and enum tags. It resolves
local branches within the assembler and emits relocations for calls,
function pointers, static storage, and constants. At C call boundaries
it uses System V, Microsoft x64 or AAPCS64, depending on the target.
The AArch64 encoder expands the shared register operations into ARMv8-A
instructions and uses AArch64 relocations for calls and symbol addresses.

Tinyasm folds stack offsets, field offsets and scaled indices into memory
operands and reserves outgoing stack space for arguments that spill. Its
ELF writer places zero-filled statics in `.bss`. With
optimization enabled it also reuses comparison flags in branches, skips
jumps to the next block and inlines small internal scalar functions. It
lays out reachable blocks in fallthrough order and emits many scalar call
arguments directly into their destination registers. The
inliner keeps bounds and overflow checks and supports short control-flow
paths that call a diverging function such as `panic`. It is disabled for
debug and sanitizer builds.

For optimized x86-64 Linux code, `tinyasm/registers.jh` computes liveness
over machine instructions and promotes non-escaping 64-bit scalar slots
to R12–R15. It considers up to 64 read slots per function, removes dead
stores and preserves the callee-saved registers with aligned stack space.

In release mode, tinyasm can evaluate pure integer recurrences with fixed
positive lags of up to eight using a rolling window. The transformation
requires total arithmetic because it can evaluate intermediate indices
the recursive version would skip. Counted stores, byte sums, affine
floating-point loops and bitwise operations on `u64` have guarded x86-64
paths. The word loops support checked vector indexing and unit-stride
raw pointers. A raw loop can write up to four results when all loads
precede the stores and the loop uses at most four pointer streams.
The emitter keeps every result live and preserves store order. For
each pair of streams with at least one writer it checks for disjoint
ranges or identical unit-stride addresses. Shifted overlaps, loads
after stores, unsupported ranges and tails use the scalar loop.

For long loops with multiple outputs, tinyasm can run the first one
to three scalar iterations to align a stream to 32 bytes. If two
streams have the same offset modulo 32 it prefers their common
alignment. This reduces accesses that cross cache lines. The guard
requires at least 1,024 iterations after alignment and checks the
remaining ranges before starting packed operations.

Packed operations use SSE2 by default. Copies, eligible double operations
and bitwise loops with multiple outputs can use AVX for at least 256
iterations. Shorter loops skip the feature check. The first eligible
loop that passes the range checks tests CPUID and XCR0, then caches the
decision for the rest of the call. The AVX logical instructions operate
on all 256 bits and require no AVX2 support. Floating-point multiplication
and addition remain separate. The loop passes are disabled for debug
and sanitizer builds, and general-registers-only builds skip SIMD.

`compiler/tinyasm/` contains the jihoo port of tinyasm, including its
encoder, assembler, ELF and COFF writers, x86-64 Linux JIT, demo, and tests.
For standalone UEFI builds, `tinyasm/pe.jh` resolves references directly
from the assembler output and emits a PE32+ image with base relocations. It is
part of the compiler source tree and builds with the bootstrap seed.

The compiler is written in jihoo, in `compiler/`, and a released build of
it bootstraps the next ([Self-hosting](self-hosting.md)).

| file | what |
|------|------|
| `lex.jh`, `parse.jh`, `ast.jh` | tokens and the syntax tree; newlines end statements |
| `load.jh` | finds and parses every imported module, picking per-target and per-profile files |
| `types.jh` | interned types and their memory layout |
| `sema.jh`, `body.jh`, `pat.jh`, `builtins.jh` | names, types, generic instances, and lowering to MIR |
| `mir.jh` | the intermediate representation |
| `elab.jh` | initialization: use after move, drop elaboration and drop flags |
| `check.jh` | the borrow kernel: exclusivity and the lifetimes of views |
| `effects.jh` | structural checks for `#[no_alloc]` and `#[no_panic]` |
| `extent.jh` | exact shape and coordinate checks for certified slice access |
| `service.jh` | foreground compilation with shared parsing and checked results |
| `native_cache.jh`, `cache.jh` | keys for checked ELF objects and shared atomic cache storage |
| `extras/llvm/compat.jh`, `extras/llvm/llvm.jh` | optional driver and MIR to LLVM IR text |
| `extras/llvm/backend.native.jh`, `extras/llvm/backend.jh` | optional LLVM 23 C API on native Linux and availability diagnostics on other hosts |
| `wasm_direct.jh`, `wasm_flow.jh`, `wasm_binary.jh` | checked MIR to structured WebAssembly and binary sections |
| `wasm_numeric.jh`, `wasm_wide.jh`, `wasm_exports.jh` | scalar and 128-bit operations, C ABI export wrappers |
| `extras/llvm/wasm.jh` | LLVM IR support and the optional clang driver for wasm32 |
| `tinyasm_backend.jh`, `tinyasm/` | x86-64 and AArch64 MIR lowering, instruction encoding and ELF or COFF emission |
| `debug_source.jh`, `tinyasm_dwarf.jh` | shared source positions and tinyasm's DWARF line tables and stack variables |
| `format.jh` | `jihoo fmt`: layout from tokens and parser list boundaries |
| `lsp.jh`, `lib/jihoo/json.jh` | `jihoo lsp`: the language server and the JSON it reads and writes |
| `main.jh` | the `jihoo` command |

## Sema

Sema checks and lowers in one pass per function instance. A generic
function is checked per instance, with its compile-time arguments known, as
in Zig: an instance is a declaration and its arguments, and calls make
instances, which a queue lowers one by one. Every non-generic function of
the program is lowered too, so it is checked even if nothing calls it.

Names are looked up in local variables, then compile-time parameters, then
the module, then the prelude's modules, then builtins. Methods are looked up
in the type's impls, then in impls of traits; impl heads are matched against
types to bind their parameters.

Sema decides how each value is used: a place in a value position moves (or
copies, if plain); a place passed to a borrowed parameter is borrowed; an
`inout` argument is borrowed mutably. It inserts a `Drop` for every owned
local at the end of its scope, and at `return` and `break`.

The jihoo lowerer also tracks statically known closure functions by MIR
place, including immutable aliases and captures inside lifted functions.
Specialization selects a function while passing its ordinary environment
value; borrow checking still sees the environment and its captures. A
callback with known inputs and an unknown generic result is first checked
with those input types, then its full signature participates in generic
argument inference. The same inference applies to comptime callbacks.

## MIR

A function is a control-flow graph over *places*: a local followed by
fields, variant payloads, array indices and dereferences. Statements assign
rvalues to places, mark locals live and dead, drop places, and forget
locals whose parts were taken. Terminators jump, switch, call, assert and
return. Every move, copy, borrow and drop is explicit, which is what the two
checking passes read.

`jihoo emit-mir file.jh` prints it.

## Compile-time interpreter

`compiler/interp.jh` executes MIR for `const` initializers, `comptime`
expressions, array lengths and compile-time arguments. Simple arithmetic
still uses sema's constant folder. Other expressions use the normal lowerer
with a compile-time environment and no runtime locals. Reachable function
instances are lowered on demand, without draining the enclosing function's
pending queue.

Before execution, snapshots of the expression and reachable functions pass
elaboration and the borrow kernel. The runtime compilation pipeline retains
its original bodies. The interpreter follows basic blocks and call frames,
with bounded execution, recursion and allocation. Its memory is separate
from the compiler's address space: pointers encode allocation identities
and offsets, with checks for lifetime, bounds, initialization and pointer
bytes. Layout and enum payload offsets come from the target's `Types`.
Scalar results become MIR constants, strings become static strings, and
aggregates without addresses become `Const.Bytes`.

## Elaboration

`elab.jh` follows which locals hold a value at every point. Using a local
that may have been moved is an error; a drop of a moved local is removed;
a local moved on some paths only gets a flag, and its drop checks it.

## The borrow kernel

`check.jh` does not trust sema. It finds every borrow in the MIR (a loan of
a place, held by a local), follows loans through views (copies, aggregates,
calls that return views, `inout` arguments that are views), and computes
which locals are used later. A loan lasts while some local holding it is
used later. Then it checks every access against the loans that last there:

- a place borrowed mutably may not be used through anything else;
- a place borrowed may not be changed, moved or dropped;
- a returned view may only borrow what the parameters point to.

Before checking calls, the kernel derives a relation between argument
origins, returned views and stores into mutable/interior view arguments.
It propagates origins through MIR with a fixed point over function bodies,
including recursive call cycles: when a function's relation grows, only its
direct callers are inferred again, and inside a body only blocks whose
incoming loans changed are revisited. The loans of all locals at a point are
one flat bit vector, so joining and copying block states does not allocate
per local. Call sites use the resulting relations
instead of assuming every call stores every input borrow. These relations
are computed by the borrow kernel, not supplied by sema. Calls without a
known body keep the conservative rule. Raw reads that can manufacture views
retain all result origins; raw writes and calls exposing raw pointers retain
all possible store origins, except that a closure argument is not stored
where no closure type can be (a comparison given to `sort_by` on a
`Vec(str)`): its loans reach a place only as the closure itself. Each
argument has a second origin, what the place it borrows holds: a raw read
through a borrow of a `#[view]` type gives that origin, not the argument's
own, and so does a result read through such a call (an iterator adapter's
item). A call site turns it into the argument's loans without the borrows
of the places it points into, so an item collected from a vector's
iterator borrows the vector, not the iterator. A pointer local that only
holds a view's data pointer, an offset of it or a borrow cast to a
pointer carries those loans, so the view made from it (`s[a..b]`, an
element of a slice, an array made a slice) borrows what they borrowed. An
element read out of a view carries what the elements hold: inferring, the
inner origins of the arguments the view came from; checking, the view's
loans without the borrows of the locals it is made from (`backing`); a view made from
another view's pointer that the function was given, or read through a
borrowed argument, borrows that view's own or inner origin, and a raw read
of an integer, float or bool is no way to a borrow. Compile-time snapshots compute their own effects
from the reachable, prepared bodies before execution.

The idea comes from proof checkers such as Horn: a large untrusted part
(sema) produces something a small part checks in full, so a bug in the
large part becomes a compile error and not a dangling pointer.

## Effect attributes

After elaboration and borrow checking succeed, `check.program` runs
`effects.check` once. For each effect with a marked function instance, the
checker finds direct causes such as allocations, assertions and unknown
calls. It propagates them through direct calls and drops until no more
functions gain the effect. This covers `check`, code generation and LSP.
`JIHOO_NO_ELAB` bypasses these checks only for raw `emit-mir` dumps.

Certified slice accesses are checked separately during lowering. The
[extent checker](../language/extents.md) validates the bounds of these
accesses before MIR is emitted, so they introduce no bounds assertion for
[`#[no_panic]`](../language/effects.md) to reject.

## Code generation

Native instruction selection and standalone linking are described above.
The optional `extras/llvm/compat.jh` entry point imports the shared
driver and implements its `Compatibility` interface. The standalone
compiler starts this sibling executable only for commands requesting it.

With `JIHOO_BACKEND=llvm`, the compiler writes LLVM IR as text in memory. `backend` loads LLVM 23's
shared library, verifies and optimizes the module with the new pass manager,
then emits an object through the target machine C API. A large executable's
module, once optimized whole, is emitted in up to eight units on separate
threads, each reading the optimized bitcode into its own LLVM context and
keeping its run of functions ([Command line](../reference/command-line.md#environment)). Native LLVM linking uses
a C driver for libc startup files. The LLVM path uses `ld.lld` for freestanding
code and its COFF linker for UEFI. The compiler needs no LLVM headers or C++ shim to build.
`JIHOO_BACKEND=clang` retains the previous pipeline for comparisons.

The IR writer in `extras/llvm/llvm.jh` uses the following conventions.

- every local is an `alloca`; `mem2reg` and SROA make registers of them;
- fields are byte offsets, computed once in `types.jh`, which also lays out
  enums (a tag, then each variant's fields);
- aggregates are copied with `memcpy`, passed by pointer and returned
  through `sret`;
- borrowed parameters are pointers with `noalias` and `dereferenceable`
  (`readonly` for shared borrows), which the borrow rules make true;
- overflow checks use LLVM's `*.with.overflow` intrinsics, panics are cold
  and `noreturn`;
- destructors are glue functions per type: the `Drop` impl, then the parts.

The C `main` stores `argc` and `argv` and calls the program's `main`; a
freestanding program gets a `_start` in module-level assembly, and
definitions of `memcpy`, `memmove`, `memset` and `memcmp`. A UEFI program
(triple `x86_64-unknown-windows` or `aarch64-unknown-windows`, so a COFF
object with the Windows calling convention) gets `efi_main`, the same
memory functions, `__chkstk` in module-level assembly, and a `jihoo.panic`
and traps that write to the firmware's console and end the image through
the boot services' `Exit`. `cabi.jh` classifies C arguments for System V,
AAPCS64 and Win64.

## Written to be ported

The compiler was first written in Rust and ported to jihoo line by line,
and it keeps the rules that made that possible: data refers to other data
by index (`TyId`, `Local`, `BlockId`, `FnId`), references are only
parameters (except the syntax tree, which sema reads through raw pointers),
and the code uses enums, `match`, `Vec`, `Map` and `String`.
