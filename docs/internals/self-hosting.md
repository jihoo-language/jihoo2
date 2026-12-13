# Self-hosting

The compiler in `compiler/` is written in jihoo. A successful bootstrap
produces a compiler that can reproduce its own executable byte for byte.
The original Rust compiler bootstrapped the port for one release, 0.1.1.
The [history](#history) below describes that earlier comparison.

## Stages

- **Stage 0** is the [bundled seed](../../bootstrap/README.md) for x86_64 or
  aarch64 Linux. `./dev` checks the host archive against `bootstrap/SHA256SUMS`
  and looks up the executable under the version in `bootstrap/VERSION`.
- **Stage 1** is `compiler/main.jh` built by the seed. From v0.6.0 the seed
  uses tinyasm and its built-in ELF linker to build both the development
  manager and the first compiler against the host glibc runtime.
- **Stage 2** is the current source built by stage 1 using the same backend
  and linker by default.
- **Stage 3** is the same source built by stage 2. Stages 2 and 3 have
  the same source compiler, target, options and link method. Their bytes
  must match, including the ELF headers and linked data.

## Bootstrap and packaging

```sh
./dev --fast bootstrap
out/jihoo --version
./dev --fast test --suite selfhost
```

An explicit bootstrap always runs all three builds at `-O2 --no-cache`.
It writes into a private temporary directory and checks for source changes
during the build. Only a passing comparison publishes `out/stage1` and
`out/jihoo` (stage 2). The command prints the SHA-256 of the latter.
Ordinary [local iteration](testing.md#focused-local-feedback) uses
separate tools and can skip this work entirely.

The selfhost suite builds another compiler at `-O1`. Both compilers
process the same groups of up to 64 sources from `compiler/`, `lib/`,
`scripts/`, `examples/` and `tests/` for x86_64 and aarch64. The suite
compares nonempty object bytes on success and compares exit status,
stdout and stderr for every input, including invalid and missing files.
Compilation of the compiler and development manager must succeed. This
exercises the native code generators on both architectures without a
cross linker or LLVM. The [test suites](testing.md#the-runner) separately
check program behavior and diagnostic expectations.

## The seed and releases

Pushing a tag `vX.Y.Z` runs
[the release workflow](../../.github/workflows/release.yml) on x86_64 and
aarch64. It bootstraps both hosts and reproduces the native and static
release compilers with `--release`. The static executable must have neither
an ELF interpreter nor a dynamic segment. The workflow extracts and tests
both archives outside the checkout before publishing either.

Each `jihoo-vX.Y.Z-<arch>-linux.tar.gz` includes the following files.

- `bin/jihoo` uses tinyasm and direct WebAssembly emission.
- `bin/jihoo-static` uses Linux system calls and has no libc dependency.
- `bin/jihoo-compat` supplies optional LLVM IR, LLVM C API and clang code
  generation. The `bin/jihoo-llvm` symlink selects LLVM 23. Standalone
  native builds also work when the compatibility driver is absent.
- `share/jihoo/lib/` contains the modules for these compilers.
- `share/jihoo/jihoo.wasm` and `share/jihoo/wasi.cjs` are the WASI compiler
  and its Node.js runner.

For a local static compiler, use the built-in linker from this checkout.

```sh
./dev
out/dev-jihoo build --freestanding --release compiler/main.jh -o out/jihoo-static
out/jihoo-static run --freestanding examples/hello.jh
```

The compiler, Jihoo development scripts and library code they import must
remain compatible with the seed. Introduce new language features in stages.

1. Add the feature, tests and documentation. Keep its use out of seed-built
   code until the seed understands it.
2. Tag a release and let the workflow attach the binaries.
3. Run `scripts/bump-version.sh seed X.Y.Z` from a clean checkout. It verifies
   both archives against their published checksums, updates the versions
   and hashes and commits the result locally. Review the diff and run
   `./dev --fast bootstrap`. Label the pull request `full-ci` for both hosts.
4. Use the feature in seed-built sources.

Never replace a released archive. Git carries the pinned compiler pair so
a checkout can bootstrap offline with the host tools installed. CI uses
`python3 tests/bootstrap_seed.py` to verify both archive hashes, layouts and
ELF architectures without executing the binaries. Additional suite tools
such as QEMU and Node.js are separate dependencies.

Each seed update adds binary data to Git history, so keep only the current
pair in the working tree and update the seed only when needed. Git LFS is
not used: its extra download service would reintroduce an external
dependency. These released binaries remain a trusted bootstrap input;
vendoring them does not prove their correspondence with source or remove
the compiler's other trust assumptions.

## kaguyaOS

The freestanding x86-64 compiler can rebuild itself under the static
Linux ABI in kaguyaOS. Build the host compiler with `./dev`, then run
`KAGUYA_JIHOO=selfhost ./run.sh` in a sibling kaguyaOS checkout with
its development environment active. The VM has 1 GiB of RAM by default.
The guest sets [`JIHOO_ELF_BASE`](../reference/command-line.md#the-tinyasm-backend)
to `0x400000000000` so the compiler fits above the firmware mappings.

Run these commands at the guest prompt. The first build uses the
installed seed. The second uses the compiler just built in the guest.
Both use the built-in ELF linker.

```text
jihoo build --no-cache --freestanding --release compiler/main.jh -o jihoo2
./jihoo2 build --no-cache --freestanding --release compiler/main.jh -o jihoo3
./jihoo3 build --freestanding lib/compare.jh -o compare
./compare jihoo2 jihoo3
```

The comparison checks every byte and prints the SHA-256 digest on
success. After shutdown, `python3 tools/gpu-smoke.py --selfhost --shutdown`
in the kaguyaOS checkout repeats the test in a disposable snapshot.

On a self-hosting image with `/user` and `/lib/runtime.o`, use the rebuilt
compiler to [link a native KEF](../reference/command-line.md#native-kaguyaos-programs)
and run it under a fresh name. The installed `/cat.kef` stays in place.

```text
./jihoo3 build --target kaguya /user/cat.jh -o mycat.kef
./mycat.kef /user/cat.jh
```

For the complete QEMU system build, use `KAGUYA_JIHOO=system ./run.sh`
in kaguyaOS. Choose **1**, type `rebuild all` and wait for the build to
finish. Then type `reboot` and choose **2**. The guest builds its ABI
assembler with Jihoo, assembles the runtime and kernel sources, and links
the EFI kernel with `JIHOO_LINKER=tinyasm`. The rebuilt shell can repeat
the build with `rebuild all /build/jihoo3`. The kaguyaOS test
`python3 tools/gpu-smoke.py --system --shutdown` edits the kernel in a
disposable snapshot and compares the builds on both sides of the reboot.

## WebAssembly

The compiler also runs as a [WASI command](../language/webassembly.md#run-the-compiler-inside-wasi).
For a focused check, start with a compiler built from this checkout and
Node.js 24 on `PATH`.

```sh
python3 tests/wasm_host.py --compiler out/dev-jihoo --selfhost
```

This builds a WASI compiler on Linux with the default 1 MiB linear stack. It checks
the version, dependency manifest and diagnostics, then compares the
WebAssembly module and two freestanding ELF images produced from the
same input on both hosts. With `--selfhost`, the WASI compiler compiles
its own sources and the test compares both modules byte for byte. WASI
uses one worker and reports peak linear memory in `--time-passes`.

To include the optional textual IR writer in a static or WASI compiler,
build the compatibility entry point directly. These hosts cannot use a
Linux sibling driver to emit IR.

```sh
out/jihoo build --freestanding --release -I compiler extras/llvm/compat.jh -o out/static-compat
out/jihoo build --target wasm32 --release --wasm-stack-size 33554432 \
  -I compiler extras/llvm/compat.jh -o out/compat.wasm
```

The [compatibility test](testing.md#explicit-suite-and-release-validation)
compares the IR from Linux, static and WASI hosts on all three targets.

## History

### Pass by pass, compared all the way

The port went one pass at a time, in the order the compiler runs them. Each
pass got a command that prints what it makes, in both compilers, in the
same format (`emit-tokens`, `emit-ast`, `emit-program`, `emit-mir` with and
without `JIHOO_NO_ELAB`, `emit-llvm`); `crates/jihoo/tests/selfhost.rs` built stage 1 and ran both
compilers on every `.jh` file of the repository, comparing output, errors
and exit status byte for byte, and ran the examples built by each.
Error messages were part of the comparison. Inputs meant to exercise one
pass live in `tests/selfhost/<pass>/`, and stay as inputs of the
`selfhost` suite. A `// load-args: ...` line in a file gives the commands
that load a program more options (`-I dir`, `--target aarch64`).

| step | jihoo | Rust | compared by | state |
|------|-------|------|-------------|-------|
| 1 | `diag.jh`, `lex.jh` | `diag.rs`, `lex.rs` | `emit-tokens` | done |
| 2 | `ast.jh`, `parse.jh` | `ast.rs`, `parse.rs` | `emit-ast` (`astdump.rs`, `astdump.jh`) | done |
| 3 | `load.jh`, `target.jh`, `os.jh` | `load.rs`, `target.rs` | `emit-program` (every module, its file and imports, then its tree) | done |
| 4 | `types.jh`, `mir.jh`, `sema.jh`, `body.jh`, `pat.jh`, `builtins.jh` | `types.rs`, `mir.rs`, `sema/` | `emit-mir` before elaboration (`JIHOO_NO_ELAB=1`), and the errors of `tests/fail` | done |
| 5 | `elab.jh`, `check.jh` | `elab.rs`, `check.rs` | `emit-mir`, `tests/fail` | done |
| 6 | `llvm.jh`, `main.jh` (the driver) | `llvm.rs`, `main.rs` | `emit-llvm` for both targets; `run` of `tests/run` and `examples` | done |
| 7 | stage 2 | | stage 2's `emit-llvm` against stage 1's, on everything | done |

Sema (step 4) is half of the compiler, about 6,000 of its 12,000 lines:
`sema/mod.rs` and `consts.rs` became `sema.jh`, `body.rs` `body.jh`,
`pat.rs` `pat.jh` and `builtins.rs` `builtins.jh`. Every program loads the
prelude, which uses nearly the whole language, so `emit-mir` on ordinary
programs could only agree once almost all of sema was ported. Until then
the comparison ran on small programs in `tests/selfhost/sema/` compiled
with `--no-prelude` (an option for this only, in both compilers), grown
feature by feature; they stay, as tests of single features and of sema's
errors. Now `emit-mir` agrees on every file in the repository, the
standard library and `compiler/` included.

Elaboration and the borrow kernel (step 5) followed: `emit-mir` is now
compared twice, before elaboration (`JIHOO_NO_ELAB=1`, which shows a
difference in sema alone) and after it, with borrows checked, so the
errors of `tests/fail` agree too. Inputs for drop flags and moved values
are in `tests/selfhost/elab/`.

The code generator (step 6) is compared by `emit-llvm`, on the host target
and on aarch64, and the driver by building and running the test programs
with each compiler. At that stage both drivers loaded LLVM 21's shared library through
the C API to verify, optimize and emit objects. Native linking uses a C
driver through `std.process`, and freestanding linking uses lld directly.
The previous clang pipeline is available with `JIHOO_BACKEND=clang` for
comparisons. Stage 1 builds stage 2 (step 7).

The Rust `Sema` keeps references into the syntax tree (`&'a ast::FnDecl`).
In jihoo a `ref T` read out of a table (`self.fns[f].decl`) carries the
borrow of the table, since there are no lifetimes to say that it points
elsewhere; changing `self` while holding it is then an error. The port
keeps raw pointers into the tree instead (`*ast.FnDecl`), read through
`sema.at`: the tree outlives sema and never changes, which is what Rust's
`'a` says.

### How the port is written

The Rust compiler was written to be ported: index-based data (`TyId`,
`Local`, `FnId`), references only as parameters, enums, `match`, `Vec` and
`HashMap`. The port follows it closely, function by function, so that a
change to one compiler can be carried to the other. Where jihoo has a
better way the port takes it and says so in a comment; so far:

- A token's kind is a plain enum (`lex.Tok`), compared with `==`, and its
  payload (name, value, operator) lives in the `Token`. The parser tests
  token kinds constantly, and a plain enum compares without a `match`.
- Enum variants with named fields (`StmtKind::Let { .. }` in Rust) become
  variants holding a struct.
- `format!` becomes `String` building with `push_str` and `show`.
- Rust's `Display` for floats, which messages use, is `fmt.push_f64`
  (the shortest `%e` that reads back exactly, through libc).
- What `std` does not offer yet (whether a file exists, canonical paths,
  the running program's path, the system's reason for a failure, worded
  like Rust's `io::Error`) is in `os.jh`, over libc. The host target comes
  from the loader's own per-target files: `host.x86_64.jh` and
  `host.aarch64.jh`.
- Types are interned by a short text spelling the kind out
  (`types.kind_key`), where Rust hashes the `TyKind` with a derived
  `Hash`. jihoo has `derive` now, but `compiler/` may use it only once a
  release that has it is the seed.
- The code generator's many `format!` lines become `fmt.f`, which fills
  `{}` in a template from a slice of `str`s. Its `Gen` owns the program
  (Rust's borrows it), and takes a function's body out while writing it,
  since writing reads the rest of the program and adds types. The label
  of the block being written is kept as blocks start, where Rust finds it
  in the text written so far.

### The end of the Rust compiler

Once the compiler in jihoo built itself, it became the one installed and
the one the language changed in, and the Rust compiler was frozen: it
changed only so that it still built `compiler/`, which used only the
language it knew. Version 0.1.1 was the first release whose binaries are
the compiler in jihoo; it became the seed, and the Rust compiler, its
tests (now `tests/runner.jh`) and Cargo were removed.

### What porting has found

Writing a large program in jihoo is also a test of jihoo. Problems found so
far, each fixed in the Rust compiler with a test:

- `for _ in 0..n` was rejected ("a range loop binds one name").
- `Vec.first` and `Vec.last` did not compile: the borrow kernel rejected
  returning a reborrow (`&*r`) of a `ref` that a call had returned, though
  `r`'s own loans were checked. (`tests/run/borrows_ok.jh`,
  `tests/fail/borrow_return_reborrow_local.jh`.)
- A struct pattern could not name its type through an alias
  (`type Stmt = ast.Stmt`, then `Stmt { kind, .. }`), though an enum
  variant pattern could. (`tests/run/structs.jh`.)
- There was no way to take the values of a `Vec` one by one: `for x in v`
  borrows. `Vec.into_iter()` now gives them away. (`tests/run/drops.jh`.)
- A debug build of the Rust compiler overflowed its stack on deeply nested
  code before the parser's depth limit stopped it; it now runs on a thread
  with a 256 MiB stack.
- Two nested `for` loops, the inner one over a part of the outer one's
  element, were rejected (`m` changed while borrowed). The kernel gave the
  loans of a call with an `inout` view argument to every local sharing any
  loan with that argument, which included the outer iterator. It now gives
  them to what the argument borrows (`&mut v` → `v`, through reborrows).
  The old rule also missed the case it was for: after `v.push(s.as_str())`
  with `v: Vec(str)`, `s` could change while `v` still pointed into it.
  (`tests/run/loops.jh`, `tests/fail/borrow_view_pushed*.jh`.) The first
  version of that fix went too far and rejected keeping a loop's element
  after its iteration (`last = w.as_str()`, `views.push(w.as_str())`); a
  local is exempt from its own loans, a value moved out of a local no
  longer carries that local's loans on itself, and giving a reference a
  new value no longer conflicts with reborrows through its old one.
  (`tests/run/borrows_ok.jh`.)
- Moving a part out of a call's result (`self.struct_layout(ts).1`) was an
  internal error: the rest of the temporary was dropped whole. Its other
  parts are now dropped when the part moves out (`tests/run/temp_parts.jh`,
  `tests/fail/move_part_of_drop.jh`).
- Language gaps filled while porting `sema/mod.rs`, each with tests and
  documentation: patterns see through `ref`/`inout` values
  (`Some(Circle(r))` on an `Option(ref Shape)`; `tests/run/ref_patterns.jh`);
  a `ref T` value can be passed where a `T` is borrowed; a `ref Vec(T)`
  value can be looped over and indexed; a generic function whose type
  parameter is a borrow (`mem.replace` in `Map(K, ref V).insert`) returns
  it as a value instead of a place; and a value that is not a view (a
  number, a raw pointer) no longer carries the loans of the container it
  was read from.
- Left as they are, and documented in
  [Coming from Rust](../language/from-rust.md): a `match` arm cannot hand
  out a borrowed part as its value, and `None` alone in an `if` arm needs
  the type written.
- A method called on a `ref T` value (`self.types.variants(t).unwrap()`)
  was looked up on the borrow first, so `.clone()` copied the borrow and
  the result still borrowed `self`. It was left that way while porting;
  since then the `T`'s method comes first (`tests/run/ref_values.jh`).
  Porting the rest of sema found no
  compiler bugs; it used `|` patterns that bind names (not supported) and
  `==` on a payload-free enum (needs `Eq`), both documented already.
- The Rust code generator wrote its declarations of external functions in
  `HashMap` order, so its IR differed from run to run; they are now in the
  order first needed, in both compilers.
- A module named `llvm` could not be compiled: its functions' symbols
  began with `llvm.`, which LLVM keeps for intrinsics (the code generator
  in jihoo is `llvm.jh`). Such symbols now get a `_` in front
  (`tests/run/module_llvm.jh`).
- The compiler in jihoo needs a large stack for deeply nested code, as
  the Rust one does: at the parser's depth limit, 498 nested calls take
  sema 16 MiB of stack built at `-O1` or `-O2` and 48 MiB at `-O0` (every
  temporary has its own stack slot), more than the 8 MiB a main thread
  usually gets. Like the Rust compiler it runs on a thread with a 256 MiB
  stack (`std.os_thread.with_stack` uses pthreads for native builds and
  Linux `clone` for freestanding builds). `tests/run/deep_nesting.jh` is code as deep as
  the parser accepts, and `tests/fail/nested_too_deeply.jh` one level more.
- Writing the code generator also met two limits, left as they are:
  string literals cannot span lines (long texts use `\n`), and `Map` has
  no `clone`.

And differences from Rust that are by design, now documented in
[Coming from Rust](../language/from-rust.md): `let (var a, b)`, and
`match` using up a whole owned variable on every path.

### `i128` and `u128`

Sema folds constants in `i128` (a `u64` and a negative number both fit) and
MIR keeps integer constants that way, so jihoo gained `i128` and `u128`
before step 4. A 128-bit constant is held as its bit pattern and folded at
that width (`fold_128` in `consts.rs`); freestanding programs get LLVM's
128-bit helpers from `std/rt.jh`, tested against libgcc's on
both targets. Literals stay at most 64 bits for now. Adding `i128`
also found that a shift ignored the type its context expected:
`let b: u8 = 1 << 3` was an error (`tests/run/int128.jh`).

## Known issues

- A function returning `ref` whose last expression borrows one of its
  locals (`fn first() -> ref i64 { let p = P { x: 1 }; p.x }`) gets
  "`p` is used here after it was moved away" from elaboration: the
  block's scope ends before the result is written. With `return p.x` the
  borrow kernel says "`p` goes away here while it is still borrowed"
  (`tests/fail/borrow_return_local_ref.jh`). The first
  message should be the second.

