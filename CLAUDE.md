# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

jihoo is a systems language: as fast as C, memory-safe without lifetimes or a
GC. Every value has one owner; parameters borrow (`x: T`), borrow mutably
(`inout x: T`, called with `f(&x)`) or take (`sink x: T`). Values that own
memory move; `.clone()` copies. Generics are `comptime` parameters
(Zig-style, checked per instance). Two profiles: native (libc, the default)
and freestanding (`#![freestanding]`: syscalls, static binary). Targets are
x86_64 and aarch64 Linux. Version 0.1 is a rewrite; `docs/internals/redesign.md`
says why.

## Writing jihoo code

jihoo looks like Rust but differs in ways that are easy to get wrong
(`Vec(T)` not `Vec<T>`, `.` not `::`, `let x = place` borrows, no `if let`,
newlines end statements, range patterns include their end). Before writing or
reviewing `.jh` code, read `docs/language/from-rust.md` (the differences) and
`docs/reference/grammar.md` (the exact syntax, from `compiler/parse.jh`); `lib/std/` is
the largest body of idiomatic jihoo. When unsure whether something works,
compile a small program with `jihoo run` rather than guessing, and when you
find a difference the docs do not mention, add it to `from-rust.md` and a
test (`tests/run/from_rust.jh`).

## Environment and build

The checkout contains a checksum-pinned seed for both Linux hosts.
`./dev` verifies it offline, prepares the Jihoo manager with the pinned
library and builds the development compiler against this checkout's `lib/`.
See [Testing](docs/internals/testing.md) for host tools and suite dependencies.

```sh
./dev                                           # prepare out/dev-jihoo
out/dev-jihoo run examples/hello.jh              # compile + run
out/dev-jihoo check examples/hello.jh            # check without code generation
out/dev-jihoo check examples/hello.jh --error-format=json  # source diagnostics for editors
out/dev-jihoo fmt examples/hello.jh              # formatted source on stdout
out/dev-jihoo fmt examples/hello.jh --check      # check layout without rewriting
out/dev-jihoo fmt examples/hello.jh --width 80   # change the soft byte width
out/dev-jihoo fmt compiler lib --write           # rewrite every file that needs it
out/dev-jihoo lsp                                # language server on stdio
out/dev-jihoo run examples/calc.jh -- a b        # args after --
out/dev-jihoo test f.jh -- name                  # f.jh's #[test] functions (with `name`)
out/dev-jihoo build examples/freestanding.jh -o out/hello
out/dev-jihoo emit-mir examples/hello.jh          # the compiler's MIR
out/dev-jihoo daemon                             # one JSON argument array per line
./dev --fast bootstrap                           # compare stage 2 and stage 3
./dev --fast compat                              # optional LLVM and clang driver
```

The default backend is tinyasm with a built-in Linux linker. The v0.5.0
seed uses GNU ld. After `./dev compat`, `out/jihoo-llvm` selects LLVM 23.
An explicit `JIHOO_BACKEND` overrides the default.
`import` searches the importing file's directory, `-I` dirs,
`JIHOO_PATH`, then the `lib/` or `share/jihoo/lib` above the compiler's binary.

## Tests

For ordinary development and AI agent work, test the smallest relevant set of
cases. Skip compiler builds and tests for docs-only changes. Do not bootstrap
or run whole suites as a routine check.

```sh
./dev test tests/run/basics.jh tests/fail/borrow_mut_twice.jh
./dev check compiler/main.jh
```

The seed builds `out/dev-jihoo` and, when needed, `out/dev-runner` at `-O0`
with tinyasm. Cases use the new compiler's ownership and effect checks.
Exact cases use the local pass cache in a clean environment. `./dev test`
without paths selects affected cases, including the whole local set on
the first run. Commands serialize per checkout and default to half a CPU.
Use `--fast` to remove pauses or set `JIHOO_THREADS` to request a CPU budget.

CI uses `out/jihoo` from `./dev --fast bootstrap` and runs format, check,
run, test, fail and lsp on pull requests. Main and `full-ci` pull requests
run every native suite on both architectures. Label changes to the backend,
targets, threads, UEFI or seed. See [Testing](docs/internals/testing.md)
for focused checks and [AGENTS.md](AGENTS.md) for pre-push validation.

- `tests/run/*.jh`: `//> text` lines are expected stdout in order, `// exit: N`
  the exit status (a trap is 132), `// args: a b` the arguments.
- `compiler/`, `lib/` and `scripts/` are formatted. The `format` suite runs
  `fmt --check` on them, so format the files you edit with
  `out/dev-jihoo fmt`; it breaks long expressions
  after their operators (`+`, `&&`) as well as long lists.
- `tests/test/*.jh`: run with `jihoo test`, with the same directives; the
  output is the list of tests and results. `lib/` files keep `#[test]`
  functions at their end, run by `jihoo test lib/<dir>/<file>.jh`.
- `tests/fail/*.jh`: each `// error: text` must appear in the compile error
  from checked `emit-mir` and `check`, and no `// no-error: text` may.
  Add one for every error the compiler should give, especially borrow rules.
- `selfhost` checks native objects and diagnostics from the tested and rebuilt
  compilers for x86_64 and aarch64.
- After changing ownership, drops or the std library, run relevant programs
  under valgrind (`-O0`, see `docs/internals/testing.md`).
- `JIHOO_NO_ELAB=1 jihoo emit-mir f.jh` prints MIR before elaboration and
  checking, to debug those passes.

## Architecture

```
source.jh → lex/parse → load → sema (check + lower) → MIR → elab → borrow checks → effect attributes → tinyasm or direct WASM → executable
```

The compiler, in jihoo, `compiler/`:
- `sema.jh`: names, types, generic instances (`instance()`, a queue), lowering to
  MIR in one pass per instance (`body.jh`: expressions, calls, closures;
  `pat.jh`: match, destructuring, exhaustiveness; `builtins.jh`;
  `interp.jh`: compile-time evaluation of MIR). Sema inserts drops at scope ends and
  decides move/copy/borrow for each use.
- `elab.jh`: init dataflow → use-after-move errors, removes drops of moved
  values, adds drop flags.
- `check.jh`: the borrow kernel. Loans from `Ref`/`RefMut`, followed through
  view-typed locals, live while a holder is live (liveness), checked against
  every access. It must not trust sema.
- `effects.jh`: structural checks for `#[no_alloc]` and `#[no_panic]` after
  successful ownership checking.
- `tinyasm_backend.jh` and `tinyasm/` generate native objects and link ELF
  and PE images. `wasm_direct.jh` writes standalone WebAssembly.
- `service.jh` reuses parsed modules and the latest checked result for
  foreground daemon clients. `extras/llvm/` contains the optional driver.
- Layout lives once in `types.jh` (C-like structs; enums = tag then fields).
- Views (`str`, slices, closures, borrows, types containing them, `#[view]`
  structs) carry loans; `types.is_view`.

Data is index-based (`TyId`-like `u32`s, `Local`, `FnId`), with references
only as parameters and enums/match/Vec/Map. Each pass has a dump command
(`emit-tokens`, `emit-ast`, `emit-program`, `emit-mir` with and without
`JIHOO_NO_ELAB`, and optional `emit-llvm`).

## Self-hosting and releases

`compiler/` and the `lib/std` it imports use only what the seed (the latest
release in `bootstrap/`, pinned by `bootstrap/VERSION` and `bootstrap/SHA256SUMS`)
knows. To use a new feature there: add it without using it in `compiler/`, tag a
release (`.github/workflows/release.yml` attaches x86_64 and aarch64 binaries),
move the seed with `scripts/bump-version.sh seed X.Y.Z`, then use it. Never
replace a released archive. `./dev bootstrap` checks that stages 2 and 3
produce identical executables. Keep `scripts/*.jh` compatible with the
seed as well. See `docs/internals/self-hosting.md`.

## Standard library

`lib/std/*.jh`, in jihoo. `prelude.jh` is seen everywhere, plus modules it
`pub import`s. Files per profile/target: `sys.jh` (libc) vs
`sys.freestanding.jh` (syscalls + allocator), `sysno.<target>.jh`. Std modules
see each other's private items.

## Docs and website

`docs/` is the website's source (one Markdown file per page) along with `examples/*.jh`
(header comment becomes the page text). Every page must be listed in `docs/README.md`;
the Astro build (Node.js 24, `npm ci` and `npm run build` in `site/`)
fails on missing TOC entries or broken links/anchors. When a feature changes, update the
relevant `docs/` page, README's Status section and `docs/internals/roadmap.md` as appropriate.
Docs and comments are written in English.

## Commits

Commit messages: short imperative subject (e.g. "Closures in native programs"), then
prose paragraphs explaining what changed and why.
