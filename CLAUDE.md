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

Everything comes from `graft.graft`, pinned by `graft.lock`
([graft](https://github.com/graft-os/graft): Debian 13 packages, LLVM 23's
release tarball, and the seed: the compiler of the release in `bootstrap/`).
There is no Rust and no Nix. Work inside `graft develop` (or `direnv allow`),
where `jihoo` is the seed and `JIHOO_PATH` is the checkout's `lib/`; for tools
not in the dev shell use `graft run debian#<pkg> -- <cmd>`, or add them to
`graft.graft` and run `graft lock --arch x86_64 --arch aarch64`.

```sh
python3 scripts/dev.py                          # in the dev shell: prepare out/dev-jihoo; no tests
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
out/dev-jihoo emit-llvm examples/hello.jh         # the LLVM IR it writes
graft task bootstrap                             # seed → stage 1 → stage 2 (out/jihoo), same IR
graft build -o result                            # the same, as ./result/bin/jihoo with its lib/
```

The compiler writes LLVM IR text in memory and uses LLVM 23's C API
(`JIHOO_LLVM`) to optimize and emit objects. `JIHOO_CC` is the native linker
driver; `JIHOO_LD` is the freestanding linker. `JIHOO_BACKEND=clang` keeps
the previous pipeline for comparison. `import` searches the importing file's directory, `-I` dirs,
`JIHOO_PATH`, then the `lib/` or `share/jihoo/lib` above the compiler's binary.

## Tests

For ordinary development and AI agent work, test the smallest relevant set of
cases. Skip compiler builds and tests for docs-only changes. Do not bootstrap
or run whole suites as a routine check.

```sh
graft task dev -- tests/run/basics.jh tests/fail/borrow_mut_twice.jh
# In an open graft develop shell:
python3 scripts/dev.py tests/run/basics.jh
```

`graft task dev` prepares `out/dev-jihoo` and builds `out/dev-runner` only
when needed. The seed builds these tools with `-O0 --no-verify` and a
single-unit clang backend: their contracts aren't proved, but runtime checks
remain. Selected cases keep the normal verifier, backend, and ownership
checks. The task runs only named cases with `--cache` in a clean, pinned
environment. Runs are serialized per checkout and default to one allowed
CPU (`JIHOO_THREADS` overrides the limit). This is focused feedback, not CI.

For a syntax, type, and borrow check without building a compiler, run
`graft develop -c jihoo check compiler/main.jh`. For compiler contract
changes, use `JIHOO_THREADS=1 out/dev-jihoo check --verify compiler/main.jh`
in the dev shell or explicit full validation if needed.

CI uses `out/jihoo` from `graft task bootstrap`, then runs core
(`graft task test -- format check run test fail verify lsp`) on every pull
request and full (`graft task test`, every suite on both architectures) on
main and on pull requests labeled `full-ci`. Label changes to the backend,
targets, threads, UEFI or the seed. See [Testing](docs/internals/testing.md)
for the direct runner and scenario-specific checks, and [AGENTS.md](AGENTS.md)
for explicit pre-push code validation.

- `tests/run/*.jh`: `//> text` lines are expected stdout in order, `// exit: N`
  the exit status (a trap is 132), `// args: a b` the arguments.
- `compiler/` and `lib/` are formatted: the `format` suite runs
  `fmt --check` on them, so format the files you edit with
  `out/dev-jihoo fmt`; it breaks long expressions
  after their operators (`+`, `&&`) as well as long lists.
- `tests/test/*.jh`: run with `jihoo test`, with the same directives; the
  output is the list of tests and results. `lib/` files keep `#[test]`
  functions at their end, run by `jihoo test lib/<dir>/<file>.jh`.
- `tests/fail/*.jh`: each `// error: text` must appear in the compile error
  (with `// verify`, the error of verification, from `emit-llvm`),
  and no `// no-error: text` may.
  Add one for every error the compiler should give, especially borrow rules.
- `selfhost`: the tested compiler builds `compiler/main.jh`, and the result must
  write the same `emit-llvm` (both targets, errors included) for every `.jh` file.
- After changing ownership, drops or the std library, run relevant programs
  under valgrind (`-O0`, see `docs/internals/testing.md`).
- `JIHOO_NO_ELAB=1 jihoo emit-mir f.jh` prints MIR before elaboration and
  checking, to debug those passes.

## Architecture

```
source.jh → lex/parse → load → sema (check + lower) → MIR → elab → check → llvm (text) → LLVM C API → object → linker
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
- `llvm.jh`: allocas + byte offsets + memcpy; aggregates by pointer, `sret`;
  `noalias` on borrowed params; drop glue per type. `backend.jh`: the LLVM C API.
- Layout lives once in `types.jh` (C-like structs; enums = tag then fields).
- Views (`str`, slices, closures, borrows, types containing them, `#[view]`
  structs) carry loans; `types.is_view`.

Data is index-based (`TyId`-like `u32`s, `Local`, `FnId`), with references
only as parameters and enums/match/Vec/Map. Each pass has a dump command
(`emit-tokens`, `emit-ast`, `emit-program`, `emit-mir` with and without
`JIHOO_NO_ELAB`, `emit-obligations`, `emit-llvm`).

## Self-hosting and releases

`compiler/` and the `lib/std` it imports use only what the seed (the latest
release in `bootstrap/`, pinned by `bootstrap/VERSION` and `bootstrap/SHA256SUMS`)
knows. To use a new feature there: add it without using it in `compiler/`, tag a
release (`.github/workflows/release.yml` attaches x86_64 and aarch64 binaries),
move the seed with `scripts/bump-version.sh seed X.Y.Z`, then use it. Never
replace a released archive. `graft task bootstrap` (and `graft build`) checks
that stage 1 (built by the seed) and stage 2 (built by stage 1) write the same
IR for `compiler/main.jh`. See `docs/internals/self-hosting.md`.

## Standard library

`lib/std/*.jh`, in jihoo. `prelude.jh` is seen everywhere, plus modules it
`pub import`s. Files per profile/target: `sys.jh` (libc) vs
`sys.freestanding.jh` (syscalls + allocator), `sysno.<target>.jh`. Std modules
see each other's private items.

## Docs and website

`docs/` is the website's source (one Markdown file per page) along with `examples/*.jh`
(header comment becomes the page text). Every page must be listed in `docs/README.md`;
the site build (`site/`, Astro: `graft develop .#site`, then `cd site; npm ci; npm run build`)
fails on missing TOC entries or broken links/anchors. When a feature changes, update the
relevant `docs/` page, README's Status section and `docs/internals/roadmap.md` as appropriate.
Docs and comments are written in English.

## Commits

Commit messages: short imperative subject (e.g. "Closures in native programs"), then
prose paragraphs explaining what changed and why.
