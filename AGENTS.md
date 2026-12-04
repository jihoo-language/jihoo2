# Repository instructions

Write README.md, documentation, and source comments in English. Register new
documentation pages in `docs/README.md`. Keep `compiler/` and the standard
library it imports compatible with the seed (`bootstrap/VERSION`, now 0.3.0).
See [CLAUDE.md](CLAUDE.md) for the language, architecture and test conventions.

## Environment

Everything comes from `graft.graft`, pinned by `graft.lock`
([graft](https://github.com/graft-os/graft): Debian 13 packages, LLVM 23's
release tarball and the seed in `bootstrap/`). There is no Nix. Work inside
`graft develop` (or `direnv allow`): there `jihoo` is the seed, `JIHOO_PATH`
is the checkout's `lib/`, and `JIHOO_CC`, `JIHOO_LD`, `JIHOO_LLVM` (and on
x86_64 the UEFI variables) are set. Without entering the shell, run one
command in it with `graft develop -c <cmd>`. After changing `graft.graft`,
run `graft lock --arch x86_64 --arch aarch64` and commit `graft.lock`.

```sh
graft task bootstrap      # seed -> stage 1 -> stage 2 (out/jihoo), same IR
graft task test           # every suite against out/jihoo
graft task test -- check fail   # some suites
```

## Fast, quiet iteration

After building `out/jihoo` from the seed once, use the current compiler and
opt-in caches for ordinary edits. Select the affected suites or use
`JIHOO_TEST` to filter cases by path. In the dev shell:

```sh
export JIHOO_THREADS=4 JIHOO_CACHE_DIR=out/.jihoo-cache
out/jihoo build -O2 compiler/main.jh -o out/next
mv out/next out/jihoo
out/jihoo fmt compiler lib --write
JIHOO_COMPILER=out/jihoo jihoo run tests/runner.jh -- --cache check fail
JIHOO_TEST=erasure JIHOO_COMPILER=out/jihoo jihoo run tests/runner.jh -- --cache run
```

## Before pushing, and CI

Rebuild with the seed and run the uncached suites once after iteration. The
selfhost suite compares stage 1 and stage 2 LLVM output and diagnostics on
x86_64 and aarch64; uefi runs only on x86_64 (QEMU).

```sh
env -u JIHOO_CACHE_DIR graft task bootstrap
out/jihoo fmt compiler lib --write
env -u JIHOO_CACHE_DIR -u JIHOO_TEST_CACHE -u JIHOO_TEST graft task test
```

CI (`.github/workflows/test.yml`) has two tiers. **core**, on every pull
request (x86_64: bootstrap, then format, check, run, test, fail, verify and
lsp), is what a pull request waits for. **full**, on main and on pull
requests labeled `full-ci`, runs every suite on x86_64 and aarch64 plus the
benchmark checks; a failure there after merging is fixed by a following pull
request. Add the `full-ci` label to pull requests that change the backend,
the targets, threads, UEFI or the seed.
