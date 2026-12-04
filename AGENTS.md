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

## Fast, quiet iteration

For ordinary development, including work by AI agents, run only the smallest
set of cases that covers the change. Do not routinely bootstrap or run entire
suites. Documentation-only changes need no compiler build or tests.

```sh
graft task dev   # prepare out/dev-jihoo; no tests and no runner build
graft task dev -- tests/run/basics.jh tests/fail/borrow_mut_twice.jh
# Inside an open graft develop shell, skip starting another shell:
python3 scripts/dev.py tests/run/basics.jh
out/dev-jihoo fmt compiler/main.jh --write  # format an edited file
```

The task reuses private local tools (`out/dev-jihoo` and, only when needed,
`out/dev-runner`). It runs only the exact cases named, with `--cache` and a
clean, pinned environment. Runs are serialized per checkout and default to
one allowed CPU; set `JIHOO_THREADS` to override that limit.

The seed builds only the dev tools with `-O0 --no-verify` and the single-unit
clang backend. Their contracts aren't proved, but runtime checks remain.
Requested cases and CI still use their normal verifier, backend, and ownership
checks. For a quick syntax, type, and borrow check without building a compiler,
use `graft develop -c jihoo check compiler/main.jh`. For compiler contract
changes, run `JIHOO_THREADS=1 out/dev-jihoo check --verify compiler/main.jh`
inside the dev shell, or do explicit full validation when needed. See
[Testing](docs/internals/testing.md#focused-local-feedback) for supported cases
and the direct runner for specialized environments.

## Before pushing code, and CI

For explicit pre-push validation of code changes, rebuild with the seed and
run the uncached suites once after iteration. The selfhost suite compares
stage 1 and stage 2 LLVM output and diagnostics on x86_64 and aarch64; uefi
runs only on x86_64 (QEMU).

```sh
env -u JIHOO_CACHE_DIR graft task bootstrap  # seed -> stage 1 -> stage 2 (out/jihoo), same IR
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
