# Repository instructions

Write README.md, documentation, and source comments in English. Register new
documentation pages in `docs/README.md`. Keep `compiler/`, the Jihoo development
scripts and the library modules they import compatible with the seed
(`bootstrap/VERSION`). See [CLAUDE.md](CLAUDE.md) for the language, architecture
and test conventions.

## Environment

Run `./dev` from a Linux checkout on x86_64 or aarch64. It verifies the
bundled archive and prepares the tools offline. On glibc Linux, the seed
and the compilers it builds use tinyasm and the built-in ELF linker.
Ordinary Jihoo checks and tests need no external compiler, linker or LLVM
installation. C fixtures use the system C compiler. See
[Testing](docs/internals/testing.md) for suite dependencies.

## Fast, quiet iteration

For ordinary development, including work by AI agents, run only the smallest
set of cases that covers the change. Do not routinely bootstrap or run entire
suites. Documentation-only changes need no compiler build or tests.

```sh
./dev                 # prepare out/dev-jihoo without building the runner
./dev test tests/run/basics.jh tests/fail/borrow_mut_twice.jh
./dev check compiler/main.jh     # check with the pinned seed
out/dev-jihoo fmt compiler/main.jh --write
```

The seed builds private tools with tinyasm at `-O0`. The tests exercise the
new compiler's ownership checks, effect checks and backend. Runs serialize per
checkout and default to approximately half of one allowed CPU. Use `--fast`
to remove the pauses or set `JIHOO_THREADS` to request a CPU budget.
`./dev test` without paths runs affected cases and selects the entire local
set the first time. Prefer exact paths for focused work.

## Before pushing code, and CI

For explicit pre-push validation of code changes, rebuild with the seed and
run the uncached suites once after iteration. The bootstrap checks executable
bytes. The selfhost suite compares native objects and diagnostics for x86_64
and aarch64. UEFI guests run on x86_64 with QEMU.

```sh
./dev --fast bootstrap
out/jihoo fmt compiler lib scripts --write
./dev --fast test --full
```

CI runs **core** on every pull request on x86_64. **Full** runs on main
and on pull requests labeled `full-ci` on x86_64 and aarch64, including
benchmark checks. Add `full-ci` for changes to the backend, targets, threads,
UEFI or seed. It also requests the optional LLVM 23 compatibility job.
