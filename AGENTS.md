# Repository instructions

Write README.md, documentation, and source comments in English. Register new
documentation pages in `docs/README.md`. Keep `compiler/` and the standard
library it imports compatible with the pinned 0.3.0 seed. Use the configured
LLVM 23 toolchain. See [CLAUDE.md](CLAUDE.md) for setup and test conventions.

## Fast, quiet iteration

After building `out/jihoo` from the seed once, use the current compiler and
opt-in caches for ordinary edits. Select the affected suites or use
`JIHOO_TEST` to filter cases by path.

```sh
export JIHOO_THREADS=4 JIHOO_CACHE_DIR=out/.jihoo-cache
out/jihoo build -O2 compiler/main.jh -o out/next
mv out/next out/jihoo
out/jihoo fmt compiler lib --write
JIHOO_COMPILER=out/jihoo "$SEED" run tests/runner.jh -- --cache check fail
JIHOO_TEST=erasure JIHOO_COMPILER=out/jihoo "$SEED" run tests/runner.jh -- --cache run
```

## Full pre-commit and CI verification

Rebuild with the seed and run the full uncached suites once after iteration.
The selfhost suite compares stage 1 and stage 2 LLVM output and diagnostics
on x86_64 and aarch64.

```sh
env -u JIHOO_CACHE_DIR "$SEED" build -O2 compiler/main.jh -o out/jihoo
out/jihoo fmt compiler lib --write
env -u JIHOO_CACHE_DIR -u JIHOO_TEST_CACHE -u JIHOO_TEST \
  JIHOO_COMPILER=out/jihoo "$SEED" run tests/runner.jh -- \
  format check run test fail verify examples backend lsp selfhost
```
