# Repository instructions

Write README.md, documentation, and source comments in English. Register new
documentation pages in `docs/README.md`.

Keep `compiler/` and the standard-library modules it imports compatible with
the pinned 0.3.0 seed. Build with LLVM 23 and the configured Jihoo toolchain.

```sh
"$SEED" build -O2 compiler/main.jh -o out/jihoo
out/jihoo fmt compiler lib --write
JIHOO_COMPILER=out/jihoo "$SEED" run tests/runner.jh -- format check run test fail verify examples lsp selfhost
```

Use the selfhost suite to compare stage 1 and stage 2 LLVM output and
diagnostics for both x86_64 and aarch64. See [CLAUDE.md](CLAUDE.md) for syntax,
environment setup, and test conventions.
