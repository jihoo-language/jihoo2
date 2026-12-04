# Bootstrap seed

These files are byte-for-byte copies of the selected jihoo release archives.
Their version is in `VERSION` and their SHA-256 hashes in `SHA256SUMS`
(`sha256sum -c SHA256SUMS` checks them); their fixed local names keep only the
current pair in the checkout. `jihoo_seed` in `graft.graft` unpacks the one for
the machine; the released compiler runs unpatched.

The current seed is jihoo2 v0.3.0:

| Local file | Original release asset | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| `jihoo-x86_64-linux.tar.gz` | [x86_64 archive](https://github.com/jihoo-language/jihoo2/releases/download/v0.3.0/jihoo-v0.3.0-x86_64-linux.tar.gz) | 1,135,458 | `f13fd694850839400f0feeac59a6db4d042b699d38a1d0d2108d3529c8edbc35` |
| `jihoo-aarch64-linux.tar.gz` | [aarch64 archive](https://github.com/jihoo-language/jihoo2/releases/download/v0.3.0/jihoo-v0.3.0-aarch64-linux.tar.gz) | 1,071,339 | `b3b75a7c60fb0f416d5b3574161310821a62f7bd645a8277ba5b4acf5aff034b` |

Each archive contains the compiler, its standard library and Apache-2.0 license.
No binaries were rebuilt or recompressed for vendoring: both were checked
against the release's published `.sha256` files by `scripts/bump-version.sh seed`.

Run `python3 tests/bootstrap_seed.py` to check the current pair. To select a
new release, use `scripts/bump-version.sh seed X.Y.Z`, then review and test its
commit before pushing. `VERSION` and `SHA256SUMS` are authoritative if this table falls behind.

See [self-hosting](../docs/internals/self-hosting.md) for the release process,
offline limits and bootstrap trust assumptions. Do not use Git LFS here or
replace an archive with an unverified rebuild.
