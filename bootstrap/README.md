# Bootstrap seed

These files are byte-for-byte copies of the selected jihoo2 release archives.
The version is pinned in [`VERSION`](VERSION) and the SHA-256 hashes in
[`SHA256SUMS`](SHA256SUMS). Run `sha256sum -c SHA256SUMS` from `bootstrap/`
to check both copies.

[`./dev`](../dev) verifies the archive for the running host and unpacks the
native `bin/jihoo` as `out/.dev/jihoo`. From v0.6.0 the seed emits machine
code with tinyasm and links it directly against the host glibc runtime.
The default bootstrap uses no external linker or C development files.

The development manager builds against the archive's standard library. The
compiler under development and test runner build against this checkout's
`lib/`. The archives themselves are never rewritten by `./dev`.

For the original download of `jihoo-<arch>-linux.tar.gz`, open tag `vX.Y.Z`
in the [jihoo2 releases](https://github.com/jihoo-language/jihoo2/releases),
using `X.Y.Z` from `VERSION`. Select `jihoo-vX.Y.Z-<arch>-linux.tar.gz`
for `x86_64` or `aarch64`.

Each archive contains the compiler, its standard library and Apache-2.0 license.
`scripts/bump-version.sh seed` checks both archives against the published
`.sha256` files and verifies the archive layout and ELF architectures in a
temporary directory before copying the pair into `bootstrap/`.

Run `python3 tests/bootstrap_seed.py` to check the current pair. To select a
new release, use `scripts/bump-version.sh seed X.Y.Z`, then review and test its
commit before pushing.

See [self-hosting](../docs/internals/self-hosting.md) for the release process,
offline limits and bootstrap trust assumptions. Do not use Git LFS here or
replace an archive with an unverified rebuild.
