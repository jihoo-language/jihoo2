# Bootstrap seed

These files are byte-for-byte copies of the selected jihoo2 release archives.
The version is pinned in [`VERSION`](VERSION) and the SHA-256 hashes in
[`SHA256SUMS`](SHA256SUMS). Run `sha256sum -c SHA256SUMS` from `bootstrap/`
to check both copies. `jihoo_seed` in `graft.graft` unpacks the archive for
the machine. For v0.5.0, `seed-driver` runs the unmodified `jihoo-tinyasm`
under its original name. It sets `JIHOO_CC` only for the seed so `seed-cc`
can link its objects directly with GNU ld and Debian's glibc startup files.
The original LLVM driver is available as `jihoo-llvm`. Releases that already
include the `jihoo-llvm` symlink bypass these adapters.

For the original download of `jihoo-<arch>-linux.tar.gz`, open tag `vX.Y.Z`
in the [jihoo2 releases](https://github.com/jihoo-language/jihoo2/releases),
using `X.Y.Z` from `VERSION`. Select `jihoo-vX.Y.Z-<arch>-linux.tar.gz`
for `x86_64` or `aarch64`.

Each archive contains the compiler, its standard library and Apache-2.0 license.
`scripts/bump-version.sh seed` checks both archives against the release's
published `.sha256` files before copying them into `bootstrap/`.

Run `python3 tests/bootstrap_seed.py` to check the current pair. To select a
new release, use `scripts/bump-version.sh seed X.Y.Z`, then review and test its
commit before pushing.

See [self-hosting](../docs/internals/self-hosting.md) for the release process,
offline limits and bootstrap trust assumptions. Do not use Git LFS here or
replace an archive with an unverified rebuild.
