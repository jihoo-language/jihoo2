#!/usr/bin/env bash
# Releases a new version of jihoo, then makes it the seed.
#
#   scripts/bump-version.sh release 0.1.2   # on main: bump, commit, tag, push, wait for binaries
#   scripts/bump-version.sh seed 0.1.2      # vendor and pin the released seed archives
#
# `release` sets the compiler's version (compiler/main.jh) and the download
# links in the getting started page and the site's install command, commits "Release <version>", tags
# v<version>, pushes both and waits for .github/workflows/release.yml to attach
# the x86_64 and aarch64 archives. `seed` verifies both released archives
# against their published checksums, replaces bootstrap/'s copies, and writes
# their version and hashes to bootstrap/VERSION and bootstrap/SHA256SUMS. It
# commits locally on the current branch. Check it with `./dev bootstrap`
# before opening a pull request. See docs/internals/self-hosting.md.
set -euo pipefail

repo=jihoo-language/jihoo2
root=$(git rev-parse --show-toplevel)
cd "$root"

usage() {
  echo "usage: $0 release|seed <version>" >&2
  exit 2
}

[ $# -eq 2 ] || usage
cmd=$1
version=${2#v}
tag=v$version
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || { echo "bad version: $version" >&2; exit 2; }

clean() {
  git diff --quiet && git diff --cached --quiet ||
    { echo "the working tree has changes" >&2; exit 1; }
}

release() {
  clean
  [ "$(git branch --show-current)" = main ] || { echo "release from main" >&2; exit 1; }
  git fetch -q origin main --tags
  [ "$(git rev-parse HEAD)" = "$(git rev-parse origin/main)" ] ||
    { echo "main is not origin/main" >&2; exit 1; }
  if git rev-parse -q --verify "refs/tags/$tag" >/dev/null; then
    echo "$tag already exists; a released archive is never replaced" >&2
    exit 1
  fi

  # Validate every input before editing any file. In particular, a missing or
  # duplicated compiler VERSION must not leave a partially bumped checkout.
  old=$(sed -n 's/^const VERSION = "\(.*\)"$/\1/p' compiler/main.jh)
  [[ $old =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] ||
    { echo "expected one compiler VERSION in compiler/main.jh" >&2; exit 1; }
  [ "$version" != "$old" ] || { echo "version is already $version" >&2; exit 1; }
  page=site/src/content/docs/start/getting-started.md
  grep -Eq 'releases/download/v[0-9.]+/jihoo-v[0-9.]+-' "$page" &&
    grep -Eq 'jihoo-v[0-9.]+-x86_64-linux/bin' "$page" ||
    { echo "missing release references in $page" >&2; exit 1; }
  site=site/src/lib/site.ts
  [ "$(grep -c "^export const RELEASE = '[0-9.]*';$" "$site")" = 1 ] ||
    { echo "expected one RELEASE in $site" >&2; exit 1; }

  sed -i "s/^const VERSION = \".*\"$/const VERSION = \"$version\"/" compiler/main.jh
  sed -i "s|releases/download/v[0-9.]*/jihoo-v[0-9.]*-|releases/download/$tag/jihoo-$tag-|g; \
          s|jihoo-v[0-9.]*-x86_64-linux/bin|jihoo-$tag-x86_64-linux/bin|g" "$page"
  sed -i "s/^export const RELEASE = '[0-9.]*';$/export const RELEASE = '$version';/" "$site"
  git add compiler/main.jh "$page" "$site"
  git commit -q -m "Release $version" -m "Version $old becomes $version in compiler/main.jh, and the getting started page and the site's install command download $tag."
  git tag -a "$tag" -m "jihoo $tag"
  git push origin main "$tag"

  echo "waiting for the release workflow of $tag"
  # A tag can also trigger a skipped create run. Wait for the push of
  # this commit to appear, even if GitHub lists the create run first.
  commit=$(git rev-parse HEAD)
  for attempt in {1..24}; do
    run=$(gh run list -R "$repo" --workflow release.yml --branch "$tag" \
      --event push --commit "$commit" --limit 1 --json databaseId -q '.[0].databaseId // empty')
    [[ $run =~ ^[0-9]+$ ]] && break
    sleep 5
  done
  [[ $run =~ ^[0-9]+$ ]] || {
    echo "Pushed $tag but no release run appeared for $commit. Check https://github.com/$repo/actions/workflows/release.yml" >&2
    exit 1
  }
  gh run watch -R "$repo" "$run" --exit-status --interval 15
  gh release view -R "$repo" "$tag" --json assets -q '.assets[].name'
}

seed() {
  clean
  gh release view -R "$repo" "$tag" >/dev/null
  seed_tmp=$(mktemp -d)
  trap 'rm -rf -- "$seed_tmp"' EXIT
  # Validate the complete candidate, including both ELF architectures,
  # before replacing any part of the working seed.
  mkdir "$seed_tmp/bootstrap"
  echo "$version" > "$seed_tmp/bootstrap/VERSION"
  for arch in x86_64 aarch64; do
    archive=jihoo-$tag-$arch-linux.tar.gz
    gh release download -R "$repo" "$tag" --dir "$seed_tmp" \
      --pattern "$archive" --pattern "$archive.sha256"
    mapfile -t checksum_lines < "$seed_tmp/$archive.sha256"
    [ "${#checksum_lines[@]}" -eq 1 ] || { echo "invalid checksum file: $archive" >&2; exit 1; }
    read -r digest filename extra <<< "${checksum_lines[0]}"
    [[ $digest =~ ^[0-9a-fA-F]{64}$ && $filename == "$archive" && -z $extra ]] || \
      { echo "invalid checksum record: $archive" >&2; exit 1; }
    (cd "$seed_tmp" && printf '%s  %s\n' "$digest" "$archive" | sha256sum --check --strict)
    name=jihoo-$arch-linux.tar.gz
    mv "$seed_tmp/$archive" "$seed_tmp/bootstrap/$name"
    printf '%s  %s\n' "${digest,,}" "$name" >> "$seed_tmp/bootstrap/SHA256SUMS"
  done
  python3 tests/bootstrap_seed.py --root "$seed_tmp"
  install -m644 "$seed_tmp/bootstrap/"* bootstrap/
  git diff --stat
  python3 tests/bootstrap_seed.py
  git add bootstrap/VERSION bootstrap/SHA256SUMS bootstrap/jihoo-*-linux.tar.gz
  git commit -q -m "Bootstrap from $version" -m "Vendor the exact released $tag archives and pin their hashes, so compiler/ and the lib/ it imports may use what that compiler knows."
  echo "Committed the seed. Verify it with ./dev bootstrap"
}

case $cmd in
  release) release ;;
  seed) seed ;;
  *) usage ;;
esac
