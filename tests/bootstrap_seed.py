#!/usr/bin/env python3
"""Check both vendored release archives against bootstrap/SHA256SUMS and
bootstrap/VERSION, without network access or execution."""
from pathlib import Path
import argparse
import hashlib
import re
import tarfile

ROOT = Path(__file__).resolve().parents[1]


def pins(root):
    """The seed's version and each archive's SHA-256, from bootstrap/."""
    version = (root / 'bootstrap' / 'VERSION').read_text().strip()
    if not re.fullmatch(r'[0-9]+\.[0-9]+\.[0-9]+', version):
        raise ValueError(f'bootstrap/VERSION: bad version {version!r}')
    hashes = {}
    for line in (root / 'bootstrap' / 'SHA256SUMS').read_text().splitlines():
        record = re.fullmatch(r'([0-9a-f]{64})  (jihoo-[a-z0-9_]+-linux\.tar\.gz)', line)
        if record is None or record[2] in hashes:
            raise ValueError(f'bootstrap/SHA256SUMS: bad record {line!r}')
        hashes[record[2]] = record[1]
    return version, hashes


def check(root=ROOT):
    version, hashes = pins(root)
    native = tuple(map(int, version.split('.'))) >= (0, 6, 0)
    for system, machine in [('x86_64-linux', 62), ('aarch64-linux', 183)]:
        archive = root / 'bootstrap' / f'jihoo-{system}.tar.gz'
        if archive.name not in hashes:
            raise ValueError(f'bootstrap/SHA256SUMS: no record for {archive.name}')
        contents = archive.read_bytes()
        if hashlib.sha256(contents).hexdigest() != hashes[archive.name]:
            raise ValueError(f'{archive.name}: SHA-256 differs from bootstrap/SHA256SUMS')
        prefix = f'jihoo-v{version}-{system}'
        with tarfile.open(archive, 'r:gz') as tar:
            alias = f'{prefix}/bin/jihoo-llvm'
            members = {}
            for member in tar.getmembers():
                if member.name in members:
                    raise ValueError(f'{archive.name}: duplicate member {member.name!r}')
                members[member.name] = member
                if member.name == alias and member.issym() and member.linkname in ('jihoo', 'jihoo-compat'):
                    continue
                parts = Path(member.name).parts
                if not parts or parts[0] != prefix or '..' in parts or not (member.isfile() or member.isdir()):
                    raise ValueError(f'{archive.name}: unexpected member {member.name!r}')
            files = ['LICENSE', 'share/jihoo/lib/std/prelude.jh']
            binaries = ['jihoo']
            if native:
                if alias not in members or members[alias].linkname != 'jihoo-compat':
                    raise ValueError(f'{archive.name}: jihoo-llvm must point to jihoo-compat')
                files.extend(['share/jihoo/jihoo.wasm', 'share/jihoo/wasi.cjs'])
            if native or f'{prefix}/bin/jihoo-static' in members:
                binaries.append('jihoo-static')
            if alias not in members:
                binaries.append('jihoo-tinyasm')
            elif not members[alias].issym():
                raise ValueError(f'{archive.name}: expected a jihoo-llvm alias')
            elif members[alias].linkname == 'jihoo-compat':
                binaries.append('jihoo-compat')
            for name in files:
                member = members.get(f'{prefix}/{name}')
                if member is None or not member.isfile() or not member.size:
                    raise ValueError(f'{archive.name}: missing regular file {name}')
            for binary in binaries:
                member = members.get(f'{prefix}/bin/{binary}')
                if member is None or not member.isfile() or not member.mode & 0o111:
                    raise ValueError(f'{archive.name}: missing executable {binary}')
                compiler = tar.extractfile(member)
                header = compiler.read(20)
                if (header[:6] != b'\x7fELF\x02\x01' or len(header) != 20 or
                        int.from_bytes(header[18:20], 'little') != machine):
                    raise ValueError(f'{archive.name}: compiler architecture differs from {system}')
        print(f'{archive.name}: {len(contents):,} bytes, release v{version}, SHA-256 and ELF architecture verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=ROOT, help='directory containing bootstrap/')
    check(parser.parse_args().root)
