#!/usr/bin/env python3
"""Pack a directory of 8.3 files into a FAT32 ESP image and unpack it back.

Used by tests/runner.jh so QEMU mounts a real raw FAT32 disk image instead of
vvfat's read-write mode (fat:rw:), which hits an internal QEMU assertion once
a session rewrites enough files.
"""

import os
from pathlib import Path
import struct
import sys


SECTOR = 512
PART_START = 2048
RESERVED = 32
NUM_FATS = 2
MIN_CLUSTERS = 66560  # >= 65525 required by the FAT32 specification
EXTRA_CLUSTERS = 32768  # 16 MiB free space for UEFI shell output files
EOC = 0x0FFFFFFF


def to_83(name: str) -> bytes:
    upper = name.upper()
    if "." in upper:
        stem, ext = upper.split(".", 1)
    else:
        stem, ext = upper, ""
    if not stem or len(stem) > 8 or len(ext) > 3 or "." in ext:
        raise ValueError(f"not an 8.3 filename: {name}")
    return stem.ljust(8, " ").encode("ascii") + ext.ljust(3, " ").encode("ascii")


def from_83(raw: bytes) -> str:
    stem = raw[:8].decode("ascii").rstrip(" ")
    ext = raw[8:11].decode("ascii").rstrip(" ")
    return f"{stem}.{ext}" if ext else stem


def clusters_for(size: int) -> int:
    return (size + SECTOR - 1) // SECTOR


def pack(src_dir: Path, img_path: Path) -> None:
    # Collect tree: list of (rel_parts_upper, is_dir, data_bytes)
    # Build directory hierarchy as nested dicts: name -> dict (dir) or bytes (file).
    tree: dict = {}
    for root, dirs, files in os.walk(src_dir):
        dirs.sort()
        files.sort()
        rel = Path(root).relative_to(src_dir)
        node = tree
        for part in rel.parts:
            node = node.setdefault(part.upper(), {})
        for d in dirs:
            node.setdefault(d.upper(), {})
        for f in files:
            node[f.upper()] = (Path(root) / f).read_bytes()

    # Allocate clusters starting at cluster 2 (root dir).
    next_cluster = 2
    fat_chains: list[tuple[int, int]] = []  # (start_cluster, count)
    cluster_data: dict[int, bytes] = {}

    def alloc_blob(data: bytes) -> int:
        nonlocal next_cluster
        n = clusters_for(len(data))
        if n == 0:
            return 0
        start = next_cluster
        next_cluster += n
        fat_chains.append((start, n))
        padded = data.ljust(n * SECTOR, b"\x00")
        for i in range(n):
            cluster_data[start + i] = padded[i * SECTOR : (i + 1) * SECTOR]
        return start

    def build_dir(entries: dict, parent_cluster: int, is_root: bool) -> int:
        nonlocal next_cluster
        # Reserve space for directory entries: (. and .. if not root) + children.
        n_entries = len(entries) + (0 if is_root else 2)
        dir_clusters = max(1, clusters_for(n_entries * 32))
        my_cluster = next_cluster
        next_cluster += dir_clusters
        fat_chains.append((my_cluster, dir_clusters))

        raw = bytearray()
        if not is_root:
            raw += make_dirent(b".          ", 0x10, my_cluster, 0)
            raw += make_dirent(b"..         ", 0x10, parent_cluster, 0)

        for name in sorted(entries.keys()):
            val = entries[name]
            short = to_83(name)
            if isinstance(val, dict):
                child_cluster = build_dir(val, 0 if is_root else my_cluster, False)
                raw += make_dirent(short, 0x10, child_cluster, 0)
            else:
                first_cluster = alloc_blob(val)
                raw += make_dirent(short, 0x20, first_cluster, len(val))

        padded = bytes(raw).ljust(dir_clusters * SECTOR, b"\x00")
        for i in range(dir_clusters):
            cluster_data[my_cluster + i] = padded[i * SECTOR : (i + 1) * SECTOR]
        return my_cluster

    root_cluster = build_dir(tree, 0, True)
    assert root_cluster == 2

    used_clusters = next_cluster - 2
    data_clusters = max(MIN_CLUSTERS, used_clusters + EXTRA_CLUSTERS)
    fat_entries = data_clusters + 2
    fat_sectors = (fat_entries * 4 + SECTOR - 1) // SECTOR
    part_sectors = RESERVED + NUM_FATS * fat_sectors + data_clusters
    total_sectors = PART_START + part_sectors

    # Build FAT table.
    fat = bytearray(fat_sectors * SECTOR)
    struct.pack_into("<II", fat, 0, 0x0FFFFFF8, 0x0FFFFFFF)
    for start, count in fat_chains:
        for i in range(count - 1):
            struct.pack_into("<I", fat, (start + i) * 4, start + i + 1)
        struct.pack_into("<I", fat, (start + count - 1) * 4, EOC)

    # Build MBR.
    mbr = bytearray(SECTOR)
    # Partition 1: EFI System Partition (0xEF), LBA start=PART_START, size=part_sectors.
    struct.pack_into("<BBBBBBBBII", mbr, 446, 0x00, 0xFE, 0xFF, 0xFF, 0xEF, 0xFE, 0xFF, 0xFF, PART_START, part_sectors)
    struct.pack_into("<H", mbr, 510, 0xAA55)

    # Build FAT32 BPB.
    bpb = bytearray(SECTOR)
    bpb[0:3] = b"\xEB\x58\x90"
    bpb[3:11] = b"JIHOOESP"
    struct.pack_into("<HBHBHHBHHHII", bpb, 11,
                     SECTOR, 1, RESERVED, NUM_FATS, 0, 0, 0xF8, 0, 63, 255, PART_START, part_sectors)
    struct.pack_into("<IHHIHH", bpb, 36, fat_sectors, 0, 0, root_cluster, 1, 6)
    struct.pack_into("<BBBI11s8s", bpb, 64, 0x80, 0, 0x29, 0x12345678, b"JIHOO UEFI ", b"FAT32   ")
    struct.pack_into("<H", bpb, 510, 0xAA55)

    # Build FSInfo.
    fsinfo = bytearray(SECTOR)
    struct.pack_into("<I", fsinfo, 0, 0x41615252)
    struct.pack_into("<III", fsinfo, 484, 0x61417272, data_clusters - used_clusters, next_cluster)
    struct.pack_into("<H", fsinfo, 510, 0xAA55)

    data_start = PART_START + RESERVED + NUM_FATS * fat_sectors

    with img_path.open("wb") as f:
        f.truncate(total_sectors * SECTOR)
        f.seek(0)
        f.write(mbr)
        f.seek(PART_START * SECTOR)
        f.write(bpb)
        f.seek((PART_START + 1) * SECTOR)
        f.write(fsinfo)
        f.seek((PART_START + 6) * SECTOR)
        f.write(bpb)
        for i in range(NUM_FATS):
            f.seek((PART_START + RESERVED + i * fat_sectors) * SECTOR)
            f.write(fat)
        for cluster, blob in cluster_data.items():
            f.seek((data_start + (cluster - 2)) * SECTOR)
            f.write(blob)


def make_dirent(short_name: bytes, attr: int, cluster: int, size: int) -> bytes:
    hi = (cluster >> 16) & 0xFFFF
    lo = cluster & 0xFFFF
    return struct.pack("<11sBBBHHHHHHHI", short_name, attr, 0, 0, 0, 0, 0, hi, 0, 0, lo, size)


def unpack(img_path: Path, dst_dir: Path) -> None:
    data = img_path.read_bytes()
    part_lba = struct.unpack_from("<I", data, 446 + 8)[0]
    bpb_off = part_lba * SECTOR
    bps, spc, reserved, nfats = struct.unpack_from("<HBHB", data, bpb_off + 11)
    fat_sectors, _, _, root_cluster = struct.unpack_from("<IHHI", data, bpb_off + 36)
    cluster_size = bps * spc
    fat_off = (part_lba + reserved) * bps
    data_off = (part_lba + reserved + nfats * fat_sectors) * bps

    def read_chain(start: int) -> bytes:
        if start < 2:
            return b""
        out = bytearray()
        cur = start
        seen = 0
        while 2 <= cur < 0x0FFFFFF8:
            seen += 1
            if seen > 1_000_000:
                raise RuntimeError("cycle in FAT32 cluster chain")
            off = data_off + (cur - 2) * cluster_size
            out += data[off : off + cluster_size]
            cur = struct.unpack_from("<I", data, fat_off + cur * 4)[0] & 0x0FFFFFFF
        return bytes(out)

    # Map uppercase paths back to existing host case where present.
    existing: dict[tuple[str, ...], Path] = {}
    for root, dirs, files in os.walk(dst_dir):
        rel = Path(root).relative_to(dst_dir)
        for name in files:
            key = tuple(p.upper() for p in (*rel.parts, name))
            existing[key] = Path(root) / name

    def walk_dir(cluster: int, rel: tuple[str, ...]) -> None:
        raw = read_chain(cluster)
        for off in range(0, len(raw), 32):
            entry = raw[off : off + 32]
            if len(entry) < 32 or entry[0] == 0x00:
                break
            if entry[0] == 0xE5:
                continue
            attr = entry[11]
            if attr == 0x0F or (attr & 0x08):  # LFN or volume label
                continue
            name = from_83(entry[:11])
            if name in (".", ".."):
                continue
            hi, _, _, lo, size = struct.unpack_from("<HHHHI", entry, 20)
            first = (hi << 16) | lo
            key = (*rel, name)
            if attr & 0x10:
                walk_dir(first, key)
            elif name.endswith((".OUT", ".ERR", ".ST")):
                target = existing.get(key)
                if target is None:
                    target = dst_dir.joinpath(*(p.lower() for p in key))
                    target.parent.mkdir(parents=True, exist_ok=True)
                content = read_chain(first)[:size]
                target.write_bytes(content)

    walk_dir(root_cluster, ())


def main() -> None:
    if len(sys.argv) != 4 or sys.argv[1] not in ("pack", "unpack"):
        sys.exit("usage: uefi_fat.py pack <dir> <img.raw> | unpack <img.raw> <dir>")
    if sys.argv[1] == "pack":
        pack(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        unpack(Path(sys.argv[2]), Path(sys.argv[3]))


if __name__ == "__main__":
    main()
