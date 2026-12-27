#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare two independently supplied Mac archives without executing either."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import tarfile
import tempfile
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rattle_macos_archive as archive

BLOCK = 1 << 20
MAX_COMPRESSED = 256 * BLOCK
MAX_EXPANDED = 1152 * BLOCK


def snapshot(path, dest, checksum):
    """Keep the bytes we checked. Never reopen a supplied path to inspect them."""
    if not hasattr(os, "O_NOFOLLOW") or not hasattr(os, "O_NONBLOCK"):
        raise ValueError("requires POSIX file flags")
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    with os.fdopen(os.open(path, flags), "rb") as src, dest.open("xb") as out:
        info = os.fstat(src.fileno())
        if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= MAX_COMPRESSED:
            raise ValueError("invalid archive")
        remaining = info.st_size
        while remaining:
            data = src.read(min(BLOCK, remaining))
            if not data:
                raise ValueError("short archive")
            out.write(data)
            remaining -= len(data)
        if src.read(1):
            raise ValueError("archive grew")
    if archive.sha(dest) != checksum:
        raise ValueError("wrong digest")
    return info


def same_bytes(first, second):
    with first.open("rb") as a, second.open("rb") as b:
        while True:
            block = a.read(BLOCK)
            if block != b.read(BLOCK):
                return False
            if not block:
                return True


def tar_digest(path):
    """Read through the gzip footer, including padding after the tar end marker."""
    digest = hashlib.sha256()
    size = 0
    with gzip.open(path, "rb") as stream:
        for data in iter(lambda: stream.read(BLOCK), b""):
            size += len(data)
            if size > MAX_EXPANDED:
                raise ValueError("oversized archive")
            digest.update(data)
    return digest.hexdigest()


def inspect(path, root, checksum, commit, version):
    root.mkdir()
    tar_sha = tar_digest(path)
    kit = archive.unpack(path, root, checksum)
    observed = archive.inspect_package(kit, commit)
    if observed["version"] != version:
        raise ValueError("unexpected release version")
    files = {p.relative_to(kit): archive.sha(p) for p in kit.rglob("*") if p.is_file()}
    return dict(observed, archive_sha256=checksum, tar_sha256=tar_sha), files


def compare(first, second, digests, commit, version):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        paths = root / "first.tgz", root / "second.tgz"
        a = snapshot(first, paths[0], digests[0])
        b = snapshot(second, paths[1], digests[1])
        if os.path.samestat(a, b):
            raise ValueError("same input file")
        left, files = inspect(paths[0], root / "first", digests[0], commit, version)
        right, other = inspect(paths[1], root / "second", digests[1], commit, version)
        changed = sum(files.get(name) != other.get(name) for name in files.keys() | other.keys())
        # Include SHA256SUMS in the comparison even though it cannot list itself.
        if changed:
            difference = "files"
        elif left["tar_sha256"] != right["tar_sha256"]:
            difference = "tar"
        elif not same_bytes(*paths):
            difference = "gzip"
        else:
            difference = None
        return {"schema": "a64-crosscheck.mac-archives.v1",
                "status": "mismatch" if difference else "identical",
                "difference": difference, "files_different": changed,
                "first": left, "second": right}


class Parser(argparse.ArgumentParser):
    def error(self, message):
        # argparse otherwise includes unknown arguments, which can be local paths.
        super().error("provide two distinct, valid archives matching the digests, commit and version")


def main(argv=None):
    parser = Parser(description=__doc__, allow_abbrev=False)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    parser.add_argument("--sha256", nargs=2, required=True, metavar=("FIRST", "SECOND"))
    parser.add_argument("--commit", required=True)
    parser.add_argument("--expected-version", required=True)
    args = parser.parse_args(argv)
    try:
        report = compare(args.first, args.second, args.sha256, args.commit, args.expected_version)
    except (ValueError, OSError, EOFError, RecursionError, tarfile.TarError, zlib.error):
        parser.error("invalid archive pair")
    print(json.dumps(report, indent=2, sort_keys=True))
    return int(report["status"] != "identical")


if __name__ == "__main__":
    sys.exit(main())
