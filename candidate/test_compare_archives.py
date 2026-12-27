# SPDX-License-Identifier: Apache-2.0
"""An equal version and equal file contents do not guarantee an identical archive."""
from contextlib import redirect_stderr, redirect_stdout
import gzip
import io
import json
import os
import shutil
import subprocess
import tarfile
from unittest.mock import patch

import compare_archives as compare
from test_inspect_candidate import PackageFixture


class TwoPackages(PackageFixture):
    def setUp(self):
        super().setUp()
        self.second = self.path.parent / "private Ω.tar.gz"

    def check_pair(self, code, *, checksum=None, commit=None, version=None, extra=()):
        args = [str(self.path), str(self.second), "--sha256", self.checksum,
                checksum or compare.archive.sha(self.second), "--commit", commit or self.commit,
                "--expected-version", version or self.version, *extra]
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err), \
                patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected executable")):
            if code == 2:
                with self.assertRaises(SystemExit) as caught:
                    compare.main(args)
                self.assertEqual(caught.exception.code, 2)
                self.assertFalse(out.getvalue())
                self.assertNotIn("private", err.getvalue())
                self.assertNotIn(str(self.path.parent), err.getvalue())
                return
            self.assertEqual(compare.main(args), code)
        self.assertFalse(err.getvalue())
        self.assertNotIn("private", out.getvalue())
        self.assertNotIn(str(self.path.parent), out.getvalue())
        return json.loads(out.getvalue())

    def test_equal_bytes(self):
        shutil.copyfile(self.path, self.second)
        r = self.check_pair(0)
        self.assertEqual(r["status"], "identical")
        self.assertEqual(r["first"], r["second"])
        self.assertIsNone(r["difference"])

    def test_gzip_header_changes_only(self):
        raw = bytearray(self.path.read_bytes())
        raw[4] ^= 1  # gzip mtime
        self.second.write_bytes(raw)
        r = self.check_pair(1)
        self.assertEqual(r["difference"], "gzip")
        self.assertEqual(r["first"]["tar_sha256"], r["second"]["tar_sha256"])

    def test_tar_metadata_changes_only(self):
        with tarfile.open(self.path, "r:gz") as src, tarfile.open(self.second, "w:gz") as dst:
            for item in src:
                data = src.extractfile(item) if item.isfile() else None
                item.mtime = 123
                item.pax_headers.pop("mtime", None)
                dst.addfile(item, data)
        r = self.check_pair(1)
        self.assertEqual(r["difference"], "tar")
        self.assertEqual(r["files_different"], 0)

    def test_an_extra_file_in_a_self_consistent_package(self):
        kit = self.path.parent / compare.archive.NAME
        extra = kit / "private.txt"
        extra.write_bytes(b"changed")
        extra.chmod(0o644)
        with (kit / "SHA256SUMS").open("a") as f:
            f.write(f"{compare.archive.sha(extra)} *{extra.name}\n")
        with tarfile.open(self.second, "w:gz") as dst:
            dst.add(kit, kit.name)
        r = self.check_pair(1)
        self.assertEqual(r["difference"], "files")
        self.assertEqual(r["files_different"], 2)  # includes SHA256SUMS

    def test_extra_path_does_not_appear_in_diagnostics(self):
        shutil.copyfile(self.path, self.second)
        self.check_pair(2, extra=[str(self.second)])

    def test_bad_identity_is_an_input_error(self):
        shutil.copyfile(self.path, self.second)
        self.check_pair(2, checksum="f" * 64)
        self.check_pair(2, version="0.1.0")
        self.check_pair(2, commit="f" * 40)

    def test_reject_corrupt_footer_even_if_its_digest_is_supplied(self):
        self.second.write_bytes(self.path.read_bytes()[:-4])
        self.check_pair(2)

    def test_reject_same_file_links_and_pipes(self):
        if os.name != "posix":
            self.skipTest("requires POSIX file types")
        self.second.hardlink_to(self.path)
        self.check_pair(2)
        self.second.unlink()
        self.second.symlink_to(self.path)
        self.check_pair(2)
        self.second.unlink()
        os.mkfifo(self.second)
        self.check_pair(2, checksum=self.checksum)

    def test_limit_uncompressed_bytes_including_trailing_padding(self):
        raw = gzip.decompress(self.path.read_bytes())
        self.second.write_bytes(gzip.compress(raw + bytes(512)))
        with patch.object(compare, "MAX_EXPANDED", len(raw)):
            self.check_pair(2)
