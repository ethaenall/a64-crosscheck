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
        with patch.object(compare.archive, "MAX_EXPANDED", len(raw)):
            self.check_pair(2)

    def reports(self, second=None):
        self.other = self.report.with_name("private β.json")
        self.other.write_text(json.dumps(self.hosted if second is None else second))
        return ["--hosted-reports", str(self.report), str(self.other), "--report-sha256",
                compare.archive.sha(self.report), compare.archive.sha(self.other)]

    def test_install_results_ignore_timings_and_machine_details(self):
        shutil.copyfile(self.path, self.second)
        args = self.reports(dict(self.hosted, machine={"arch": "arm64", "cpu": "private"}, ms=200))
        r = self.check_pair(0, extra=args)
        self.assertEqual(r["status"], "identical")
        self.assertEqual(r["install"], dict(matches_reference=True, reference_commands=2,
                                            commands=2, report_sha256=args[-2:]))
        self.assertNotIn("install", self.check_pair(0))

    def test_byte_identical_archives_can_disagree_on_commands(self):
        shutil.copyfile(self.path, self.second)
        a, b = self.hosted["commands"]
        for commands, index, reason in [([a, dict(b, exit=1)], 2, "exit_code"),
                                        ([a], 2, "command_list"),
                                        ([b, a], 1, "command_list"),
                                        ([a, dict(b, name="private")], 2, "command_list")]:
            with self.subTest(reason=reason, index=index):
                args = self.reports(dict(self.hosted, commands=commands))
                r = self.check_pair(1, extra=args)
                self.assertEqual((r["difference"], r["files_different"]), ("commands", 0))
                self.assertEqual(r["install"]["first_difference"], index)
                self.assertEqual(r["install"]["difference"], reason)
                self.assertFalse(r["install"]["matches_reference"])

    def test_bind_each_report_to_its_archive_and_keep_both_differences(self):
        raw = bytearray(self.path.read_bytes())
        raw[4] ^= 1
        self.second.write_bytes(raw)
        self.check_pair(2, extra=self.reports())
        second = dict(self.hosted, archive_sha256=compare.archive.sha(self.second),
                      commands=self.hosted["commands"][:1])
        args = self.reports(second)
        r = self.check_pair(1, extra=args)
        self.assertEqual((r["difference"], r["install"]["first_difference"]), ("gzip", 2))
        self.check_pair(2, extra=[args[0], args[2], args[1], args[3], args[5], args[4]])

    def test_bad_report_pair_is_an_input_error(self):
        shutil.copyfile(self.path, self.second)
        args = self.reports()
        for invalid in [args[:3], args[3:], args[:-1] + ["a" * 64]]:
            self.check_pair(2, extra=invalid)
        for changes in [dict(compiler_sha256="a" * 64), dict(files_checked=True),
                        dict(commands=[]), dict(commands=self.hosted["commands"] * 2),
                        dict(commands=[None]), dict(status="failed")]:
            with self.subTest(changes=changes):
                self.check_pair(2, extra=self.reports(dict(self.hosted, **changes)))
        args = self.reports()
        for bad in [b"{}", b"[1]", b'{"phase":"private",' + self.report.read_bytes()[1:],
                    self.report.read_bytes() + b" " * (1 << 20)]:
            self.other.write_bytes(bad)
            self.check_pair(2, extra=args[:-1] + [compare.archive.sha(self.other)])

    def test_reject_reused_and_linked_reports(self):
        shutil.copyfile(self.path, self.second)
        args = self.reports()
        for link in (self.other.hardlink_to, self.other.symlink_to):
            self.other.unlink()
            link(self.report)
            self.check_pair(2, extra=args)
