# SPDX-License-Identifier: Apache-2.0
"""Exercise offline release checks with a self-consistent, inert Mac package."""
from contextlib import redirect_stderr, redirect_stdout
import gzip
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import inspect_candidate as inspector
import manifest
import rattle_macos_archive as archive


class PackageFixture(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.commit = "a" * 40
        self.version = "0.1.0-ci"
        kit = root / archive.NAME
        self.path = root / (archive.NAME + ".tar.gz")
        self.report = root / "hosted.json"

        files = {name: b"inert" for name in archive.REQUIRED}
        files["rattle"] = b"compiler"
        files["libantt_facade.dylib"] = b"library"
        compiler = sha256(files["rattle"]).hexdigest()
        facade = sha256(files["libantt_facade.dylib"]).hexdigest()
        files["VERSION"] = (f"version {self.version}\ncommit {self.commit}\n"
                            "repository https://github.com/rattle-foundation/rattle\n").encode()
        files["BUILD-INFO.md"] = (f"| Version | {self.version} |\n| Source | commit `{self.commit}` |\n"
                                  f"| Compiler inside | sha256 `{compiler}` |\n"
                                  f"| Library inside | sha256 `{facade}` |\n").encode()
        count = len(files)
        files["SHA256SUMS"] = "".join(f"{sha256(data).hexdigest()} *{name}\n"
                                      for name, data in files.items()).encode()
        for name, data in files.items():
            path = kit / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            path.chmod(0o755 if name in archive.EXECUTABLES else 0o644)
        with tarfile.open(self.path, "w:gz") as tar:
            for path in [kit, *sorted(kit.rglob("*"))]:
                if path.is_dir():
                    path.chmod(0o755)
                tar.add(path, path.relative_to(root), recursive=False)
        self.checksum = archive.sha(self.path)
        self.args = self.path, self.checksum, self.commit, manifest.DEFAULT
        self.cli = [str(self.path), "--commit", self.commit, "--sha256", self.checksum,
                    "--expected-version", self.version, "--hosted-report", str(self.report)]
        self.hosted = dict(schema=1, status="passed", phase="complete", machine={"arch": "arm64"},
                           commands=[dict(name="build", expected="success", exit=0),
                                     dict(name="bad edit", expected="error", exit=101)],
                           version=self.version, commit=self.commit, archive_sha256=self.checksum,
                           compiler_sha256=compiler, facade_sha256=facade, files_checked=count,
                           source_sha256=sha256(files["hello.rt"]).hexdigest())
        self.report.write_text(json.dumps(self.hosted))


class Release(PackageFixture):
    def test_a_matching_ci_kit_and_report_are_not_the_release(self):
        self.assertEqual(inspector.inspect(*self.args)["observed"]["version"], self.version)
        with self.assertRaisesRegex(ValueError, "version"):
            inspector.inspect(*self.args, expected_version="0.1.0", hosted_report=self.report)

    def test_cli_records_only_a_summary_without_running_the_kit(self):
        stream = io.StringIO()
        with patch.object(subprocess, "Popen", side_effect=AssertionError("unexpected executable")), \
                redirect_stdout(stream):
            inspector.main(self.cli)
        result = json.loads(stream.getvalue())
        self.assertEqual(result["status"], "needs-review")
        self.assertEqual(result["expected_version"], self.version)
        self.assertEqual(result["hosted_report"], dict(sha256=archive.sha(self.report), commands=2))
        self.assertNotIn("bad edit", stream.getvalue())
        self.assertNotIn(str(self.report), stream.getvalue())

    def test_damaged_gzip_fails_even_with_matching_digest_and_report(self):
        raw = self.path.read_bytes()
        for damage, data in (("missing footer", raw[:-8]), ("trailing junk", raw + b"junk")):
            with self.subTest(damage=damage):
                self.path.write_bytes(data)
                checksum = archive.sha(self.path)
                self.report.write_text(json.dumps(dict(self.hosted, archive_sha256=checksum)))
                cli = [checksum if arg == self.checksum else arg for arg in self.cli]
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err), self.assertRaises(SystemExit) as caught:
                    inspector.main(cli)
                self.assertEqual(caught.exception.code, 2)
                self.assertEqual(out.getvalue(), "")
                self.assertNotIn(str(self.path), err.getvalue())

    def test_compressed_limit_checked_before_decompression(self):
        with patch.object(archive, "MAX_COMPRESSED", self.path.stat().st_size - 1), \
                patch.object(gzip, "open", side_effect=AssertionError("unexpected decompression")), \
                self.assertRaisesRegex(ValueError, "oversized"):
            inspector.inspect(*self.args)

    def test_expansion_limit_includes_padding_after_tar_end(self):
        raw = gzip.decompress(self.path.read_bytes())
        self.path.write_bytes(gzip.compress(raw + bytes(512)))
        with patch.object(archive, "MAX_EXPANDED", len(raw)), self.assertRaisesRegex(ValueError, "oversized"):
            inspector.inspect(self.path, archive.sha(self.path), self.commit, manifest.DEFAULT)

    def test_existing_callers_can_still_inspect_without_a_report(self):
        old = inspector.inspect(*self.args)
        self.assertNotIn("hosted_report", old)
        self.assertNotIn("expected_version", old)
        pinned = inspector.inspect(*self.args, expected_version=self.version)
        self.assertEqual(pinned, dict(old, expected_version=self.version))
        with self.assertRaisesRegex(ValueError, "version"):
            inspector.inspect(*self.args, hosted_report=self.report)

    def test_the_report_cannot_override_the_archive_commit(self):
        other = "b" * 40
        self.report.write_text(json.dumps(dict(self.hosted, commit=other)))
        with self.assertRaisesRegex(ValueError, "commit"):
            inspector.inspect(self.path, self.checksum, other, manifest.DEFAULT,
                              expected_version=self.version, hosted_report=self.report)

    def test_cli_failure_keeps_paths_and_report_contents_private(self):
        self.report.write_text('{"private":1,"private":2}')
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err), self.assertRaises(SystemExit) as failure:
            inspector.main(self.cli)
        self.assertEqual(failure.exception.code, 2)
        self.assertEqual(out.getvalue(), "")
        self.assertIn("invalid hosted report", err.getvalue())
        self.assertNotIn("private", err.getvalue())
        self.assertNotIn(str(self.report), err.getvalue())

    def test_excessive_report_nesting_fails_without_a_traceback(self):
        err = io.StringIO()
        with patch.object(inspector.preview, "read_reference", side_effect=RecursionError("private")), \
                redirect_stderr(err), self.assertRaises(SystemExit) as caught:
            inspector.main(self.cli)
        self.assertEqual(caught.exception.code, 2)
        self.assertIn("invalid hosted report", err.getvalue())
        self.assertNotIn("private", err.getvalue())
        self.assertNotIn(str(self.report), err.getvalue())

    def test_every_part_of_the_hosted_identity_must_match(self):
        for key, value in dict(version="0.1.0", commit="f" * 40, archive_sha256="f" * 64,
                               files_checked=self.hosted["files_checked"] + 1, compiler_sha256="f" * 64,
                               facade_sha256="f" * 64, source_sha256="f" * 64).items():
            self.report.write_text(json.dumps(dict(self.hosted, **{key: value})))
            with self.subTest(key=key), self.assertRaises(ValueError):
                inspector.inspect(*self.args, expected_version=self.version, hosted_report=self.report)

    def test_incomplete_or_ambiguous_reports_are_rejected(self):
        raw = json.dumps(self.hosted)
        for text in ["{}", '{"status":"failed",' + raw[1:], '{"ms":NaN,' + raw[1:],
                     json.dumps(dict(self.hosted, status="failed")),
                     json.dumps(dict(self.hosted, commands=[]))]:
            self.report.write_text(text)
            with self.subTest(text=text[:20]), self.assertRaises(ValueError):
                inspector.inspect(*self.args, expected_version=self.version, hosted_report=self.report)
