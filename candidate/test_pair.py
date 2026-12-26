# SPDX-License-Identifier: Apache-2.0
"""Exercise pair preflight with inert fixtures. No test runs the fixture bytes."""
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import matrix
import verify_pair as pair


class PairChecks(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.work = self.root / "work"
        self.work.mkdir()
        self.compiler = self.root / "rattle"
        self.facade = self.root / "libantt_facade.dylib"
        self.compiler.write_bytes(b"compiler")
        self.facade.write_bytes(b"library")
        self.spec = dict(compiler_sha256=sha256(b"compiler").hexdigest(),
                         facade_sha256=sha256(b"library").hexdigest(), commit="0" * 40)
        self.out = self.root / "fresh result"
        self.args = [str(self.compiler), str(self.facade), "--repo", str(self.root),
                     "--out", str(self.out), "--programs", "256"]

    def stage(self):
        return pair.stage(self.work, self.compiler, self.facade, self.spec)

    def test_copies_exactly_two_files_without_modifying_the_inputs(self):
        (self.root / "cargo-rattle").write_bytes(b"extra")
        original = self.compiler.stat().st_mode
        kit = self.stage()
        self.assertEqual({p.name for p in kit.iterdir()}, {self.compiler.name, self.facade.name})
        for source in (self.compiler, self.facade):
            self.assertFalse(source.samefile(kit / source.name))
            self.assertEqual(source.read_bytes(), (kit / source.name).read_bytes())
        self.assertEqual(original, self.compiler.stat().st_mode)
        self.assertEqual(stat.S_IMODE((kit / "rattle").stat().st_mode), 0o700)
        self.assertEqual(stat.S_IMODE((kit / self.facade.name).stat().st_mode), 0o600)

    def test_nonregular_files_and_links_are_rejected(self):
        link = self.root / "link"
        link.symlink_to(self.compiler)
        fifo = self.root / "pipe"
        os.mkfifo(fifo)
        for path in (link, fifo, self.root):
            with self.subTest(path=path.name), self.assertRaisesRegex(ValueError, "regular file"):
                pair._read(path, self.spec["compiler_sha256"], self.compiler.name)

    def test_bounded_size(self):
        with mock.patch.object(pair, "MAX_BYTES", 3), self.assertRaisesRegex(ValueError, "invalid"):
            self.stage()

    def test_copied_bytes_checked_again(self):
        read = pair._read

        def change(path, expected, name):
            if path.parent == self.work / "pair" and name == "rattle":
                path.write_bytes(b"changed")
            return read(path, expected, name)

        with mock.patch.object(pair, "_read", side_effect=change), self.assertRaisesRegex(ValueError, "SHA-256"):
            self.stage()

    def test_fails_before_any_subprocess_for_either_mismatch(self):
        for path in (self.compiler, self.facade):
            original = path.read_bytes()
            path.write_bytes(b"unreviewed")
            out = self.root / ("bad-" + path.name)
            args = [str(out) if a == str(self.out) else a for a in self.args]
            with self.subTest(name=path.name), mock.patch.dict(os.environ, {}, clear=True), \
                    mock.patch.object(sys, "platform", "darwin"), \
                    mock.patch.object(pair.platform, "machine", return_value="arm64"), \
                    mock.patch.object(pair.manifest, "read", return_value=self.spec), \
                    mock.patch.object(pair.subprocess, "Popen", side_effect=AssertionError("unexpected process")):
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    pair.main(args)
                result = (out / "report.json").read_text()
                self.assertNotIn(str(self.root), result)
                self.assertEqual(json.loads(result)["status"], "failed")
            path.write_bytes(original)

    def test_existing_output_is_not_reused(self):
        self.out.mkdir()
        saved = self.out / "report.json"
        saved.write_text("prior run")
        with self.assertRaises(FileExistsError):
            pair.main(self.args)
        self.assertEqual(saved.read_text(), "prior run")

    def test_completed_pair_does_not_qualify_as_archive(self):
        with mock.patch.dict(os.environ, {}, clear=True), mock.patch.object(sys, "platform", "darwin"), \
                mock.patch.object(pair.platform, "machine", return_value="arm64"), \
                mock.patch.object(pair.platform, "mac_ver", return_value=("27.2",)), \
                mock.patch.object(pair.subprocess, "check_output", return_value="test machine"), \
                mock.patch.object(pair.manifest, "read", return_value=self.spec), \
                mock.patch.object(pair.gate, "export") as export, \
                mock.patch.object(pair.gate, "proof", return_value={}) as proof, \
                mock.patch.object(pair.differential, "run", return_value={}) as run, \
                mock.patch("builtins.print"):
            pair.main(self.args)
            export.assert_called_once()
            self.assertEqual(export.call_args.args[-1], self.spec["commit"])
            proof.assert_called_once()
            run.assert_called_once()
            self.assertEqual(run.call_args.kwargs["count"], 256)
        report = json.loads((self.out / "report.json").read_text())
        self.assertEqual((report["status"], report["mode"], report["schema"]), ("passed", "pair", pair.SCHEMA))
        self.assertIs(report["archive_verified"], False)
        self.assertNotIn("archive_sha256", report)
        self.assertNotIn("files_checked", report)
        with self.assertRaisesRegex(ValueError, "combined"):
            matrix.validate(self.out)


if __name__ == "__main__":
    unittest.main()
