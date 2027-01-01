# SPDX-License-Identifier: Apache-2.0
"""Test the Mac setup path in CI without a compiler or GitHub artifact."""
from contextlib import redirect_stderr
import hashlib
from io import StringIO
from pathlib import Path
import runpy
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).with_name("try-mac.py").resolve()
TOOL = runpy.run_path(str(SCRIPT))


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


class OfflineSetup(unittest.TestCase):
    def test_prepare_and_check(self):
        with tempfile.TemporaryDirectory(prefix="Mac offline Ω ") as tmp:
            work = Path(tmp)
            kit = work / TOOL["PACKAGE"]
            kit.mkdir()
            for name in ("build.sh", "rattle", "cargo-rattle"):
                tool = kit / name
                tool.write_bytes(b"#!/bin/sh\nexit 91\n")
                tool.chmod(0o700)
            (kit / "hello.rt").write_bytes(b"placeholder\n")
            (kit / "libantt_facade.dylib").touch()
            manifest = kit / "SHA256SUMS"
            manifest.write_text("".join(f"{digest(f)} *{f.name}\n" for f in sorted(kit.iterdir())))
            archive = work / TOOL["TARBALL"]
            with tarfile.open(archive, "w:gz", format=tarfile.USTAR_FORMAT) as out:
                out.add(kit, arcname=kit.name)

            project = work / "saved project"
            args = [str(SCRIPT), str(archive), "--into", str(project), "--prepare-only"]
            with patch.object(sys, "argv", args):
                with self.assertRaisesRegex(SystemExit, "Archive SHA-256 mismatch"):
                    TOOL["main"]()
                self.assertFalse(project.exists())
                # Trust only this test fixture for one call in this interpreter.
                # No production pin or generated launcher code is edited.
                pin = {digest(archive): ("test", digest(manifest))}
                with patch.dict(TOOL["PINS"], pin, clear=True), redirect_stderr(StringIO()) as log:
                    # A valid offline archive cannot substitute for the pinned download.
                    with self.assertRaisesRegex(SystemExit, f"Expected Foundation run {TOOL['RUN']}"):
                        TOOL["install"](archive, project, downloaded=True)
                    self.assertFalse(project.exists())
                    TOOL["main"]()
                self.assertIn("Package verified.", log.getvalue())

            def recheck():
                return subprocess.run([project / "run", "--check-package"], cwd=work,
                                      env=TOOL["SYSTEM"], capture_output=True, text=True, timeout=30)

            ok = recheck()
            self.assertEqual(ok.returncode, 0, ok.stderr)
            self.assertEqual(ok.stdout, "")
            self.assertIn("Package verified.", ok.stderr)
            # Start again with only the saved pair. Never trust a fixture
            # outside this process and never copy the edited project.
            pair = work / "offline"
            pair.mkdir()
            (pair / "run").write_bytes((project / "run").read_bytes())
            archive.rename(pair / archive.name)
            fresh = work / "second project"
            launch = runpy.run_path(str(pair / "run"))
            with patch.object(sys, "argv", [str(pair / "run"), "--new", str(fresh)]):
                with self.assertRaisesRegex(SystemExit, "Archive SHA-256 mismatch"):
                    launch["main"]()
                self.assertFalse(fresh.exists())
                with patch.dict(launch["PINS"], pin, clear=True), redirect_stderr(StringIO()) as log:
                    launch["main"]()
                self.assertIn("Package verified.", log.getvalue())
            self.assertEqual(digest(fresh / archive.name), digest(pair / archive.name))
            self.assertEqual(digest(fresh / "run"), digest(pair / "run"))
            self.assertEqual((fresh / "src/main.rt").read_bytes(), b"placeholder\n")

            (project / kit.name / "hello.rt").write_bytes(b"changed\n")
            bad = recheck()
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("hello.rt: FAILED", bad.stdout + bad.stderr)
            self.assertNotIn("Package verified.", bad.stderr)


if __name__ == "__main__":
    unittest.main()
