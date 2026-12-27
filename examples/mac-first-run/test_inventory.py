# SPDX-License-Identifier: Apache-2.0
"""Exercise the installer's file checks without downloading a compiler."""
from pathlib import Path
import runpy
import tempfile
import unittest

check_inventory = runpy.run_path(str(Path(__file__).with_name("try-mac.py")))["check_inventory"]


class Inventory(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory(prefix="Mac package Ω ")
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.package = self.root / "kit"
        (self.package / "library").mkdir(parents=True)
        files = ["build.sh", "rattle", "cargo-rattle", "library/例 file.rt"]
        for name in files:
            path = self.package / name
            path.write_bytes(b"")
            if name != files[-1]:
                path.chmod(0o700)
        # Digest checking is separate. Only the filenames matter here.
        self.manifest = "".join(f"{'0' * 64} *{name}\n" for name in files).encode()
        (self.package / "SHA256SUMS").write_bytes(self.manifest)

    def check(self):
        check_inventory(self.package, self.manifest)

    def test_metadata_is_allowed_only_as_a_regular_file(self):
        finder = self.package / "library/.DS_Store"
        finder.touch()
        self.check()
        finder.unlink()
        finder.symlink_to(self.root / "missing")
        with self.assertRaises(SystemExit):
            self.check()

    def test_unlisted_module_and_empty_directory(self):
        module = self.package / "library/extra.rt"
        module.touch()
        with self.assertRaises(SystemExit):
            self.check()
        module.unlink()
        module.mkdir()
        with self.assertRaises(SystemExit):
            self.check()

    def test_missing_source_or_link_to_identical_bytes(self):
        source = self.package / "library/例 file.rt"
        backup = self.root / "original"
        source.rename(backup)
        with self.assertRaises(SystemExit):
            self.check()
        source.symlink_to(backup)
        with self.assertRaises(SystemExit):
            self.check()

    def test_link_to_an_equivalent_directory(self):
        folder = self.package / "library"
        backup = self.root / "same library"
        folder.rename(backup)
        folder.symlink_to(backup, target_is_directory=True)
        with self.assertRaises(SystemExit):
            self.check()

    def test_each_tool_must_be_executable(self):
        for name in ("build.sh", "rattle", "cargo-rattle"):
            tool = self.package / name
            tool.chmod(0o600)
            with self.subTest(tool=name), self.assertRaises(SystemExit):
                self.check()
            tool.chmod(0o700)
        self.check()


if __name__ == "__main__":
    unittest.main()
