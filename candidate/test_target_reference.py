# SPDX-License-Identifier: Apache-2.0
"""Compare the target fixtures with fresh native Rust builds on Apple silicon."""
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_target as target

# Rust requires Termination at the crate entry point. Keep Rattle's u8 main intact.
ENTRY = b"""mod fixture {
    include!("selection.rs");
    pub fn value() -> u8 { main() }
}
fn main() -> std::process::ExitCode { std::process::ExitCode::from(fixture::value()) }
"""


class RustReference(unittest.TestCase):
    def unavailable(self, reason):
        if os.environ.get("A64_REQUIRE_RUST") == "1":
            self.fail(reason)
        self.skipTest(reason)

    def setUp(self):
        if sys.platform != "darwin" or platform.machine() != "arm64":
            self.unavailable("native Apple silicon required")
        self.rustc = shutil.which("rustc")
        if not self.rustc:
            self.unavailable("rustc not installed")
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        # Resolve rustup's local proxy before isolating HOME. Never install a toolchain.
        rustup = shutil.which("rustup")
        if rustup and Path(rustup).samefile(self.rustc):
            env = {"HOME": str(Path.home()), "PATH": "/usr/bin:/bin", "RUSTUP_AUTO_INSTALL": "0"}
            if "RUSTUP_HOME" in os.environ:
                env["RUSTUP_HOME"] = os.environ["RUSTUP_HOME"]
            found = subprocess.run([rustup, "which", "rustc"], cwd=self.root, timeout=10,
                                   capture_output=True, text=True, env=env)
            if found.returncode:
                self.unavailable("rustup has no active rustc")
            self.rustc = found.stdout.strip()
        self.env = {"HOME": str(self.root), "TMPDIR": str(self.root), "PATH": "/usr/bin:/bin"}

    def check_program(self, source, expected, output=b""):
        binary = self.root / "program"
        binary.unlink(missing_ok=True)
        subprocess.run([self.rustc, "--edition=2021", "--crate-name", "trial", source, "-o", binary],
                       cwd=self.root, env=self.env, check=True, timeout=35)
        with binary.open("rb") as f:
            self.assertEqual(struct.unpack("<II4xI", f.read(16)), (0xFEEDFACF, 0x0100000C, 2))
        r = subprocess.run([binary], cwd=self.root, env=self.env, stdin=subprocess.DEVNULL,
                           capture_output=True, timeout=10)
        self.assertEqual((r.returncode, r.stdout, r.stderr), (expected, output, b""))

    def test_standard_library_and_errno(self):
        self.check_program(target.FIXTURES / "platform.rt", 0,
                           (target.FIXTURES / "platform.stdout").read_bytes())

    def test_target_edits(self):
        entry = self.root / "entry.rs"
        entry.write_bytes(ENTRY)
        for edit in target.SELECTION:
            with self.subTest(index=edit.index, mac=edit.mac, linux=edit.linux):
                (self.root / "selection.rs").write_bytes(edit.source().encode("utf-8"))
                self.check_program(entry, edit.mac)


if __name__ == "__main__":
    unittest.main()
