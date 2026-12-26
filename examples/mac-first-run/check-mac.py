#!/usr/bin/python3 -I
# SPDX-License-Identifier: Apache-2.0
"""Exercise the actual compiler in a temporary project. Supply the pinned .tar.gz."""
import os
from pathlib import Path
import runpy
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

SCRIPT = Path(__file__).with_name("try-mac.py").resolve()
TOOL = runpy.run_path(str(SCRIPT))
ARCHIVE = Path(sys.argv.pop(1)).absolute() if len(sys.argv) > 1 else None
HELLO = "Hello from Rattle on macOS\n"


class FirstRun(unittest.TestCase):
    def setUp(self):
        self.assertTrue(ARCHIVE and ARCHIVE.is_file(), "Supply the original .tar.gz")
        work = tempfile.TemporaryDirectory(prefix="Rattle Mac Ω ")
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)
        self.home = self.work / "home"
        self.home.mkdir()
        self.project = self.work / "demo '世界'"
        self.launcher = self.project / "run"
        self.src = self.project / "src/main.rt"
        self.tools = self.project / "rattle-aarch64-macos"

    def command(self, *args, success=True):
        env = dict(TOOL["SYSTEM"], HOME=str(self.home), TMPDIR=str(self.work))
        p = subprocess.run(args, cwd=self.work, env=env, capture_output=True,
                           text=True, timeout=120)
        self.assertEqual(p.returncode == 0, success, p.stderr)
        self.assertNotIn("Traceback", p.stderr)
        return p

    def start(self, archive=None, **kwargs):
        return self.command(SCRIPT, archive or ARCHIVE, "--into", self.project.name, **kwargs)

    def test_edit_failure_and_recovery(self):
        p = self.start()
        self.assertTrue(p.stdout.startswith(HELLO))
        self.assertIn("nothing was proved", p.stderr)
        self.assertIn(TOOL["PACKAGE"], (self.project / ".gitignore").read_text())
        command = shlex.split(p.stderr.split("Run again with ")[1].splitlines()[0])
        self.assertEqual(len(command), 1)
        # Apple's default TMPDIR may begin with /var, a symlink to /private/var.
        self.assertTrue((self.work / command[0]).samefile(self.launcher))
        self.src.write_text("fn main() { let x: u32 = true; }\n")
        bad = self.command(*command, success=False)
        self.assertEqual(bad.stdout, "")
        self.assertIn("error: expected `u32`, found `bool`", bad.stderr)
        self.assertIn("src/main.rt:1:26", bad.stderr)
        self.src.write_text('fn main() { println!("合計 {}", 21u32 * 2); }\n')
        self.assertEqual(self.command(self.launcher).stdout, "合計 42\n")
        self.assertEqual(list(self.project.glob(".build-*")), [])
        self.assertEqual(list(self.home.iterdir()), [])

    def test_interrupt_first_build_and_retry(self):
        log = self.work / "interrupted.log"
        env = dict(TOOL["SYSTEM"], HOME=str(self.home), TMPDIR=str(self.work))
        with log.open("wb") as stream, subprocess.Popen(
            [SCRIPT, ARCHIVE, "--into", self.project.name], cwd=self.work, env=env,
            stdout=stream, stderr=stream, start_new_session=True
        ) as proc:
            # Send Ctrl-C only to this test's process group, after the real build starts.
            deadline = time.monotonic() + 45
            while proc.poll() is None and time.monotonic() < deadline:
                if b"nothing was proved" in log.read_bytes():
                    break
                time.sleep(0.02)
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGINT)
            self.assertEqual(proc.wait(timeout=15), 130, log.read_text())
        message = log.read_text()
        self.assertNotIn("Traceback", message)
        self.assertLess(message.index("Run again with "), message.index("nothing was proved"))
        self.assertNotIn(HELLO, message)
        self.assertEqual(list(self.project.glob(".build-*")), [])
        command = shlex.split(message.split("Run again with ")[1].splitlines()[0])
        self.assertEqual(self.command(*command).stdout, HELLO)

    def test_download_staging_is_private(self):
        # A failing download must leave neither temporary files nor an incomplete project.
        gh = self.work / "gh"
        gh.write_text("""#!/bin/sh
set -eu
test "$PWD" -ef "$TMPDIR"
test "$(stat -f %Lp .)" = 700
touch "$TMPDIR/download.zip"
exit 42
""")
        gh.chmod(0o700)
        env = dict(TOOL["SYSTEM"], HOME=str(self.home), TMPDIR=str(self.home))
        env["PATH"] = str(self.work) + ":" + env["PATH"]
        result = subprocess.run([SCRIPT, "--download"], cwd=self.work, env=env, capture_output=True)
        self.assertEqual(result.returncode, 42, result.stderr)
        self.assertEqual(set(self.work.iterdir()), {self.home, gh})
        self.assertEqual(list(self.home.iterdir()), [])

    def test_refuse_existing_directory_and_dangling_symlink(self):
        self.project.mkdir()
        self.src.parent.mkdir()
        self.src.write_text("keep my edits")
        self.assertIn("already exists", self.start(success=False).stderr)
        self.assertEqual(self.src.read_text(), "keep my edits")
        link = self.work / "existing-link"
        link.symlink_to(self.work / "missing")
        self.assertIn("already exists", self.command(SCRIPT, ARCHIVE, "--into", link, success=False).stderr)
        self.assertTrue(link.is_symlink())
        self.assertFalse(link.exists())

    def test_path_separators_fail_before_install(self):
        for name in ("space, here", "a=b"):
            result = self.command(SCRIPT, ARCHIVE, "--into", name, success=False)
            self.assertIn("commas and =", result.stderr)
            self.assertFalse((self.work / name).exists())

    def test_offline_usage(self):
        self.assertIn("requires GitHub CLI", self.command(SCRIPT, "--download", success=False).stderr)
        self.assertIn("provide an archive", self.command(SCRIPT, success=False).stderr)
        self.assertIn("provide an archive", self.command(SCRIPT, "--download", ARCHIVE, success=False).stderr)
        self.assertFalse((self.work / "rattle-demo").exists())

    def test_bad_archive(self):
        altered = self.work / ARCHIVE.name
        altered.write_bytes(b"unapproved build")
        self.assertIn("SHA-256 mismatch", self.start(altered, success=False).stderr)
        self.assertFalse(self.project.exists())

    def test_quarantine_stays_on(self):
        copy = self.work / ARCHIVE.name
        shutil.copyfile(ARCHIVE, copy)
        self.command("/usr/bin/xattr", "-w", "com.apple.quarantine", "0083;00000000;Tryout;", copy)
        self.assertIn("quarantined", self.start(copy, success=False).stderr)
        self.assertIn("com.apple.quarantine", self.command("/usr/bin/xattr", copy).stdout)
        self.assertFalse(self.project.exists())

    def test_package_files_and_manifest_are_pinned(self):
        self.start()
        (self.tools / "build.sh").write_text("#!/bin/sh\necho should-never-run\n")
        result = self.command(self.launcher, success=False)
        self.assertIn("build.sh: FAILED", result.stdout + result.stderr)
        self.assertNotIn("should-never-run", result.stdout)
        (self.tools / "SHA256SUMS").write_text("")
        p = self.command(self.launcher, success=False)
        self.assertIn("checksum list changed", p.stderr)

    def test_real_launch_has_clean_environment(self):
        self.start()
        # Inspect the real subprocess calls without changing the compiler or compiler output.
        observed = []

        def audit(event, args):
            if event == "subprocess.Popen" and Path(args[0]).name in {"build.sh", "hello"}:
                observed.append((Path(args[0]).name, args[3]))

        sys.addaudithook(audit)
        TOOL["launch"](self.project)
        for executable in ("build.sh", "hello"):
            matching = [env for name, env in observed if name == executable]
            self.assertEqual(len(matching), 1)
            env = matching[0]
            self.assertEqual(set(env), {"PATH", "LANG", "HOME", "TMPDIR"})
            self.assertEqual(env["PATH"], "/usr/bin:/bin:/usr/sbin:/sbin")
            self.assertEqual(env["HOME"], env["TMPDIR"])
            self.assertFalse(Path(env["HOME"]).exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
