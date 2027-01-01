#!/usr/bin/python3 -I
# SPDX-License-Identifier: Apache-2.0
"""Run offline with reviewed tarballs. Supply all three for every check."""
import hashlib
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
ARCHIVES = {}
while len(sys.argv) > 1 and Path(sys.argv[1]).is_file():
    archive = Path(sys.argv.pop(1)).absolute()
    pin = TOOL["PINS"].get(hashlib.sha256(archive.read_bytes()).hexdigest())
    if not pin or pin[0] in ARCHIVES:
        sys.exit("Supply one original tarball per reviewed run.")
    ARCHIVES[pin[0]] = archive
CURRENT = ARCHIVES.get(TOOL["RUN"])
PREVIOUS = ARCHIVES.get("51918299342")
EARLIER = ARCHIVES.get("51897720755")
ARCHIVE = CURRENT or PREVIOUS or EARLIER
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

    def command(self, *args, success=True, extra_env=None):
        env = dict(TOOL["SYSTEM"], HOME=str(self.home), TMPDIR=str(self.work))
        if extra_env:
            env.update(extra_env)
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
        self.assertFalse((self.project / TOOL["TARBALL"]).exists())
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
        self.assertIn(b"saved archive", result.stderr)
        self.assertEqual(set(self.work.iterdir()), {self.home, gh})
        self.assertEqual(list(self.home.iterdir()), [])

    def download(self, archive, *options, success=True):
        # Never contact GitHub. This stand-in requires the exact upstream run
        # and refuses a second request, including a fallback to another build.
        gh = self.work / "gh"
        gh.write_text("""#!/bin/sh
set -euC
test "$#" = 9
test "$1 $2 $3" = "run download 52484412900"
test "$4 $5" = "--repo github.com/rattle-foundation/rattle"
test "$6 $7" = "--name rattle-aarch64-macos"
test "$8" = "--dir"
test "$9" -ef "$TMPDIR"
test "$PWD" -ef "$TMPDIR"
: > "$HOME/request"
/bin/cp "$FIXTURE" "$9/rattle-aarch64-macos.tar.gz"
""")
        gh.chmod(0o700)
        result = self.command(SCRIPT, "--download", "--into", self.project.name, *options,
                              extra_env={"PATH": str(self.work), "FIXTURE": str(archive)}, success=success)
        self.assertTrue((self.home / "request").is_file())
        return result

    @unittest.skipUnless(CURRENT, "supply the Mac branch archive")
    def test_download_saves_verified_bytes_for_offline_install(self):
        result = self.download(CURRENT)
        self.assertEqual(result.stdout, HELLO)
        saved = self.project / "rattle-aarch64-macos.tar.gz"
        self.assertIn("Saved for offline setup", result.stderr)
        self.assertEqual(self.project.stat().st_mode & 0o777, 0o700)
        self.assertEqual(saved.stat().st_mode & 0o777, 0o600)
        self.assertIn("/" + saved.name, (self.project / ".gitignore").read_text().splitlines())
        self.assertEqual(saved.read_bytes(), CURRENT.read_bytes())
        self.assertEqual(set(self.work.iterdir()), {self.home, self.work / "gh", self.project})
        offline = self.work / "offline"
        self.assertEqual(self.command(SCRIPT, saved, "--into", offline).stdout, HELLO)
        self.assertFalse((offline / saved.name).exists())
        saved.unlink()
        self.assertEqual(self.command(self.launcher).stdout, HELLO)

    @unittest.skipUnless(CURRENT, "supply the Mac branch archive")
    def test_prepare_download_retains_offline_copy_without_build(self):
        result = self.download(CURRENT, "--prepare-only")
        self.assertEqual(result.stdout, "")
        self.assertIn("Package verified.", result.stderr)
        self.assertNotIn("nothing was proved", result.stderr)
        saved = self.project / TOOL["TARBALL"]
        self.assertEqual(saved.read_bytes(), CURRENT.read_bytes())
        self.assertEqual(saved.stat().st_mode & 0o777, 0o600)
        self.assertEqual(self.command(SCRIPT, saved).stdout, HELLO)

    def test_pair_restores_a_pristine_project_and_can_move_again(self):
        self.command(SCRIPT, ARCHIVE, "--prepare-only", "--into", self.project.name)
        self.src.write_text("keep my unfinished edit")
        (self.project / "private.txt").write_text("not a starter file")
        backup = self.project / TOOL["TARBALL"]
        shutil.copyfile(ARCHIVE, backup)
        self.assertIn("--new", self.command(self.launcher, "--help").stdout)
        name = "L'été Ω"
        result = self.command(self.launcher, "--new", name)
        self.assertEqual(result.stdout, "")
        self.assertIn("Package verified.", result.stderr)
        self.assertNotIn("nothing was proved", result.stderr)
        folder = self.work / name
        self.assertIn(shlex.quote("./" + name + "/run"), result.stderr)
        self.assertEqual((folder / "src/main.rt").read_bytes(), (self.tools / "hello.rt").read_bytes())
        self.assertFalse((folder / "private.txt").exists())
        self.assertEqual(self.src.read_text(), "keep my unfinished edit")
        self.assertEqual((folder / backup.name).stat().st_mode & 0o777, 0o600)
        self.assertEqual((folder / backup.name).read_bytes(), backup.read_bytes())
        self.assertIn("already exists", self.command(self.launcher, "--new", name, success=False).stderr)
        kit = self.work / "saved pair"
        kit.mkdir()
        for f in ("run", backup.name):
            (folder / f).rename(kit / f)
        self.command(kit / "run", "--new", "from-pair")
        self.assertEqual(self.command(self.work / "from-pair/run").stdout, HELLO)

    def test_backup_is_checked_before_a_new_project_is_created(self):
        self.command(SCRIPT, ARCHIVE, "--prepare-only", "--into", self.project.name)
        backup = self.project / TOOL["TARBALL"]

        def reject(message):
            failed = self.command(self.launcher, "--new", "next", success=False)
            self.assertIn(message, failed.stderr)
            self.assertFalse((self.work / "next").exists())

        reject(backup.name)
        backup.write_bytes(b"invalid")
        reject("SHA-256 mismatch")
        shutil.copyfile(ARCHIVE, backup)
        self.command("/usr/bin/xattr", "-w", "com.apple.quarantine", "0083;00000000;Tryout;", backup)
        reject("quarantined")
        self.assertIn("com.apple.quarantine", self.command("/usr/bin/xattr", backup).stdout)
        self.assertIn("Package verified.", self.command(self.launcher, "--check-package").stderr)

    @unittest.skipUnless(CURRENT and EARLIER, "supply the latest Mac archive and the #610 archive")
    def test_new_project_requires_backup_of_the_original_build(self):
        self.command(SCRIPT, CURRENT, "--prepare-only", "--into", self.project.name)
        shutil.copyfile(EARLIER, self.project / TOOL["TARBALL"])
        failed = self.command(self.launcher, "--new", "wrong", success=False)
        self.assertIn("different build", failed.stderr)
        self.assertFalse((self.work / "wrong").exists())

    def test_new_project_cannot_modify_an_installed_compiler(self):
        self.command(SCRIPT, ARCHIVE, "--prepare-only", "--into", self.project.name)
        shutil.copyfile(ARCHIVE, self.project / TOOL["TARBALL"])
        link = self.work / "link"
        link.symlink_to(self.tools)
        for folder in (self.tools, link):
            target = folder / "another"
            result = self.command(self.launcher, "--new", target, success=False)
            self.assertIn("outside the compiler", result.stderr)
            self.assertFalse(target.exists())
        self.command(self.launcher, "--check-package")

    def test_warn_if_a_mac_module_could_be_ignored(self):
        self.command(SCRIPT, ARCHIVE, "--prepare-only", "--into", self.project.name)
        self.src.write_text('mod pick;\n#[unconfined]\nfn main() { println!("{}", pick::value()); }\n')
        self.src.with_name("pick.rt").write_text("pub fn value() -> u32 { 17 }\n")
        plain = self.command(self.launcher)
        self.assertEqual(plain.stdout, "17\n")
        self.assertNotIn("may ignore", plain.stderr)
        self.src.with_name("pick.arm64-macos.rt").write_text("pub fn value() -> u32 { 53 }\n")
        paired = self.command(self.launcher)
        self.assertIn("may ignore", paired.stderr)
        self.assertIn(".arm64-macos.rt", paired.stderr)
        self.src.with_name("pick.arm64-macos.rt").unlink()
        self.src.write_text('mod platform;\n#[unconfined]\nfn main() { println!("{}", platform::choice()); }\n')
        self.src.with_name("platform.rs").write_text(
            '#[cfg(target_os = "macos")]\npub fn choice() -> u32 { 71 }\n'
            '#[cfg(target_os = "linux")]\npub fn choice() -> u32 { 19 }\n')
        platform = self.command(self.launcher)
        self.assertIn("Linux code", platform.stderr)
        # Older saved compilers can pick the plain file or Linux branch.
        if CURRENT:
            self.assertEqual(paired.stdout, "53\n")
            self.assertEqual(platform.stdout, "71\n")

    def test_missing_parent_before_download(self):
        result = self.command(SCRIPT, "--download", "--into", "missing/child", success=False)
        self.assertIn("parent folder", result.stderr)
        self.assertIn("missing", result.stderr)
        self.assertNotIn("Downloading", result.stderr)
        self.assertFalse((self.work / "missing").exists())

    def test_prepare_and_recheck_without_running_package_code(self):
        # Run each audit in its own interpreter. Reject a build even if its
        # output is suppressed, and require the installed file checks to run.
        guard = """
import runpy, sys
def audit(event, args):
    if event == "subprocess.Popen":
        tool = str(args[0])
        if tool not in ("/usr/bin/xattr", "/usr/bin/tar", "/usr/bin/shasum"):
            raise RuntimeError("unexpected executable " + tool)
        if tool == "/usr/bin/shasum":
            print("checked package files", file=sys.stderr)
sys.addaudithook(audit)
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name="__main__")
"""
        def verify(*args):
            result = self.command("/usr/bin/python3", "-IB", "-c", guard, *args)
            self.assertEqual(result.stdout, "")
            self.assertIn("checked package files", result.stderr)
            self.assertIn("Package verified.", result.stderr)

        verify(SCRIPT, ARCHIVE, "--prepare-only", "--into", self.project.name)
        self.src.write_text("fn main() { let x: u32 = true; }\n")
        verify(self.launcher, "--check-package")
        shutil.copyfile(ARCHIVE, self.project / TOOL["TARBALL"])
        verify(self.launcher, "--new", "from-backup")
        self.assertIn("expected `u32`", self.command(self.launcher, success=False).stderr)
        self.src.write_text('fn main() { println!("edited"); }\n')
        self.assertEqual(self.command(self.launcher).stdout, "edited\n")
        self.assertEqual(list(self.home.iterdir()), [])

    def test_check_package_rejects_extra_arguments_and_corruption(self):
        self.start()
        for args in (("--check-package", "extra"), ("--prepare-only",)):
            result = self.command(self.launcher, *args, success=False)
            self.assertIn("Usage:", result.stderr)
            self.assertEqual(result.stdout, "")
        (self.tools / "build.sh").write_text("corrupt\n")
        failed = self.command(self.launcher, "--check-package", success=False)
        self.assertIn("build.sh: FAILED", failed.stdout + failed.stderr)
        self.assertNotIn("Package verified.", failed.stderr)

    def test_file_list_links_and_executable_permissions(self):
        self.start()

        def rejected(message):
            for args in ((), ("--check-package",)):
                result = self.command(self.launcher, *args, success=False)
                self.assertIn(message, result.stderr)
                self.assertNotIn("Package verified.", result.stderr)
                self.assertNotIn("nothing was proved", result.stderr)

        extra = self.tools / "examples/unlisted.rt"
        extra.write_text("fn main() {}\n")
        rejected("Unexpected entry")
        extra.unlink()
        listed = self.tools / "hello.rt"
        listed.unlink()
        listed.symlink_to("examples/hello.rt")
        self.assertEqual(listed.read_bytes(), self.src.read_bytes())
        rejected("Unexpected entry")
        listed.unlink()
        shutil.copyfile(self.src, listed)
        builder = self.tools / "build.sh"
        mode = builder.stat().st_mode
        builder.chmod(mode & ~0o111)
        rejected("build.sh is not executable")
        builder.chmod(mode)
        (self.tools / "examples/.DS_Store").write_bytes(b"Finder")
        self.assertIn("Package verified.", self.command(self.launcher, "--check-package").stderr)
        self.assertEqual(self.command(self.launcher).stdout, HELLO)

    @unittest.skipUnless(PREVIOUS, "supply the previous Mac branch archive")
    def test_previous_mac_download_still_restores_offline(self):
        failed = self.download(PREVIOUS, success=False)
        self.assertIn(f"Expected Foundation run {TOOL['RUN']}", failed.stderr)
        self.assertFalse(self.project.exists())
        prepared = self.command(SCRIPT, PREVIOUS, "--prepare-only", "--into", self.project.name)
        self.assertIn("Verified Foundation run 51918299342", prepared.stderr)
        shutil.copyfile(PREVIOUS, self.project / TOOL["TARBALL"])
        restored = self.command(self.launcher, "--new", "offline")
        self.assertIn("Verified Foundation run 51918299342", restored.stderr)
        self.assertEqual(self.command(self.work / "offline/run").stdout, HELLO)

    @unittest.skipUnless(EARLIER, "supply the earlier #610 archive")
    def test_download_rejects_even_the_trusted_previous_archive(self):
        result = self.download(EARLIER, success=False)
        self.assertIn(f"Expected Foundation run {TOOL['RUN']}", result.stderr)
        self.assertEqual(set(self.work.iterdir()), {self.home, self.work / "gh"})

    @unittest.skipUnless(CURRENT and EARLIER, "supply the latest Mac archive and the #610 archive")
    def test_both_offline_installs_reject_package_swaps(self):
        self.assertIn(f"Verified Foundation run {TOOL['RUN']}", self.start(CURRENT).stderr)
        other = self.work / "earlier"
        result = self.command(SCRIPT, EARLIER, "--into", other)
        self.assertEqual(result.stdout, HELLO)
        self.assertIn("Verified Foundation run 51897720755", result.stderr)
        old_tools = other / self.tools.name
        original = self.work / "original"
        (self.tools / "rattle").rename(original)
        # Keep the executable bit so only the compiler contents differ.
        shutil.copy(old_tools / "rattle", self.tools / "rattle")
        failed = self.command(self.launcher, success=False)
        self.assertIn("rattle: FAILED", failed.stdout + failed.stderr)
        original.replace(self.tools / "rattle")
        self.tools.rename(original)
        old_tools.rename(self.tools)
        original.rename(old_tools)
        for run in (self.launcher, other / "run"):
            failed = self.command(run, success=False)
            self.assertIn("checksum list changed", failed.stderr)
            self.assertNotIn("nothing was proved", failed.stderr)
            failed = self.command(run, "--check-package", success=False)
            self.assertIn("checksum list changed", failed.stderr)
            self.assertNotIn("Package verified.", failed.stderr)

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

    def test_appended_bytes_are_rejected(self):
        altered = self.work / ARCHIVE.name
        shutil.copyfile(ARCHIVE, altered)
        with altered.open("ab") as stream:
            stream.write(b"x")
        self.assertIn("SHA-256 mismatch", self.start(altered, success=False).stderr)
        self.assertFalse(self.project.exists())

    def test_quarantine_stays_on(self):
        copy = self.work / ARCHIVE.name
        shutil.copyfile(ARCHIVE, copy)
        self.command("/usr/bin/xattr", "-w", "com.apple.quarantine", "0083;00000000;Tryout;", copy)
        self.assertIn("quarantined", self.start(copy, success=False).stderr)
        self.assertIn("com.apple.quarantine", self.command("/usr/bin/xattr", copy).stdout)
        self.assertFalse(self.project.exists())

    def test_recheck_preserves_quarantine_on_the_package_manager(self):
        self.command(SCRIPT, ARCHIVE, "--prepare-only", "--into", self.project.name)
        tool = self.tools / "cargo-rattle"
        self.command("/usr/bin/xattr", "-w", "com.apple.quarantine", "0083;00000000;Tryout;", tool)
        result = self.command(self.launcher, "--check-package", success=False)
        self.assertIn("quarantined", result.stderr)
        self.assertIn("com.apple.quarantine", self.command("/usr/bin/xattr", tool).stdout)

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
        installed = runpy.run_path(str(self.launcher))
        installed["launch"](self.project, installed["PROJECT_SUMS"])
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
