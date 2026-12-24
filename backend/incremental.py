# SPDX-License-Identifier: Apache-2.0
"""Native incremental build regression. The compiler's incremental mode is unproved."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import select
import subprocess
import tempfile


def verify(repo: Path, compiler: Path):
    scripts = repo / "rattle/bootstrap/macos"
    spec = importlib.util.spec_from_file_location("check_native", scripts / "check_native.py")
    fixtures = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixtures)
    lib = scripts / "tests/smoke"
    with tempfile.TemporaryDirectory(prefix="a64-edits-") as tmp:
        folder = Path(tmp)
        core, src, binary = folder / "core.rt", folder / "demo.rt", folder / "demo"
        # Match the old smoke-test core to the current language items as check_native.py does.
        body = (lib / "core/src/lib.rt").read_text(encoding="utf-8").replace(
            "spawn_thread(entry: fn(*mut u8), arg: *mut u8, stack: usize)",
            "spawn_thread<T>(entry: unsafe fn(*mut T), arg: *mut T, stack: u64)")
        core.write_text('#[lang = "prelude"] pub mod prelude {}\n' + body + fixtures.CASTS,
                        encoding="utf-8")
        commands = [compiler, "build", "--unproved", "--target", "arm64-macos", "--incremental",
                    "--crate-name", "app", "--output", binary, "--library-crates", "core,std",
                    f"core={core}", f"std={lib}/std/src/lib.rt,core", f"app={src},core,std"]
        program = ("fn dist(x: u64, y: u64) -> u64 { if x < y { y-x } else { x-y } }\n"
                   "fn main() -> u8 { if dist(19, 61) == 42 { 42 } else { 1 } }\n")
        src.write_text(program, encoding="ascii")
        edits = [(None, 42), (program.replace("== 42", "== 43"), 1),
                 (program.replace("19, 61", "61, 19"), 42), (program, 42), (None, 42)]
        with subprocess.Popen(commands, cwd=folder, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as proc:
            try:
                for i, (edit, expected) in enumerate(edits):
                    if edit is not None:
                        src.write_text(edit, encoding="ascii")
                    if i:
                        proc.stdin.write(b"\n")
                        proc.stdin.flush()
                    if not select.select([proc.stdout], [], [], 60)[0] or proc.stdout.readline() != b"ok\n":
                        raise RuntimeError(f"incremental build {i} failed")
                    subprocess.run(["/usr/bin/codesign", "--verify", "--strict", binary],
                                   check=True, timeout=15)
                    run = subprocess.run([binary], cwd=folder, capture_output=True, timeout=10)
                    if (run.returncode, run.stdout, run.stderr) != (expected, b"", b""):
                        raise RuntimeError(f"unexpected output after edit {i}, exit {run.returncode}")
                out, error = proc.communicate(timeout=30)
                if proc.returncode or out or error.count(b"this build checks no proof") != len(edits):
                    raise RuntimeError(f"unexpected incremental compiler output {error[-1000:]!r}")
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
    print("PASS unproved incremental builds, edit / swap / restore / unchanged, exits 42 1 42 42 42",
          flush=True)
