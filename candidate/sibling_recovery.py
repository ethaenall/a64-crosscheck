# SPDX-License-Identifier: Apache-2.0
"""Compare fresh and incremental builds as platform-specific files come and go."""
import os
from pathlib import Path
import select
import subprocess
import tempfile
import time

import differential
import project_edits
import rattle_macos_archive as archive
import rattle_macos_cases as cases

MAC = "pick.arm64-macos.rt"
LINUX = "pick.aarch64-linux.rt"
# None as the expected exit means a missing Mac module must prevent compilation.
STEPS = (("plain", None, None, 17), ("add-linux", LINUX, 31, None),
         ("add-mac", MAC, 53, 53), ("remove-mac", MAC, None, None),
         ("remove-linux", LINUX, None, 17))


def reply(stream):
    """Read one complete response from an unbuffered pipe with a single deadline."""
    end = time.monotonic() + 35
    line = b""
    while True:
        if not select.select([stream], [], [], max(0, end - time.monotonic()))[0]:
            raise TimeoutError("incomplete incremental reply")
        byte = stream.read(1)
        if not byte:
            raise ValueError("truncated incremental reply")
        line += byte
        if line in (b"ok\n", b"failed\n"):
            return line[:-1].decode("ascii")
        if not (b"ok\n".startswith(line) or b"failed\n".startswith(line)):
            raise ValueError("unexpected incremental reply")


def classify(data, folder):
    """Keep only the diagnostic category in the report."""
    errors = [s.strip() for s in data.splitlines() if s.lstrip().startswith(b"error:")]
    if not errors:
        return "none"
    for path in (MAC, folder / MAC):
        message = (f"error: there is no {path}, which this target needs, since the module has "
                   "a file for another target: only `x86_64-linux` reads its plain `.rt` file")
        if errors == [message.encode()]:
            return "missing-mac"
    return "other"


def observe(folder, env, mode, step, expected, status, stderr, previous):
    binary = folder / mode
    diagnostic = classify(stderr, folder)
    exists = os.path.lexists(binary)
    code = digest = None
    if exists and (binary.is_symlink() or not binary.is_file()):
        raise ValueError("invalid output type")
    retained = exists and previous is not None and project_edits.stamp(binary) == previous
    if status == "ok" and (not exists or b"checks no proof" not in stderr):
        raise ValueError("missing executable or unproved build notice")
    if status == "ok" and not retained:
        cases.native(archive.runner(folder, env, []), step, binary)
        code, digest = differential.execute(binary, env)
    if expected is None:
        matches = status == "failed" and diagnostic == "missing-mac" and not exists
    else:
        matches = status == "ok" and diagnostic == "none" and code == expected
    return dict(step=step, expected=expected, exit=code, image_sha256=digest, status=status,
                diagnostic=diagnostic, executable=exists, retained=retained, matches=matches)


def prepare(folder, modes, name, value, expected):
    """Keep the last good executable so a failed build has to remove it."""
    previous = dict.fromkeys(modes)
    if not name:
        return previous
    for mode in modes:
        binary = folder / mode
        if expected is not None:
            binary.unlink(missing_ok=True)
        elif binary.exists():
            previous[mode] = project_edits.stamp(binary)
    if value is None:
        (folder / name).unlink()
    else:
        (folder / name).write_bytes(f"pub fn value() -> u8 {{ {value} }}\n".encode())
    return previous


def run(kit, root, env):
    rows = {"baseline": [], "incremental": []}
    with tempfile.TemporaryDirectory(dir=root) as tmp, tempfile.TemporaryFile(dir=root) as errors:
        folder = Path(tmp)
        main, plain = folder / "main.rt", folder / "pick.rt"
        main.write_bytes(b"mod pick;\nfn main() -> u8 { pick::value() }\n")
        plain.write_bytes(b"pub fn value() -> u8 { 17 }\n")
        original = [project_edits.stamp(p) for p in (main, plain)]

        def command(mode):
            return [kit / "rattle", "build", "--target", "arm64-macos", "--unproved",
                    "--threads", "2", "--crate-name", "trial", "--output", folder / mode,
                    *differential.MODES[mode], f"trial={main}"]

        with subprocess.Popen(command("incremental"), cwd=folder, env=env, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=errors, bufsize=0) as proc:
            try:
                start = 0
                for step, name, value, expected in STEPS:
                    previous = prepare(folder, rows, name, value, expected)
                    if name:
                        proc.stdin.write(b"\n")
                    status = reply(proc.stdout)
                    # Rattle writes the diagnostic before sending the status on stdout.
                    end = os.fstat(errors.fileno()).st_size
                    if not 0 <= end - start <= 65536:
                        raise ValueError("unexpected diagnostic length")
                    data = os.pread(errors.fileno(), end - start, start)
                    if len(data) != end - start:
                        raise ValueError("truncated diagnostics")
                    start = end
                    rows["incremental"].append(observe(
                        folder, env, "incremental", step, expected, status, data, previous["incremental"]))
                    cold = subprocess.run(command("baseline"), cwd=folder, env=env,
                                          stdin=subprocess.DEVNULL, capture_output=True, timeout=35)
                    if cold.returncode not in (0, 1) or cold.stdout:
                        raise RuntimeError("unexpected baseline result")
                    status = "failed" if cold.returncode else "ok"
                    rows["baseline"].append(observe(
                        folder, env, "baseline", step, expected, status, cold.stderr, previous["baseline"]))
                    if [project_edits.stamp(p) for p in (main, plain)] != original:
                        raise ValueError("unchanged source was rewritten")
                tail, _ = proc.communicate(timeout=30)
                if tail or proc.returncode or os.fstat(errors.fileno()).st_size != start:
                    raise RuntimeError("unexpected incremental shutdown")
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
    return rows
