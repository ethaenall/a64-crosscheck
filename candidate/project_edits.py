# SPDX-License-Identifier: Apache-2.0
"""Check target selection and cache invalidation through the packaged project driver."""
import os
import subprocess
import sys

import rattle_macos_archive as archive
import rattle_macos_cases as cases

MAC = "pick.arm64-macos.rt"
GENERIC = "pick.rt"
MAIN = b'mod pick;\n#[unconfined]\nfn main() { println!("{}", pick::value()); }\n'
TYPE = "error: expected `u32`, found `bool`"
DENY = "error: there is a warning, and `--warnings deny` makes a warning an error"


def edit(path, expression):
    data = f"pub fn value() -> u32 {{ {expression} }}\n".encode()
    path.write_bytes(data)


def stamp(path):
    stat = path.stat()
    return stat.st_dev, stat.st_ino, stat.st_ctime_ns, stat.st_mtime_ns, archive.sha(path)


def diagnosis(stderr):
    """Classify known diagnostics without retaining arbitrary compiler output."""
    lines = stderr.splitlines()
    errors = [s for s in lines if s.startswith(("warning:", "error:", "note: `rattle lint` could not run"))]
    if not errors:
        return "none"
    for name, variable in [(MAC, "mac_probe"), (GENERIC, "generic_probe")]:
        warning = f"warning: unused variable: `{variable}` [unused_variables]"
        if errors == [warning, DENY] and location(lines, warning, name, 29):
            return "warning/" + name
        if errors == [TYPE, "error: could not compile `sample`"] and location(lines, TYPE, name, 25):
            return "type/" + name
    return "other"


def location(lines, message, name, column):
    return any(x == message and y.strip() == f"--> src/{name}:1:{column}"
               for x, y in zip(lines, lines[1:]))


def exercise(kit, work, report):
    work.mkdir()
    env = archive.clean_environment(work)
    driver = [sys.executable, "-IB", kit / "cargo-rattle"]
    run = archive.runner(work, env, [])
    report.update(step="new", cases=[], mismatches=[])
    run("new", [*driver, "new", "--no-agents", "sample"])
    project = work / "sample"
    src = project / "src"
    main = src / "main.rt"
    main.write_bytes(MAIN)
    start = stamp(main)
    mac, generic = src / MAC, src / GENERIC

    def command(step, action, value=None, expect="none", cached=False):
        label = f"{step}/{action}"
        report["step"] = label
        args = {"debug": ["run"], "release": ["run", "--release"],
                "check": ["check"], "deny": ["check", "--warnings", "deny"]}[action]
        exe = project / "target" / action / "sample"
        before = stamp(exe) if cached and exe.is_file() else None
        result = archive.invoke([*driver, *args, "--compiler", kit], project, env, 180, None)
        if result.returncode < 0:
            raise RuntimeError("driver terminated")
        output = "" if value is None else f"{value}\n"
        observed = diagnosis(result.stderr)
        expected_exit = 0 if expect == "none" else 101
        row = dict(case=label, exit=result.returncode, diagnostic=observed,
                   expected_exit=expected_exit, expected_diagnostic=expect,
                   expected_stdout=output, stdout_matches=result.stdout == output,
                   printed=result.stdout.strip() if result.stdout in ("17\n", "53\n", "55\n")
                   else "other" if result.stdout else "empty")
        ok = result.returncode == expected_exit and observed == expect and row["stdout_matches"]
        if result.returncode == 0 and action in ("debug", "release"):
            cases.native(run, label, exe)
            # Check what a user gets by launching the installed file, independent of the driver.
            direct = subprocess.run([exe], cwd=project, env=env, stdin=subprocess.DEVNULL,
                                    capture_output=True, timeout=10)
            row["executable_matches"] = (direct.returncode == 0 and direct.stdout == output.encode()
                                         and not direct.stderr)
            ok = ok and row["executable_matches"]
            if cached:
                row["reused"] = before == stamp(exe)
                ok = ok and row["reused"]
        report["cases"].append(row)
        if not ok:
            report["mismatches"].append(label)
        if stamp(main) != start:
            raise ValueError("project root source changed")

    def builds(step, value, cached=False):
        for action in ("debug", "release"):
            command(step, action, value, cached=cached)

    edit(generic, "17")
    builds("fallback", 17)
    edit(mac, "53")
    builds("added", 53)
    builds("unchanged", 53, cached=True)

    # Preserve length and mtime so an implementation checking only those will fail.
    old = mac.stat()
    edit(mac, "55")
    os.utime(mac, ns=(old.st_atime_ns, old.st_mtime_ns))
    if mac.stat().st_mtime_ns != old.st_mtime_ns or mac.stat().st_size != old.st_size:
        raise ValueError("edit did not preserve file metadata")
    builds("same-size", 55)

    edit(mac, "true")
    for action in ("check", "debug", "release"):
        command("bad-mac", action, expect="type/" + MAC)
    edit(mac, "55")
    edit(generic, "true")
    command("bad-fallback", "check")
    builds("bad-fallback", 55)

    edit(generic, "17")
    edit(mac, "let mac_probe = 7u32; 55")
    for step in ("warning", "repeat-warning"):
        command(step, "deny", expect="warning/" + MAC)
    edit(mac, "55")
    edit(generic, "let generic_probe = 7u32; 17")
    command("inactive-warning", "deny")

    # Removal makes the fallback active. Its warning must now be visible.
    mac.unlink()
    command("fallback-warning", "deny", expect="warning/" + GENERIC)
    edit(generic, "17")
    command("repaired", "deny")
    builds("repaired", 17)
    report["step"] = "complete"
