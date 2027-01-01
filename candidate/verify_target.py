#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check which platform a trusted Foundation Mac compiler actually builds for."""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tarfile
import tempfile
import zlib

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import differential
import rattle_macos_archive as archive
import rattle_macos_cases as cases
import sibling_recovery

FIXTURES = ROOT / "target_cases"
CFG = ('target_arch="aarch64"', 'target_family="unix"', 'target_os="macos"',
       'target_vendor="apple"', 'unix')
KEYS = {line.partition("=")[0] for line in CFG} | {"windows"}


@dataclass(frozen=True)
class Selection:
    index: int
    mac: int
    linux: int

    def source(self, fault=False):
        template = (FIXTURES / "selection.rs").read_text(encoding="utf-8")
        for old, new in [(71, self.mac), (19, self.linux)]:
            token = "{ %d }" % old
            if template.count(token) != 1:
                raise ValueError("unexpected selection fixture")
            template = template.replace(token, "{ %d }" % new)
        return template


@dataclass(frozen=True)
class Module:
    index: int
    mac: int
    generic: int

    def write_sources(self, source, fault):
        # Only one sibling changes per edit. Rewriting the root can mask a stale module.
        files = {
            source.name: "mod pick;\nfn main() -> u8 { pick::value() }\n",
            "pick.rt": "pub fn value() -> u8 { %d }\n" % self.generic,
            "pick.arm64-macos.rt": "pub fn value() -> u8 { %d }\n" % self.mac,
            "pick.aarch64-linux.rt": "pub fn value() -> u8 { 31 }\n",
        }
        for name, text in files.items():
            path = source.parent / name
            if not path.exists() or path.read_bytes() != text.encode():
                path.write_bytes(text.encode())


SELECTION = tuple(Selection(i, *pair) for i, pair in enumerate(
    [(71, 19), (71, 61), (73, 61), (73, 19), (71, 19)]))
MODULES = tuple(Module(i, *pair) for i, pair in enumerate(
    [(53, 17), (55, 17), (55, 29), (53, 29)]))


def settings(lines):
    # Other features can change between compilers. Reject duplicate or contradictory
    # target keys even if one copy names the expected value.
    return sorted(line for line in lines
                  if line.partition("=")[0].strip() in KEYS)


def observe(kit, work, env, report):
    report["phase"] = "query"
    query = archive.invoke([kit / "rattle", "--print", "cfg", "--target", "arm64-macos"],
                           work, env, 20, None)
    if query.returncode < 0:
        raise RuntimeError("target query terminated")
    selected = settings(query.stdout.splitlines())
    report["query"] = {"exit": query.returncode, "matches": selected == sorted(CFG)}
    mismatches = []
    if query.returncode or selected != sorted(CFG):
        mismatches.append("query")

    for name, edits in (("selection", SELECTION), ("modules", MODULES)):
        report[name] = {}
        for mode in differential.MODES:
            report["phase"] = f"{name}/{mode}"
            runs = differential.session(kit, work, env, mode, edits, rust_dialect=name == "selection")
            rows = [{"expected": edit.mac, "exit": code, "image_sha256": digest}
                    for edit, (code, digest) in zip(edits, runs, strict=True)]
            report[name][mode] = rows
            if any(row["exit"] != row["expected"] for row in rows):
                mismatches.append(report["phase"])

    report["phase"] = "platform"
    source, binary = work / "platform.rt", work / "platform"
    source.write_bytes((FIXTURES / source.name).read_bytes())
    run = archive.runner(work, env, [])
    run("build", ["/bin/bash", kit / "build.sh", source, binary])
    cases.native(run, "platform", binary)
    # The archive runner normalizes line endings. Compare the actual output bytes here.
    result = subprocess.run([binary], cwd=work, env=env, stdin=subprocess.DEVNULL,
                            check=True, capture_output=True, timeout=10)
    expected = (FIXTURES / "platform.stdout").read_bytes()
    # Keep arbitrary compiler output, paths and environment details out of reports.
    labels = ("arch_os_family", "dynamic_library", "executable", "long_filename")
    lines = expected.splitlines(keepends=True)
    observed = result.stdout.splitlines(keepends=True)
    differences = [name for i, (name, wanted) in enumerate(zip(labels, lines, strict=True))
                   if i >= len(observed) or observed[i] != wanted]
    if len(observed) > len(lines):
        differences.append("extra_output")
    report["platform"] = {"stdout_sha256": sha256(result.stdout).hexdigest(),
                          "stderr_empty": not result.stderr, "differences": differences}
    if differences or result.stderr:
        mismatches.append("platform")
    report.update(phase="complete", mismatches=mismatches,
                  status="mismatch" if mismatches else "passed")


def check(path, checksum, commit, *, recovery=False):
    report = {"schema": 1, "status": "error", "phase": "setup"}
    try:
        if sys.platform != "darwin" or platform.machine() != "arm64" or sys.version_info < (3, 11):
            raise ValueError("unsupported host")
        if any(key.startswith("DYLD_") for key in os.environ):
            raise ValueError("remove loader overrides")
        if not re.fullmatch(r"[a-f0-9]{40}", commit):
            raise ValueError("expected source revision")
        with tempfile.TemporaryDirectory(prefix="Mac target Ω ") as tmp:
            root = Path(tmp).resolve()
            report["phase"] = "archive"
            kit = archive.unpack(path, root, checksum)
            report.update(archive.inspect_package(kit, commit), archive_sha256=checksum)
            report["phase"] = "binaries"
            env = archive.clean_environment(root)
            run = archive.runner(root, env, [])
            cases.native(run, "compiler", kit / "rattle")
            lib = kit / "libantt_facade.dylib"
            run("signature", ["/usr/bin/codesign", "--verify", "--strict", lib])
            if run("facade", ["/usr/bin/lipo", "-archs", lib]).stdout.strip() != "arm64":
                raise ValueError("wrong facade architecture")
            linkage = run("linkage", ["/usr/bin/otool", "-L", kit / "rattle"])
            if "\t@loader_path/libantt_facade.dylib (" not in linkage.stdout:
                raise ValueError("expected adjacent facade")
            observe(kit, root, env, report)
            if recovery:
                report["phase"] = "sibling_recovery"
                report["sibling_recovery"] = sibling_recovery.run(kit, root, env)
                runs = report["sibling_recovery"]
                steps = [s[0] for s in sibling_recovery.STEPS]
                if set(runs) != {"baseline", "incremental"}:
                    raise ValueError("missing build mode")
                for mode, rows in runs.items():
                    if [row["step"] for row in rows] != steps:
                        raise ValueError("incomplete module edit sequence")
                    if not all(row["matches"] for row in rows):
                        report["mismatches"].append(f"sibling_recovery/{mode}")
                        report["status"] = "mismatch"
                report["phase"] = "complete"
    except (OSError, ValueError, RuntimeError, EOFError, tarfile.TarError, zlib.error, subprocess.SubprocessError) as exc:
        report.update(status="error", reason=type(exc).__name__)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--sha256", required=True, help="independently verified archive digest")
    parser.add_argument("--commit", required=True, help="full Foundation source commit")
    parser.add_argument("--sibling-recovery", action="store_true",
                        help="also test the proposed missing Mac module rule from Foundation #717")
    args = parser.parse_args()
    report = check(args.archive, args.sha256, args.commit, recovery=args.sibling_recovery)
    print(json.dumps(report, indent=2, sort_keys=True))
    return {"passed": 0, "mismatch": 1, "error": 2}[report["status"]]


if __name__ == "__main__":
    sys.exit(main())
