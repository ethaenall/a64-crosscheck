#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check two trusted CI artifacts. This does not test a release archive or qualify for the matrix."""
from hashlib import sha256
import argparse
import json
import os
from pathlib import Path
import platform
import stat
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential
import manifest
import verify_candidate as gate

SCHEMA = "a64-crosscheck.ci-pair.v1"
MAX_BYTES = 256 * 1024 * 1024


def _read(path, expected, name):
    # A FIFO must fail immediately. Check the opened file and refuse final symlinks.
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError(f"expected a regular file for {name}")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= MAX_BYTES:
            raise ValueError(f"invalid {name} input")
        data = stream.read(info.st_size + 1)
    if len(data) != info.st_size or sha256(data).hexdigest() != expected:
        raise ValueError(f"{name} SHA-256 mismatch")
    return data


def stage(work, compiler, facade, spec):
    kit = work / "pair"
    kit.mkdir(mode=0o700)
    pair = (("rattle", compiler, spec["compiler_sha256"]),
            ("libantt_facade.dylib", facade, spec["facade_sha256"]))
    for name, source, expected in pair:
        # Copy only checked bytes. Never run a file in the supplied directory.
        data = _read(source, expected, name)
        with (kit / name).open("xb") as dest:
            dest.write(data)
        del data
    if {p.name for p in kit.iterdir()} != {name for name, _, _ in pair}:
        raise ValueError("unexpected file in staged CI pair")
    for name, _, expected in pair:
        _read(kit / name, expected, name)
    (kit / "rattle").chmod(0o700)
    (kit / "libantt_facade.dylib").chmod(0o600)
    return kit


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, help="rattle from the stage-a artifact")
    parser.add_argument("facade", type=Path, help="libantt_facade.dylib from the same CI run")
    parser.add_argument("--repo", type=Path, required=True, help="trusted local Foundation checkout")
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    parser.add_argument("--candidate", choices=sorted(manifest.PINS), default=manifest.DEFAULT)
    parser.add_argument("--programs", type=int, choices=(differential.ORIGINAL, differential.EXPANDED),
                        default=differential.EXPANDED)
    args = parser.parse_args(argv)
    spec = manifest.read(args.candidate)
    out = args.out.resolve()
    out.mkdir(parents=True)
    report = dict(schema=SCHEMA, mode="pair", archive_verified=False, candidate=args.candidate,
                  manifest_sha256=manifest.PINS[args.candidate], status="failed", phase="inputs")
    try:
        if sys.platform != "darwin" or platform.machine() != "arm64":
            raise ValueError("native Apple silicon only")
        if any(key.startswith("DYLD_") for key in os.environ):
            raise ValueError("remove DYLD overrides for the CI pair check")
        with tempfile.TemporaryDirectory(prefix="a64-pair-") as temp:
            work = Path(temp).resolve()
            kit = stage(work, args.compiler, args.facade, spec)
            report.update(compiler_sha256=spec["compiler_sha256"], facade_sha256=spec["facade_sha256"],
                          commit=spec["commit"], platform=platform.mac_ver()[0], arch=platform.machine(),
                          cpu=subprocess.check_output(
                              ["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip())
            report["phase"] = "export"
            repo = work / "foundation-src"
            gate.export(args.repo.resolve(), repo, spec["commit"])
            report["phase"] = "proof"
            report["proof"] = gate.proof(work, repo, kit, spec)
            report["phase"] = "differential"
            report["differential"] = differential.run(kit, work, out, count=args.programs)
        report.update(phase="complete", status="passed")
        print("PASS CI compiler and facade only. Release archive not checked.")
    except Exception as exc:
        # Keep private paths and tool output in the local terminal.
        report["failure_type"] = type(exc).__name__
        raise
    finally:
        (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
