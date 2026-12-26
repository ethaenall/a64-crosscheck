#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Offline check of the named Rattle compiler candidate against its matching Foundation sources."""
import argparse
import json
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "compiler"))
import build_cases as b
import check
import rattle_macos_archive as archive
import bitops
import manifest
import differential


def proof(work, repo, kit, spec):
    b.require(not (repo / "build").exists(), "use a clean export")
    (repo / "build").symlink_to(kit, target_is_directory=True)
    subprocess.run([sys.executable, "-B", repo / "rattle/bootstrap/macos/generate_mounts.py"],
                   cwd=repo, check=True, timeout=150)
    b.require(check.MODELS["foundation"] == spec["model"], "model needs review")
    images = b.programs(repo, work, spec)
    extra = bitops.verify(kit / "rattle", work, spec)
    source = b.observations(images)
    b.require(source == (b.HERE / "Compiled/Extracted.lean").read_text(),
              "image changed, inspect the Mach-O and prove the new words before running")
    b.mutation_checks(images, source)
    check.prove(work, "foundation", repo, source)
    b.run_images(images)
    observer = work / "observer"
    observer.mkdir()
    n = check.exercise(observer, list(images[0].fn), [(i.a, i.b) for i in images])
    b.require(n == 103175, "incorrect input count")
    # An additional path to the same image, without relying on the verdict emitter.
    tool = kit / "rattle"
    mir, linked = work / "direct.mir", work / "direct"
    args = ["--crate-name", "distance_demo", "--output"]
    subprocess.run([tool, "mir", *args, mir, b.HERE / "fixture/distance_demo.rt"], cwd=work,
                   check=True, timeout=35)
    subprocess.run([tool, "arm64-link", "--unproved", "--target", "arm64-macos", *args, linked, mir],
                   cwd=work, check=True, timeout=35)
    b.require(b.digest(linked) == images[0].sha, "direct MIR link disagrees with verdict")
    print(f"PASS direct MIR link and {n} native u64 results with X19-X29 and SP", flush=True)
    return dict(bitwise=extra, lean="4.33.1", model=check.MODELS["foundation"], theorem_audits=list(check.THEOREMS),
                fresh_replay=True, lean_negative_controls=3, native_full_width_calls=n,
                bit_flips_rejected=1600, rejected_sources=len(b.BAD), direct_link_sha256=b.digest(linked),
                theorem_sha256=b.digest(work / "base/proof/distance_demo.theorem"),
                images=[dict(name=i.name, sha256=i.sha, caller_words=len(i.main), callee_words=len(i.fn),
                             callee_pc=hex(i.target), status=i.status, a=str(i.a), b=str(i.b)) for i in images])


def export(repo, dest, commit):
    # Read only committed objects, never files from a dirty checkout.
    dest.mkdir()
    with tempfile.TemporaryFile() as tar:
        subprocess.run(["git", "-C", repo, "archive", commit, "rattle", "antt", "x86-model", "arm64-model"],
                       check=True, stdout=tar, timeout=180)
        tar.seek(0)
        subprocess.run(["/usr/bin/tar", "-xf", "-", "-C", dest], stdin=tar, check=True, timeout=180)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    parser.add_argument("--mode", choices=["all", "proof", "differential"], default="all")
    parser.add_argument("--candidate", choices=sorted(manifest.PINS), default=manifest.DEFAULT)
    parser.add_argument("--programs", type=int, choices=(differential.ORIGINAL, differential.EXPANDED),
                        default=differential.EXPANDED)
    args = parser.parse_args()
    spec = manifest.read(args.candidate)
    out = args.out.resolve()
    out.mkdir(parents=True)
    data = dict(schema=2, candidate=args.candidate, manifest_sha256=manifest.PINS[args.candidate], status="failed", mode=args.mode, phase="package",
                platform=platform.mac_ver()[0], arch=platform.machine())
    try:
        b.require(platform.system() == "Darwin" and platform.machine() == "arm64", "native Apple silicon only")
        b.require(not any(k.startswith("DYLD_") for k in os.environ), "remove DYLD overrides")
        with tempfile.TemporaryDirectory(prefix="rattle-verify-") as t:
            work = Path(t).resolve()
            kit = archive.unpack(args.archive.resolve(), work, spec["archive_sha256"])
            data.update(archive.inspect_package(kit, spec["commit"]))
            data["archive_sha256"] = spec["archive_sha256"]
            manifest.check_identity(data, spec)
            data.update(cpu=subprocess.check_output(
                ["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip())
            if args.mode != "differential":
                data["phase"] = "export"
                repo = work / "foundation-src"
                export(args.repo.resolve(), repo, spec["commit"])
                data["phase"] = "proof"
                data["proof"] = proof(work, repo, kit, spec)
            if args.mode != "proof":
                data["phase"] = "differential"
                data["differential"] = differential.run(kit, work, out, count=args.programs)
            data.update(phase="complete", status="passed")
    except Exception as exc:
        data["failure_type"] = type(exc).__name__
        raise
    finally:
        (out / "report.json").write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
