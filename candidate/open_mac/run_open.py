#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Offline check of the named Rattle compiler candidate against its matching Open Rattle sources."""
import argparse
import json
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
sys.path.insert(0, str(ROOT))
import build_cases as b
import check
import rattle_macos_archive as archive
import bitops
import differential


def proof(work, repo, kit, spec):
    b.require(not (repo / "build").exists(), "use a clean export")
    (repo / "build").symlink_to(kit, target_is_directory=True)
    subprocess.run([sys.executable, "-B", repo / "rattle/bootstrap/macos/generate_mounts.py"],
                   cwd=repo, check=True, timeout=150)
    b.require(check.MODELS["open"] == spec["model"], "model needs review")
    images = b.programs(repo, work, spec)
    extra = bitops.verify(kit / "rattle", work, spec)
    source = b.observations(images)
    b.require(source == b.reviewed_source(spec.get("images")),
              "image changed, inspect the Mach-O and prove the new words before running")
    b.mutation_checks(images, source)
    check.prove(work, "open", repo, source)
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
    return dict(bitwise=extra, lean="4.33.1", model=check.MODELS["open"], theorem_audits=list(check.THEOREMS),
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
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 7), default=1, help="parallel differential sessions")
    parser.add_argument("--profile", choices=["preview", "integrated"], default="preview")
    parser.add_argument("--mode", choices=["proof", "differential", "all"], default="all")
    args = parser.parse_args()
    if sys.platform != "darwin" or platform.machine() != "arm64" or sys.version_info < (3, 11):
        parser.error("use native Python 3.11 or newer on Apple silicon")
    if any(k.startswith("DYLD_") for k in os.environ):
        parser.error("remove DYLD overrides")
    spec = json.loads((ROOT / (args.profile + ".json")).read_text())
    if args.profile == "integrated":
        b.require(isinstance(spec.get("images"), dict), "missing integrated image pins")
    out = args.out.resolve()
    out.mkdir(parents=True)
    report = dict(status="failed", phase="archive", mode=args.mode, profile=args.profile, jobs=args.jobs, macos=platform.mac_ver()[0],
                  cpu=subprocess.check_output(["/usr/sbin/sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip(),
                  inputs=spec)
    try:
        with tempfile.TemporaryDirectory(prefix="Open Rattle Ω ") as tmp:
            work = Path(tmp).resolve()
            kit = archive.unpack(args.archive.resolve(), work, spec["archive_sha256"])
            for name, key in [("rattle", "compiler_sha256"), ("libantt_facade.dylib", "facade_sha256")]:
                b.require(b.digest(kit / name) == spec[key], f"unexpected {name}")
                subprocess.run(["codesign", "--verify", "--strict", kit / name], check=True)
            b.require((kit / "VERSION").read_text().splitlines()[1:] ==
                      ["commit " + spec["commit"], "repository https://github.com/openrattleorg/rattle"],
                      "incorrect source identity")
            if args.mode in ("proof", "all"):
                report["phase"] = "proof"
                repo = work / "checkout"
                export(args.repo.resolve(), repo, spec["commit"])
                report["proof"] = proof(work, repo, kit, spec)
            if args.mode in ("differential", "all"):
                report["phase"] = "differential"
                report["differential"] = differential.run(kit, work, out, count=differential.EXPANDED, jobs=args.jobs)
        report.update(status="passed", phase="complete")
    finally:
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
