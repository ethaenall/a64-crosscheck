# SPDX-License-Identifier: Apache-2.0
"""Self-host the proposed patch in isolation. This is an integration test, not a proof."""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import check
import incremental
from check import compiler, require


# The kernel build ID changes when the compiler changes. Pin each artifact
# for this compiler as well as checking its verdict and common executable.
PATCHED = "a4ad6527672dd9a9f0e2c4afdbf2e51fa53c6fb21b98db6634c484414f93c4ed"
DISTANCE = "ad58052b304eae9d80db58f920ddeec14a6d332f3304724881a2d713a2ecb646"
ENCODER = "c09c69cea2c0bf26d8bad90b03a0051465e20823510eacd03eba370896fc33be"


def run_stage(builder, seed, stage, library):
    require(library.is_file(), "missing prebuilt AnTT facade")
    cmd = [sys.executable, "-B", builder, "build-rattle", seed, stage,
           "--dylib", library, "-j", "4"]
    result = subprocess.run(cmd, cwd=stage.parent, timeout=900, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"self-host build failed\n{result.stdout[-3000:]}")
    binary = stage / "rattle"
    subprocess.run(["/usr/bin/codesign", "--verify", "--strict", binary], check=True)
    require(compiler.digest(stage / library.name) == compiler.digest(library), "changed facade")
    print(f"PASS {stage.name} signed Mac compiler {compiler.digest(binary)}", flush=True)
    return binary


def verify(repo, work):
    compiler.check_port(repo)
    fixed, _ = check.source_copy(repo, work / "candidate")
    src = check.contracts.SOURCE
    copy = work / "copy"
    for folder in ("rattle", "antt"):
        shutil.copytree(repo / folder, copy / folder, symlinks=True)
    require((copy / src).resolve() == copy / src and compiler.digest(copy / src) == check.ORIGINAL,
            "expected a regular private copy of the encoder")
    for name in ("arm64.rt", "lib.rt", "incremental.rt"):
        out = (copy / src).with_name(name)
        require(out.resolve() == out, f"expected a private file for {name}")
        shutil.copyfile((work / "candidate" / src).with_name(name), out)
    require((copy / "rattle/antt/lib/src/Binary.antt").is_file(), "incomplete AnTT source copy")
    build = copy / "build"
    build.mkdir()
    scripts = copy / "rattle/bootstrap/macos"
    seed = repo / "build/rattle"
    library = seed.with_name("libantt_facade.dylib")
    print("Integration only. The port self-host builder and native tests use --unproved.", flush=True)
    first = run_stage(scripts / "build_rattle.py", seed, build / "stage3", library)
    second = run_stage(scripts / "build_rattle.py", first, build / "stage4", library)
    require(compiler.digest(second) == PATCHED, "unexpected compiler build")
    require(first.read_bytes() == second.read_bytes(), "self-hosted binaries differ")
    require(second.read_bytes() != seed.read_bytes(), "patch did not affect compiler")
    require(compiler.digest(first.parent / "arm64_macos.mir") ==
            compiler.digest(second.parent / "arm64_macos.mir") !=
            compiler.digest(repo / "build/stage4/arm64_macos.mir"), "unexpected backend MIR")
    print("PASS two successive builds byte-identical, compiler and backend MIR differ from seed", flush=True)
    shutil.copy2(second, build / "rattle")
    shutil.copy2(library, build / library.name)
    subprocess.run([sys.executable, "-B", scripts / "check_native.py", build / "rattle"],
                   cwd=copy, check=True, timeout=600)
    incremental.verify(repo, build / "rattle")
    rows = check.assembler.samples(work / "oracle")
    outcome = check.native._interpret(copy, work / "interpreter", fixed, check.native._test(fixed, rows))
    require(outcome == f"returned {check.native._OK}" and len(rows) == 8203,
            f"rebuilt interpreter failed: {outcome}")
    print("PASS rebuilt compiler strict MIR, all 8,203 candidate vectors", flush=True)

    # The theorem harness expects pristine input and applies the patch itself.
    # Give it the original read-only Rattle source and the rebuilt tool.
    host = work / "harness"
    host.mkdir()
    (host / "rattle").symlink_to(repo / "rattle", target_is_directory=True)
    (host / "build").symlink_to(build, target_is_directory=True)
    check.linked(host, work, "rebuilt compiler", DISTANCE)
    print("Rebuilt compiler distance theorem", DISTANCE, flush=True)
    proof = check.contracts.verify(host, work / "proof")
    require(proof["theorem_sha256"] == ENCODER, "unexpected rebuilt compiler encoder theorem")
    print("Rebuilt compiler encoder theorem", ENCODER, flush=True)
    print("PASS rebuilt compiler AnTT encoder theorem, verdict and both controls", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="a64-rebuild-") as tmp:
        verify(args.compiler.resolve(), Path(tmp).resolve())
