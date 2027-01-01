# SPDX-License-Identifier: Apache-2.0
"""Rebuild the ARM64 encoder proof from pinned local sources on Apple Silicon."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

import bufcheck
import encoder
import kernel
import linkcheck
import movn
from oracle import assembler, integers, native
from source import contracts

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "compiler"))
import build_cases as compiler
from build_cases import require

ORIGINAL = "173abd290234d90f6039c391616499a7c84f3797a5a77ed18231b72d639d6f94"
REPAIRED = "2f54663fc35bbf8731981cfd31cad85cb740d1d42f803115980f4d57b7a3ef6b"
BUFFER = "45bfca0f5eba2212c1c145cd8260e885f7a163e74da47fed819839b9d04190d0"
LINKER = "0fd7a8d2cf9ecf5533c962c624ae05d20a1a9cc1b316f9d8bca44b97e3621f0d"
INCREMENTAL = "e9f0eba5195cf456634b5295925e9971afbd14ce60a9aee6ace31d70dcdc9778"
BINARY = "aa47856b95e55bc7619882cb9c6a9ab927ada54bfed9414e1a75ba1f33780479"
ENCODER_PROOF = "372bf791996e369a0c50e7b1a2f5d1b1e5b58d716edd5ce730b635833e4252b5"
THEOREM = "f6a99eea18e800ba6b2a25277de1c9a4b266cea7374d62377d2907a54e71ea53"


def source_copy(repo, work):
    src = repo / contracts.SOURCE
    original = src.read_bytes()
    require(sha256(original).hexdigest() == ORIGINAL, "unexpected arm64.rt")
    require(compiler.digest(src.with_name("buf.rt")) == BUFFER, "unexpected buf.rt")
    require(compiler.digest(src.with_name("lib.rt")) == LINKER, "unexpected lib.rt")
    require(compiler.digest(src.with_name("incremental.rt")) == INCREMENTAL, "unexpected incremental.rt")
    text = original.decode("utf-8")
    fixed = native.candidate(text)
    require(fixed == contracts.corrected(text) and sha256(fixed.encode()).hexdigest() == REPAIRED,
            "proof and MIR source variants differ")
    out = work / contracts.SOURCE
    out.parent.mkdir(parents=True)
    out.write_bytes(original)
    before = b"target_off.wrapping_sub(pc) as i64"
    after = b"target_off.wrapping_sub(pc).cast_signed()"
    expected = {}
    for name in ("lib.rt", "incremental.rt"):
        body = src.with_name(name).read_bytes()
        require(body.count(before) == 1, f"unexpected branch guard in {name}")
        out.with_name(name).write_bytes(body)
        expected[name] = body.replace(before, after)
    patches = [HERE / "source/mask-signed.patch", HERE / "source/link-cast.patch"]
    # This directory contains only a copy. No git index or tracked files are written.
    for options in (["--check"], []):
        subprocess.run(["git", "apply", "--whitespace=error", *options, *patches],
                       cwd=work, check=True, timeout=30)
    require(compiler.digest(out) == REPAIRED, "patch does not produce proved source")
    for name, data in expected.items():
        require(out.with_name(name).read_bytes() == data, f"unreviewed change to {name}")
    functions = encoder.parse(fixed)
    require(functions == encoder.parse(text), "lifted bit arithmetic differs")
    instructions = [f for f in functions.values() if f.public]
    require(len(functions) == 128 and len(instructions) == 124 and
            sum(bool(f.args) for f in instructions) == 119, "unexpected encoder inventory")
    print("PASS both isolated patches, 119 encoders + 5 fixed words", flush=True)
    return fixed, functions


def linked(repo, work, compiler_name="original bootstrap", expected_proof=THEOREM):
    demo = (compiler.HERE / "fixture/distance_demo.rt").read_text(encoding="utf-8")
    binary, proof = compiler.build(repo, work / "linked", work / "logic", demo)
    image = compiler.extract(binary, *compiler.CASES[0])
    require(image.sha == BINARY, f"unexpected linked image {image.sha}")
    require(proof == expected_proof, f"unexpected {compiler_name} distance theorem {proof}")
    target = (compiler.HERE / "Compiled/Extracted.lean").read_text(encoding="utf-8")
    facts = (f"mainPC = {compiler.BASE:#x} ∧ fnPC = {image.target:#x} ∧\n"
             f"    mainWords = {compiler.literal(image.main)} ∧\n"
             f"    fnWords = {compiler.literal(image.fn)} := by\n  decide +kernel")
    require(target.count(facts) == 1, "image and Lean transcript differ")
    subprocess.run(["/usr/bin/codesign", "--verify", "--strict", binary], check=True)
    print(f"PASS {compiler_name} rebuilt the signed 24 + 26 word fixture {image.sha}", flush=True)
    compiler.run_images([image])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True, type=Path)
    for flavor in kernel.MODEL:
        parser.add_argument("--" + flavor, required=True, type=Path)
    args = parser.parse_args()
    require((platform.system(), platform.machine()) == ("Darwin", "arm64"),
            "requires native Apple Silicon macOS")
    os.environ.setdefault("LEAN_NUM_THREADS", "5")
    os.environ["GIT_OPTIONAL_LOCKS"] = "0"
    repo = args.compiler.resolve()
    compiler.check_port(repo)
    with tempfile.TemporaryDirectory(prefix="a64-backend-") as tmp:
        work = Path(tmp)
        fixed, functions = source_copy(repo, work / "patch")
        rows = assembler.samples(work / "oracle")
        require(len(rows) == 8203 and sum(min(a, default=0) < 0 for _, a, _ in rows) == 414,
                "unexpected assembler test matrix")
        print("PASS Apple assembler, 8,203 unique vectors including 414 negative inputs", flush=True)
        capture = integers.verify(work / "integers")
        with ThreadPoolExecutor(max_workers=2) as pool:
            jobs = [pool.submit(kernel.verify, work / name, getattr(args, name).resolve(),
                                name, functions, rows, capture) for name in kernel.MODEL]
            native.native(repo, work / "oracle", rows)
            bufcheck.verify(repo, work / "buffer")
            bufcheck.branch_limits(repo, work / "imm19")
            bufcheck.stack_offsets(repo, work / "stack-offsets")
            linkcheck.verify(repo, work / "branches")
            movn.verify(work / "hardware")
            proof = contracts.verify(repo, work / "source")
            require(proof["theorem_sha256"] == ENCODER_PROOF and
                    proof["candidate_sha256"] == REPAIRED, "unexpected source proof")
            print("PASS AnTT checked 42 logic libraries, 130 functions and methods, "
                  "5 fixed words, verdict and native exit 42", flush=True)
            print("PASS AnTT rejected the changed ADD opcode and old signed cast at -1", flush=True)
            print("Encoder theorem", proof["theorem_sha256"], flush=True)
            linked(repo, work)
            for job in jobs:
                job.result()
        for name in kernel.MODEL:
            kernel.controls(work / name, fixed)
    print("PASS backend checks complete (encoder milestone only)", flush=True)


if __name__ == "__main__":
    main()
