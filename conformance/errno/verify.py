#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check both linked errno lookups against a pinned Open Rattle model."""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from image import images

MODEL = ("A64/State", "A64/Insn", "A64/Float", "A64/Decode", "A64/Encode", "A64/Exec", "A64")
THEOREMS = (
    "higher", "write0", "write9", "cmpStep", "guardStep", "adrStep", "branchStep",
    "addStep", "loadStep", "negStep", "table", "mappedRead", "advance", "inRange", "outside",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def render(site):
    """Keep fetched instructions, aligned data cells and expected bytes separate."""
    def cells(values, width):
        return "".join(f"  if a = {a:#x} then some 0x{w:0{width}x} else\n" for a, w in values.items())

    return f"""import A64
namespace Darwin
open A64

def first : Word := {site['first']:#x}

def linkedCode (a : Nat) : Option (BitVec 32) :=
{cells(site['code'], 8)}  none

def linkedMemory (a : Nat) : Option Word :=
{cells(site['memory'], 16)}  none

def reference : List Nat := {list(site['expected'])}

end Darwin
"""


def run(project, *args, reject=None):
    # Only add the parent for a site. During model compilation the parent is the system temp area.
    paths = (project,) if (project / "lean-toolchain").is_file() else (project, project.parent)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="2")
    task = subprocess.run(args, cwd=project, env=env, encoding="utf-8", timeout=300,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        # Count a control only when the expected theorem fails for a semantic reason.
        source = (project / args[-1]).read_text(encoding="utf-8").splitlines()
        start = next(i for i, s in enumerate(source, 1) if s.startswith(f"theorem {reject} "))
        err = re.search(r"^\w+\.lean:(\d+):\d+: error:", task.stdout, re.M)
        reason = "is false" if reject == "table" else "is not definitionally equal"
        if task.returncode == 1 and err and start <= int(err[1]) <= start + 4 and reason in task.stdout:
            return
        raise ValueError(f"expected rejection at {reject}\n{task.stdout[:1500]}")
    if task.returncode:
        raise RuntimeError(f"{' '.join(args)} failed\n{task.stdout[-3500:]}")
    return task.stdout


def build(project, module, reject=None):
    return run(project, "lean", "-j2", "-M1050", "-DwarningAsError=true",
               "-o", module + ".olean", module + ".lean", reject=reject)


def prepare(root, model):
    if (model / "arm64-model").is_dir():
        model = model / "arm64-model"
    lines = (HERE / "model.sha256").read_text(encoding="utf-8").splitlines()
    hashes = {name: digest for digest, name in (line.split() for line in lines)}
    (root / "A64").mkdir()
    for name in ["lean-toolchain", *(m + ".lean" for m in MODEL)]:
        data = (model / name).read_bytes()
        if sha256(data).hexdigest() != hashes[name]:
            raise ValueError(f"Open Rattle source mismatch: {name}")
        (root / name).write_bytes(data)
    version = run(root, "lean", "--version").strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(f"expected Lean 4.33.1, got {version}")
    for module in MODEL:
        build(root, module)


def prove(project, site, reject=None):
    project.mkdir()
    (project / "Image.lean").write_text(render(site), encoding="utf-8")
    build(project, "Image")
    for module in ("Slice", "Verify"):
        source = module + ".lean"
        shutil.copyfile(HERE / source, project / source)
        if reject and module == ("Verify" if reject == "table" else "Slice"):
            return build(project, module, reject)
        build(project, module)


def audit(project, fresh):
    commands = "".join(f"#print axioms Darwin.{name}\n" for name in THEOREMS)
    (project / "Audit.lean").write_text("import Verify\n" + commands, encoding="utf-8")
    report = build(project, "Audit")
    for name in THEOREMS:
        match = re.search(rf"^'Darwin\.{name}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                          report, re.M)
        if not match or set((match[1] or "").split(", ")) - ALLOWED - {""}:
            raise ValueError(f"unexpected dependencies for {name}\n{report}")
    for module in ("Image", "Slice", "Verify"):
        replay = run(project, "leanchecker", "-v", module)
        if f"replaying {module}" not in replay.splitlines():
            raise ValueError(f"missing kernel replay for {module}")
    if fresh:
        run(project, "leanchecker", "--fresh", "Audit")
        print("Replayed imported dependencies from scratch", flush=True)


def controls(root, site):
    pc = site["first"]
    table = site["table"]
    for kind, theorem in (("condition", "guardStep"), ("load_width", "loadStep"),
                          ("branch_target", "branchStep"), ("table_byte", "table"),
                          ("unmap_zero", "table"), ("oracle", "table")):
        code, memory, expected = dict(site["code"]), dict(site["memory"]), list(site["expected"])
        if kind == "condition":
            code[pc + 4] ^= 1
        elif kind == "load_width":
            code[pc + 128] = 0x79400120  # LDRH instead of LDRB
        elif kind == "branch_target":
            code[pc + 12] += 1
        elif kind == "table_byte":
            a = table + 60
            memory[a & ~7] ^= 1 << (8 * (a % 8))
        elif kind == "unmap_zero":
            # Missing reads return zero. Make every byte in that cell appear
            # correct so that only the explicit mapping check can reject it.
            del memory[table & ~7]
            expected[:8 - table % 8] = [0] * (8 - table % 8)
        elif kind == "oracle":
            expected[104] ^= 1
        prove(root / kind, dict(site, code=code, memory=memory, expected=expected), theorem)
        print(f"Rejected {kind} at Darwin.{theorem}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--open", type=Path, required=True, help="pinned Open Rattle checkout or arm64-model")
    parser.add_argument("--controls", action="store_true", help="reject six mutations at the first site")
    parser.add_argument("--fresh", action="store_true", help="also replay imports at the first site")
    args = parser.parse_args()
    sites = images()
    if len(sites) != 2 or sites[0]["first"] == sites[1]["first"]:
        raise ValueError("expected two distinct linked lookups")
    with tempfile.TemporaryDirectory(prefix="errno-") as tmp:
        root = Path(tmp).resolve()
        prepare(root, args.open)
        for i, site in enumerate(sites):
            project = root / f"site{i}"
            prove(project, site)
            audit(project, args.fresh and i == 0)
            print(f"CMP {site['first']:#x}: checked indices 0..107 and all other unsigned X0", flush=True)
        if args.controls:
            controls(root, sites[0])
        print(f"PASS: {len(sites)} lookup sites, {len(THEOREMS)} theorems audited per site")


if __name__ == "__main__":
    main()
