# SPDX-License-Identifier: Apache-2.0
"""Replay the indirect-call proofs and bind them to the observed instruction words."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run as probe

# A64.lean and its imports at rattle-foundation/rattle 9ed53745c33f923045e061685c80ff6c36f0f151.
SOURCES = ("A64", "A64/State", "A64/Insn", "A64/Decode", "A64/Encode",
           "A64/Float", "A64/Exec", "A64/Run")
MODEL = "74422e3794fae60bffba0571bd03226d8e2d2238da531c64f87faeeab8d727e4"
IMAGES = ("blr16", "blr30", "skip")
THEOREMS = ("blr16_correct", "blr30_correct", "skip_correct", "distinguishes_skip",
            "Boundary.ordinary", "Boundary.wrapped")
ALLOWED = {"propext", "Quot.sound"}


def prepare(root, project):
    # Hash what we actually copy. Ignore the checkout's build scripts and caches.
    digest = sha256()
    (project / "A64").mkdir()
    for module in SOURCES:
        name = module + ".lean"
        data = (root / "arm64-model" / name).read_bytes()
        digest.update(f"{sha256(data).hexdigest()}  {name}\n".encode())
        (project / name).write_bytes(data)
    if digest.hexdigest() != MODEL:
        raise ValueError("unexpected Foundation model sources")
    for name in ("Indirect.lean", "Boundary.lean"):
        (project / name).write_bytes((HERE / name).read_bytes())
    (project / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n")
    (project / "lakefile.toml").write_text("""name = "blr-check"
leanOptions = { autoImplicit = false }

[[lean_lib]]
name = "A64"

[[lean_lib]]
name = "Indirect"
leanOptions = { warningAsError = true }

[[lean_lib]]
name = "Boundary"
leanOptions = { warningAsError = true }
""")


def literals(name, words):
    if name not in IMAGES or len(words) != 9 or any(
            type(w) is not int or not 0 <= w < 2**32 for w in words):
        raise ValueError("expected a known image with nine unsigned 32-bit words")
    return "[" + ", ".join(f"0x{w:08x}" for w in words) + "]"


def bridge(name, words):
    return f"theorem linked_{name} : Indirect.{name} = {literals(name, words)} := by decide\n"


def contract(name, words):
    # Restate the predicted result against the observed image. A weaker
    # replacement for a named theorem must fail even if it uses no axioms.
    steps = 7 if name == "skip" else 9
    result = "s.regs 0 + s.regs 1" if name == "skip" else "s.regs 0 + (s.pc + 16) + s.regs 1"
    ip = "s.pc + 28" if name == "blr16" else "s.regs 16"
    return f"""theorem result_{name} (s : A64.State)
    (h : A64.loaded s.code s.pc {literals(name, words)})
    (space : 16 ≤ s.sp.toNat) (aligned : s.sp.toNat % 16 = 0) :
    ∃ t, A64.run {steps} s = some t ∧ t.regs 0 = {result} ∧ t.regs 16 = {ip} ∧
      (∀ i, i ≠ 0 → i ≠ 16 → t.regs i = s.regs i) ∧ t.pc = s.regs 30 ∧
      t.sp = s.sp ∧ t.flags = s.flags ∧ t.vregs = s.vregs ∧ t.code = s.code ∧
      (∀ a : Nat, a < s.sp.toNat - 16 ∨ s.sp.toNat ≤ a → t.mem a = s.mem a) := by
  rw [← linked_{name}] at h
  obtain ⟨t, run, out⟩ := Indirect.{name}_correct s h space aligned
  exact ⟨t, run, out.x0, out.x16, out.other, out.pc, out.sp, out.flags,
    out.vectors, out.code, out.mem⟩
"""


def audit(report):
    used = set()
    for name in THEOREMS:
        lines = re.findall(rf"^'Indirect\.{re.escape(name)}' depends on axioms: \[([^\]\n]+)\]$",
                           report, re.MULTILINE)
        if len(lines) != 1:
            raise ValueError(f"expected one axiom report for {name}")
        used.update(s.strip() for s in lines[0].split(","))
    if used - ALLOWED:
        raise ValueError(f"unexpected axioms: {sorted(used - ALLOWED)}")
    return sorted(used)


def lake(project, *args, check=True):
    process = subprocess.run(["lake", *args], cwd=project, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=480)
    if check and process.returncode:
        raise ValueError(f"lake {' '.join(args)} failed\n{process.stdout}")
    return process


def verify(project, images):
    version = lake(project, "env", "lean", "--version").stdout
    if "Lean (version 4.33.1," not in version:
        raise ValueError("use Lean 4.33.1")
    lake(project, "build", "Boundary")
    source = "import Boundary\n" + "".join(bridge(k, images[k]) for k in IMAGES)
    source += "".join(contract(k, images[k]) for k in IMAGES)
    source += "".join(f"#print axioms Indirect.{name}\n" for name in THEOREMS)
    (project / "Audit.lean").write_text(source, encoding="utf-8")
    lean = ("env", "lean", "-DwarningAsError=true")
    report = lake(project, *lean, "-o", ".lake/build/lib/lean/Audit.olean", "Audit.lean")
    axioms = audit(report.stdout)
    lake(project, "env", "leanchecker", "--fresh", "Audit")

    # A BL to the next instruction keeps the link but bypasses the callee.
    # Require Lean to reject this exact equality, not just fail to build.
    altered = list(images["blr30"])
    altered[3] = 0x94000001
    (project / "Control.lean").write_text("import Indirect\n" + bridge("blr30", altered))
    result = lake(project, *lean, "Control.lean", check=False)
    if result.returncode != 1 or not re.search(
            r"^Control\.lean:2:\d+: error: Tactic `decide` proved that the proposition",
            result.stdout, re.MULTILINE):
        raise ValueError(f"missing rejection of the substituted BL\n{result.stdout}")
    return axioms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("foundation", type=Path, help="pinned Foundation repository root")
    parser.add_argument("--native", type=int, metavar="N", help="capture N inputs per image on ARM64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="blr-proof-") as tmp:
        project = Path(tmp)
        prepare(args.foundation, project)
        if args.native is None:
            images = {name: probe.expected_words(name) for name in IMAGES}
            native = None
        else:
            native = probe.run(args.native)
            images = {name: tuple(int(w, 16) for w in native["by_function"][name]["words"])
                      for name in IMAGES}
        axioms = verify(project, images)
        print(json.dumps(dict(model_sha256=MODEL, theorems=THEOREMS, axioms=axioms,
                              substituted_bl_rejected=True, native=native), sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(str(exc))
