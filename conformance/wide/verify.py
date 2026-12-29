#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the two Darwin write tails using only hash-pinned model sources."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from image import check_compiler, reference, suffix
from run import VARIANTS, compare_reports, expected_body, inputs, record

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXAMPLES = ("table_107", "wrong_107", "fallback_108", "table_79", "max_input", "witnessed_107")


def model_copy(model, work):
    """Copy only pinned sources, in dependency order. No build scripts or oleans."""
    if (model / "arm64-model").is_dir():
        model /= "arm64-model"
    modules = []
    for row in (HERE / "model.sha256").read_text(encoding="ascii").splitlines():
        digest, name = row.split()
        if not re.fullmatch(r"(?:darwin/)?(?:A64|Darwin)(?:/[A-Za-z]+)*\.lean|lean-toolchain", name):
            raise ValueError(f"unexpected model source: {name}")
        data = (model / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Foundation source mismatch: {name}")
        path = Path(name.removeprefix("darwin/"))
        (work / path).parent.mkdir(exist_ok=True, parents=True)
        (work / path).write_bytes(data)
        if path.suffix == ".lean":
            modules.append(path.with_suffix("").as_posix())
    return modules


def command(work, *args):
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="2")
    return subprocess.run(args, cwd=work, env=env, text=True, timeout=1800,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def run(work, *args):
    result = command(work, *args)
    if result.returncode:
        raise RuntimeError(f"{' '.join(args)} failed\n{result.stdout[-2000:]}")
    return result.stdout


def lean(module):
    return ("lean", "-DwarningAsError=true", "-DautoImplicit=false",
            "-o", module + ".olean", module + ".lean")


def specialize(namespace, data, rows):
    return f"""namespace {namespace}
def measured : List (BitVec 8) := {list(data)}
def reference : List Nat := {list(rows)}
theorem checked : Matches measured reference := by
  unfold Matches
  decide +kernel
theorem measured_return : Returns measured reference :=
  verified_return measured reference checked
#print axioms measured_return
end {namespace}
"""


def render(tails):
    return ("import Bridge\nopen A64Crosscheck.Wide\nset_option maxRecDepth 4096\n\n"
            + specialize("Legacy", tails[1103], reference(1103))
            + specialize("Current", tails[134], reference(134)))


def audit(report, theorems):
    for theorem in theorems:
        found = re.findall(rf"^'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$", report, re.M)
        if len(found) != 1 or set(found[0].split(", ")) - ALLOWED:
            raise ValueError(f"unexpected axiom report for {theorem}: {report[:600]}")


def faults(tail, rows):
    for name, index, mask in (("early", 8, 0x0a), ("high-byte", 179, 1),
                              ("add", 240, 1), ("return", 264, 1)):
        bad = bytearray(tail)
        bad[index] ^= mask
        yield name, bytes(bad), rows
    yield "old-bytes", suffix(1103), rows
    yield "old-table", tail, reference(1103)
    yield "missing-byte", tail[:-1], rows
    yield "extra-byte", tail + b"\0", rows
    yield "missing-row", tail, rows[:-1]
    yield "extra-row", tail, rows + (0,)
    yield "first-row", tail, (1,) + rows[1:]
    yield "last-row", tail, rows[:-1] + (1130,)


def rejected(result, line):
    site = rf"^Fault\.lean:{line}:\d+: error: Tactic `decide` proved that the proposition"
    return (result.returncode == 1 and re.search(site, result.stdout, re.M) is not None
            and result.stdout.rstrip().endswith("is false") and result.stdout.count("error:") == 1)


def controls(work, tail):
    for name, data, rows in faults(tail, reference(134)):
        source = ("import Bridge\nopen A64Crosscheck.Wide\nset_option maxRecDepth 4096\n"
                  + specialize("Fault", data, rows).split("theorem measured_return")[0] + "end Fault\n")
        line = source.splitlines().index("  decide +kernel") + 1
        (work / "Fault.lean").write_text(source, encoding="ascii")
        result = command(work, "lean", "-DautoImplicit=false", "Fault.lean")
        if not rejected(result, line):
            raise ValueError(f"expected false Matches for {name}\n{result.stdout[:900]}")
        print(f"rejected {name}", flush=True)


def measured_tails(compilers):
    tails = {e: suffix(e) for e in (1103, 134)}
    for path in compilers:
        data = path.read_bytes()
        pin = check_compiler(data)
        for word in pin["offsets"]:
            offset = int(word, 16)
            measured = data[offset + 72:offset + 340]
            if measured != tails[pin["eftype"]]:
                raise ValueError("inconsistent linked bytes")
            tails[pin["eftype"]] = measured
        print(f"matched both write sites in {pin['compiler']}", flush=True)
    return tails


def model_report(lines, values):
    """Read exactly one ordered model response per requested input and image."""
    lines = iter(lines)
    observations = []
    for eftype in (1103, 134):
        for alignment in (0, 4):
            for variant in VARIANTS:
                header = next(lines, "").split()
                if header[:4] != ["image", str(eftype), str(alignment), variant]:
                    raise ValueError(f"expected model image {eftype} {alignment} {variant}")
                body = bytes(map(int, header[4:]))
                if body != expected_body(eftype, variant):
                    raise ValueError(f"unexpected model bytes for {eftype} {variant}")
                data = bytearray()
                for x in values:
                    row = next(lines, "").split()
                    if len(row) != 5 or row[0] != str(x):
                        raise ValueError(f"missing model observation for {x}")
                    steps, x0, flags, x9 = map(int, row[1:])
                    lookup = x < 107 or (x == 107 and variant != "early")
                    if steps != (9 if lookup else 4):
                        raise ValueError(f"unexpected step count at {x}")
                    data.extend(struct.pack("<3Q", x0, flags, x9))
                observations.append(record(eftype, alignment, variant, values, body, data))
    if next(lines, None) is not None:
        raise ValueError("extra model output")
    return observations


def verify(work, args):
    tails = measured_tails(args.compiler)
    modules = model_copy(args.foundation, work)
    version = run(work, "lean", "--version").strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(f"expected Lean 4.33.1, got {version}")
    print(version, flush=True)
    for module in modules:
        run(work, *lean(module))
    print(f"built {len(modules)} pinned model modules", flush=True)
    for name in ("Bridge.lean", "Boundary.lean"):
        shutil.copyfile(HERE / name, work / name)
    (work / "Verification.lean").write_text(render(tails), encoding="ascii")
    run(work, *lean("Bridge"))
    audit(run(work, *lean("Verification")), ("Legacy.measured_return", "Current.measured_return"))
    audit(run(work, *lean("Boundary")), EXAMPLES)
    for module in ("Bridge", "Verification", "Boundary"):
        replay = run(work, "leanchecker", "-v", module)
        if f"replaying {module}" not in replay.splitlines():
            raise ValueError(f"missing kernel replay for {module}")
    print("replayed both tails, five executions and the concrete frame witness", flush=True)
    if args.hardware:
        shutil.copyfile(HERE / "Replay.lean", work / "Replay.lean")
        output = run(work, "lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true",
                     "--run", "Replay.lean")
        observations = model_report(output.splitlines(), inputs())
        compare_reports(observations, args.hardware)
        print(f"matched {sum(r['cases'] for r in observations)} model and hardware cases", flush=True)
    if args.controls:
        controls(work, tails[134])
    if args.fresh:
        run(work, "leanchecker", "--fresh", "Boundary")
        print("replayed all imported dependencies from scratch", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--foundation", type=Path, required=True)
    parser.add_argument("--compiler", type=Path, action="append", default=[])
    parser.add_argument("--hardware", type=Path, help="compare a native report to the executable Lean model")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp).resolve(), args)


if __name__ == "__main__":
    main()
