# SPDX-License-Identifier: Apache-2.0
"""Compare linked ARM64 integer functions against a reference and local Lean models."""
from __future__ import annotations

import argparse
import json
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

from . import __version__, corpus, models, reduce

SAMPLE = Path(__file__).with_name("sample.json")


def parse(argv):
    parser = argparse.ArgumentParser(prog="a64check", description=__doc__)
    parser.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    actions = parser.add_subparsers(dest="command", required=True)
    native = actions.add_parser("run", help="assemble and observe functions on this ARM64 host",
                                description="Run up to 131,072 cases (functions times inputs) on this ARM64 host.")
    native.add_argument("--profile", choices=("mixed", "calls"), default="mixed",
                        help="mixed branches and calls, or Foundation PR 293's original workload")
    native.add_argument("--foundation-oracle", type=Path, metavar="EXE",
                        help="also check the live calls profile with a trusted a64-functions binary")
    native.add_argument("--seed", type=int, default=23, help="0 to 4294967295 (default 23)")
    native.add_argument("--functions", type=int, default=64, help="1 to 512 (default 64)")
    native.add_argument("--inputs", type=int, default=64, help="1 to 4,096 cases per function (default 64)")
    native.add_argument("--record", type=Path, help="write a new address-free recording after success")
    replay = actions.add_parser("replay", help="check a saved run without executing its instructions")
    replay.add_argument("recording", nargs="?", type=Path, default=SAMPLE,
                        help="saved run (default: the included 1,024-case recording)")
    shrink = actions.add_parser("reduce", help="isolate a replay mismatch and shrink its program")
    shrink.add_argument("recording", nargs="?", type=Path, default=SAMPLE)
    shrink.add_argument("--model", required=True, type=Path, help="trusted Rattle checkout or arm64-model")
    shrink.add_argument("--function", type=int, help="select one original function (1-based)")
    shrink.add_argument("--input", type=int, help="select one input of that function (1-based)")
    shrink.add_argument("--json", action="store_true", help="include the exact Lean reader input in JSON")
    for cmd in (native, replay):
        cmd.add_argument("--model", action="append", type=Path, default=[], metavar="PATH",
                         help="trusted local Rattle checkout or arm64-model folder, repeatable")
        cmd.add_argument("--json", action="store_true", help="emit a machine-readable report")
    return parser.parse_args(argv)


def reduce_recording(args):
    batch = corpus.replay(args.recording)
    reduce.check_selection(batch, args.function, args.input)
    root = args.model
    folder = root / "arm64-model" if (root / "arm64-model").is_dir() else root
    fingerprint = models.fingerprint(folder)
    with tempfile.TemporaryDirectory(prefix="a64check-reduce-") as tmp:
        binary = models.build(folder, Path(tmp))
        report = reduce.minimize(binary, batch, args.function, args.input)
    if fingerprint != models.fingerprint(folder):
        raise ValueError("model source files changed during the run")
    report.update(mode="reduce", version=__version__, source_sha256=fingerprint,
                  corpus_sha256=batch.summary()["corpus_sha256"])
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        before, after = report["original"], report["reduced"]
        print(f"Model mismatch in {report['field']} at function {report['function']}, input {report['input']}")
        print(f"{before['words']} -> {after['words']} words, "
              f"expected {after['expected']}, got {after['actual']} after reduction")
        print(report["reader_input"], end="")
    return 0


def execute(args):
    live = args.command == "run"
    if live:
        plan = corpus.Plan(args.seed, args.functions, args.inputs, args.profile)
        if args.foundation_oracle and plan.profile != "calls":
            raise ValueError("--foundation-oracle requires --profile calls")
        if args.record and args.record.exists():
            raise ValueError(f"refusing to overwrite {args.record}")
        batch = corpus.collect(plan, hardware=True)
    else:
        batch = corpus.replay(args.recording)
    report = batch.summary()
    report["version"] = __version__
    report["inputs"] = batch.plan.inputs
    report["mode"] = "native" if live else "replay"
    if live:
        if args.foundation_oracle:
            models.check_foundation(args.foundation_oracle.resolve(), batch)
            report["foundation_oracle"] = "passed"
        report["host"] = f"{platform.system()} {platform.machine()}"
    report["models"] = []
    checked = set()
    for root in args.model:
        folder = root / "arm64-model" if (root / "arm64-model").is_dir() else root
        name = folder.resolve().parent.name
        try:
            fingerprint = models.fingerprint(folder)
            core = models.fingerprint(folder, core_only=True)
            if core in checked:
                raise ValueError("duplicate A64 model sources")
            with tempfile.TemporaryDirectory(prefix="a64check-model-") as tmp:
                binary = models.build(folder, Path(tmp))
                models.check(binary, batch)
            if fingerprint != models.fingerprint(folder):
                raise ValueError("model source files changed during the run")
        except (ValueError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
            raise RuntimeError(f"model {name} failed. {exc}") from exc
        report["models"].append({"name": name, "source_sha256": fingerprint})
        checked.add(core)
    if live and args.record:
        with args.record.open("xb") as out:
            out.write(batch.portable())
    return report


def main(argv=None):
    args = parse(sys.argv[1:] if argv is None else argv)
    try:
        if args.command == "reduce":
            return reduce_recording(args)
        report = execute(args)
    except (ValueError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"a64check failed. {exc}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(report, indent=2))
        return 0
    print("PASS   " + ("live ARM64 vs Python" if report["mode"] == "native"
                     else "recording vs Python (no native execution)"))
    print(f"{report['functions']:,} functions, {report['cases']:,} cases, "
          f"depth {report['max_depth']}, seed {report['seed']}, {report['profile']}")
    if report.get("foundation_oracle"):
        print("PASS   Foundation a64-functions")
    if report["models"]:
        for item in report["models"]:
            # Some CI terminals use ASCII. Escape only the characters
            # the output stream cannot represent.
            encoding = getattr(sys.stdout, "encoding", None) or "utf-8"
            name = item["name"].encode(encoding, "backslashreplace").decode(encoding)
            print(f"PASS   {name}  {item['source_sha256'][:12]}  "
                  f"{report['steps_per_model']:,} model steps")
    elif not report.get("foundation_oracle"):
        print("No Lean model requested. Use --model PATH to include one.")
    print(f"Corpus SHA-256  {report['corpus_sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
