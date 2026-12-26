#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare ordered, compatible Mac release reports with the first one as baseline."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import statistics
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rattle_macos_archive as archive


def summarize(paths):
    if len(paths) < 2:
        raise ValueError("provide a baseline followed by one or more reports")
    runs, seen = [], set()
    for path in paths:
        raw = path.read_bytes()
        report = json.loads(raw)
        stamp = sha256(raw).hexdigest()
        canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
        if canonical in seen:
            raise ValueError("duplicate report")
        seen.add(canonical)
        if (type(report["schema"]) is not int or report["schema"] != 1
                or not isinstance(report["version"], str)
                or not re.fullmatch(r"\d+\.\d+\.\d+(-[\w.-]+)?", report["version"])
                or report["status"] != "passed" or report["phase"] != "complete"
                or report["machine"]["arch"] != "arm64"
                or not re.fullmatch(r"Apple M[0-9]+(?: Pro| Max| Ultra)?", report["machine"]["cpu"])
                or not re.fullmatch(r"[0-9]+(?:\.[0-9]+){1,2}", report["machine"]["macos"])
                or not re.fullmatch("[a-f0-9]{40}", report["commit"])
                or not all(re.fullmatch("[a-f0-9]{64}", report[k])
                           for k in ("source_sha256", "compiler_sha256", "archive_sha256"))):
            raise ValueError("expected a complete Apple silicon archive report")
        if not runs:
            baseline = deepcopy(report)
        if report["machine"] != baseline["machine"] or report["source_sha256"] != baseline["source_sha256"]:
            raise ValueError("hardware, macOS version and example must match")
        row = dict(report_sha256=stamp, version=report["version"], commit=report["commit"],
                   archive_sha256=report["archive_sha256"], compiler_sha256=report["compiler_sha256"])
        for metric, (ceiling, noise) in archive.BUDGETS.items():
            values = report["timings"][metric]["samples_ms"]
            if (not isinstance(values, list) or len(values) not in range(3, 12, 2)
                    or any(type(x) not in (int, float) or not 0 < x <= 120000 for x in values)):
                raise ValueError("invalid samples for " + metric)
            median = statistics.median(values)
            if type(report["timings"][metric]["median_ms"]) not in (float, int) or median != report["timings"][metric]["median_ms"]:
                raise ValueError("incorrect median")
            origin = baseline["timings"][metric]["median_ms"]
            limit = round(min(ceiling, max(1.5 * origin, origin + noise)), 3)
            row[metric] = dict(median_ms=median, delta_pct=round(100 * (median / origin - 1), 2),
                               limit_ms=limit, regression=median > limit)
        runs.append(row)
    failed = any(r[key]["regression"] for r in runs for key in archive.BUDGETS)
    return dict(machine=baseline["machine"], runs=runs, regression=failed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", nargs="+", type=Path)
    try:
        result = summarize(parser.parse_args().reports)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))
    sys.exit(int(result["regression"]))
