#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare validated recordings by linked words, X0, X1 and NZCV."""
import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from a64check.corpus import replay


def cases(path, images):
    batch = replay(path)
    unique = set()
    total = 0
    for program in batch.programs:
        index = images.setdefault(tuple(program.words), len(images))
        for trial in program.trials:
            total += 1
            unique.add((index, *trial.args[:3]))
    return total, unique


def compare(paths, baseline):
    images = {}
    seen = set()
    total = 0
    for path in paths:
        count, rows = cases(path, images)
        total += count
        seen.update(rows)
    result = dict(cases=total, distinct_images=len(images), distinct_cases=len(seen),
                  repeats=total - len(seen))
    if baseline is not None:
        _, earlier = cases(baseline, images)
        result.update(shared_with_baseline=len(seen & earlier),
                      outside_baseline=len(seen - earlier))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("recordings", type=Path, nargs="+")
    parser.add_argument("--baseline", type=Path)
    options = parser.parse_args()
    try:
        print(json.dumps(compare(options.recordings, options.baseline), indent=2))
    except (OSError, ValueError) as error:
        parser.error(str(error))
