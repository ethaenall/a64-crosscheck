#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Summarize supplied local results. This checks consistency, not who ran the tests."""
from pathlib import Path
from hashlib import sha256
import json
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_candidate as gate
import differential as diff
import manifest

# The first two reviewed archives emitted identical binaries for this corpus.
# Each digest covers the concatenated, raw 32-byte image digests in mode and
# case order. Whitespace and key ordering in reports are immaterial.
ORIGINAL_IMAGES = {
    256: "9bf5fcfc675f7344764fa2ddc6f9355ddfdd4bdf9e2c37513e3b7d6c74117dc1",
    2048: "51966cbeac6655cc9d1c13fc432d4a44308cd8e71a78f7caf6d8f5c85859baa3",
}
IMAGE_PINS = {
    "foundation-f71c807": ORIGINAL_IMAGES,
    "foundation-ci-e8d88ca": ORIGINAL_IMAGES,
    "foundation-ci-d3a2502": {
        256: "2e883703079d894130d2a934c5f9e60044b786d1927472d228e4ea6602516ee9",
        2048: "173910ceabec59f61a460210d7c25c86a2b6e57716cb51b65c50661c9d62b3ba",
    },
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def validate(folder):
    raw = (folder / "report.json").read_bytes()
    result = json.loads(raw)
    require(type(result["schema"]) is int and result["schema"] in (1, 2) and result["mode"] == "all" and result["status"] == "passed"
            and result["phase"] == "complete", "only complete combined runs qualify")
    # Schema 1 refers only to the single archived historical recording.
    legacy = result["schema"] == 1
    name = manifest.DEFAULT if legacy else result["candidate"]
    spec = manifest.read(name)
    if not legacy:
        require(result["manifest_sha256"] == manifest.PINS[name], "manifest digest")
    manifest.check_identity(result, spec)
    require(result["arch"] == "arm64", "different candidate architecture")
    require(re.fullmatch(r"Apple M[1-5](?: Pro| Max| Ultra)?", result["cpu"])
            and re.fullmatch(r"[0-9]+(?:\.[0-9]+){1,2}", result["platform"])
            and int(result["platform"].split(".")[0]) >= 15, "unknown machine")
    proof = result["proof"]
    audits = list(gate.check.THEOREMS)
    if legacy:
        audits = [t for t in audits if t not in ("xor_correct", "and_correct")]
    else:
        extras = proof["bitwise"]
        require(set(extras) == {case[0] for case in gate.bitops.CASES}, "missing bitwise image")
        for case, _, status in gate.bitops.CASES:
            require(type(extras[case]["status"]) is int and extras[case] == dict(sha256=spec[case], status=status, words=13, callee_pc="0x10000c7cc"),
                    "wrong bitwise image")
    require(proof["theorem_sha256"] == spec["theorem_sha256"], "unreviewed theorem")
    require(proof["model"] == spec["model"] == gate.check.MODELS["foundation"] and proof["fresh_replay"] is True
            and proof["lean"] == "4.33.1" and proof["theorem_audits"] == audits
            and proof["lean_negative_controls"] == 3 and proof["native_full_width_calls"] == 103175
            and proof["bit_flips_rejected"] == 1600 and proof["rejected_sources"] == 4,
            "incomplete proof or native checks")
    pin = manifest.distance_source(spec)
    expected = re.findall(r'-- (\w+) Mach-O SHA-256 ([0-9a-f]{64})', pin)
    require(expected == [(image['name'], image['sha256']) for image in proof['images']]
            and len(expected) == len(gate.b.CASES) and proof['direct_link_sha256'] == expected[0][1],
            "wrong executable or missing case")
    for image, (case_name, a, b, compare) in zip(proof['images'], gate.b.CASES, strict=True):
        long_caller = case_name in ("signLt", "signGt")
        require((image["caller_words"], image["callee_pc"]) ==
                ((27, "0x10000c7d8") if long_caller else (24, "0x10000c7cc")), "wrong caller or target")
        require(type(image["status"]) is int and (image['name'], image['a'], image['b'], image['status'], image['callee_words']) ==
                (case_name, str(a), str(b), 42 if abs(a-b) == compare else 1, 26), "wrong case")
    report = result['differential']
    data = (folder / 'differential.json').read_bytes()
    require(sha256(data).hexdigest() == report['results_sha256'], "mismatched differential digest")
    rows = json.loads(data)
    count = report["distinct_programs"]
    require(type(count) is int and count in (diff.ORIGINAL, diff.EXPANDED), "unknown profile")
    cases = list(diff.corpus(count))
    require(all(type(report[k]) is int for k in ("native_runs", "disagreements", "incremental_sessions",
                                                  "edits_per_session", "seed"))
            and report["seed"] == diff.SEED and report["modes"] == list(diff.MODES)
            and report["distinct_programs"] == len(cases) and report["disagreements"] == 0
            and report["native_runs"] == len(rows) == len(cases) * len(diff.MODES)
            and report["incremental_sessions"] == count // diff.BATCH and report["edits_per_session"] == diff.BATCH-1,
            "incomplete differential run")
    for i, mode in enumerate(diff.MODES):
        ctrl = report["injected_controls"][mode]
        require(ctrl == dict(index=9, before=9, after=2, expected=10, observed=201),
                "missing or changed reduction control")
        for c in cases:
            row = rows[len(cases)*i + c.index]
            require(all(type(row[key]) is int for key in ("case", "status", "expected_status"))
                    and row["mode"] == mode and row["case"] == c.index
                    and row["expected_word"] == str(c.reference())
                    and row["status"] == row["expected_status"] == c.expected_exit
                    and row["source_sha256"] == sha256(c.source().encode()).hexdigest()
                    and re.fullmatch('[0-9a-f]{64}', row["binary_sha256"]), "wrong case or result")
    images = sha256(b"".join(bytes.fromhex(row["binary_sha256"]) for row in rows)).hexdigest()
    require(IMAGE_PINS.get(name, {}).get(count) == images, "unreviewed differential results")
    if legacy:
        require(sha256(raw).hexdigest() == "9d9d267f12a73f947ead7023e8bdfec7330290dfe5aa4dff714929f25ad28a16",
                "unknown legacy report")
    return (result['archive_sha256'], result['cpu'], result['platform'],
            result['schema'], len(audits), report["native_runs"], sha256(raw).hexdigest())


def main(folders):
    if not folders:
        raise SystemExit('usage: python3 -IB matrix.py RESULT_DIRECTORY ...')
    runs = sorted({validate(Path(folder)) for folder in folders})
    print('# Candidate checks on Apple silicon\n')
    require(len({r[0] for r in runs}) == 1, 'do not mix archives')
    print('Reports for archive `' + runs[0][0] + '`. Identical reports count once.')
    print('Each row records one supplied report. Verify the tester and hardware separately.\n')
    print('| CPU | macOS | Schema | Theorem audits | Native calls | Build comparisons | Report SHA-256 |')
    print('|---|---|---:|---:|---:|---:|---|')
    for _, cpu, mac, schema, audits, comparisons, stamp in runs:
        print(f'| {cpu} | {mac} | {schema} | {audits} | 103,175 | {comparisons:,} | `{stamp}` |')


if __name__ == '__main__':
    main(sys.argv[1:])
