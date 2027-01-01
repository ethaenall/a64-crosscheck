#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Audit Foundation Mac CI report JSON or Actions ZIPs offline, without running the compiler."""
import argparse
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import stat
import statistics
import struct
import sys
import warnings
import zipfile
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import manifest
import rattle_macos_archive as archive

MAX_BYTES = 64 * 1024
ERRORS = {"browser-doctor": 101, "cargo-run-invalid": 101, "cargo-prove": 1}
# Foundation #610's default CI invocation. Never learn the checklist from a supplied report.
COMMANDS = (
    "developer-tools browser-mark browser-read-mark browser-unpack browser-checksums "
    "browser-mark-rattle browser-mark-libantt_facade.dylib browser-doctor cpu "
    "compiler-deployment compiler-signature facade-signature facade-deployment facade-arch linkage "
    "startup-warmup startup-1 startup-2 startup-3 startup-4 startup-5"
).split()
for sample in ("warmup", 1, 2, 3, 4, 5):
    COMMANDS.extend(f"compile-{sample}{suffix}" for suffix in ("", "-deployment", "-signature", "-run"))
COMMANDS.extend("""
    cargo-new cargo-build cargo-debug-deployment cargo-debug-signature cargo-run cargo-run-invalid
    cargo-check cargo-recover cargo-release cargo-release-deployment cargo-release-signature
    cargo-release-run cargo-prove incremental incremental-cold-deployment incremental-cold-signature
    incremental-cold incremental-edit-deployment incremental-edit-signature incremental-edit
    incremental-recover-deployment incremental-recover-signature incremental-recover
    optimized optimized-deployment optimized-signature optimized-run
""".split())


class InvalidReport(ValueError):
    """Only messages built from trusted labels may reach the terminal."""


def require(condition, message):
    if not condition:
        raise InvalidReport(message)


def fields(obj, names):
    require(isinstance(obj, dict) and obj.keys() == set(names.split()), "unexpected or missing fields")


def read_report(path, artifact_sha256=None):
    # The ZIP digest covers the supplied bytes, not the compiler archive described inside.
    flags = os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW
    with os.fdopen(os.open(path, flags), "rb") as stream:
        require(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), "expected a regular file")
        raw = stream.read(MAX_BYTES + 1)
    require(0 < len(raw) <= MAX_BYTES, "expected 1 to 65536 bytes")
    if artifact_sha256 is not None:
        require(sha256(raw).hexdigest() == artifact_sha256.removeprefix("sha256:"),
                "artifact SHA-256 mismatch")
    if raw.startswith(b"PK"):
        # A malformed Unicode path extra field can make zipfile warn on stderr.
        with warnings.catch_warnings():
            warnings.simplefilter("error")
            raw = read_member(raw)
    return archive.parse_report(raw.decode("utf-8"))


def read_member(raw):
    with zipfile.ZipFile(io.BytesIO(raw)) as bundle:
        entries = bundle.infolist()
        require(len(entries) == 1 and entries[0].orig_filename == entries[0].filename == "mac-report.json",
                "expected only mac-report.json in the ZIP")
        entry = entries[0]
        # Python versions disagree on Unicode path overrides. Actions uses no extra fields.
        require(not entry.extra and entry.header_offset == 0
                and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                and (entry.compress_type != zipfile.ZIP_STORED or entry.compress_size == entry.file_size)
                and not entry.flag_bits & 1 and 0 < entry.file_size <= MAX_BYTES
                and stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG),
                "unsupported ZIP member")
        with bundle.open(entry) as member:
            raw = member.read(MAX_BYTES + 1)
        require(len(raw) == entry.file_size, "incomplete ZIP member")
    return raw


def deadline_ms(name):
    if name.startswith("startup-"):
        return 15000
    if name == "browser-doctor":
        return 45000
    return 120000


def check(report):
    require(type(report.get("schema")) is int and report["schema"] == archive.SCHEMA
            and report.get("status") == "passed" and report.get("phase") == "complete",
            "expected a complete passing report")
    fields(report, "schema status phase python commands timings archive_sha256 version commit "
                   "files_checked compiler_sha256 facade_sha256 source_sha256 developer_tools browser machine")
    reviewed = manifest.read("foundation-ci-e8d88ca")
    require(report["source_sha256"] == reviewed["source_sha256"], "unexpected hello.rt digest")
    require(report["version"] == reviewed["version"] and re.fullmatch("[0-9a-f]{40}", report["commit"]),
            "expected a Foundation CI version and commit")
    for key in ("archive_sha256", "compiler_sha256", "facade_sha256"):
        require(re.fullmatch("[0-9a-f]{64}", report[key]), "invalid " + key)
    count = report["files_checked"]
    require(type(count) is int and len(archive.REQUIRED) <= count <= 50000, "invalid file count")
    machine = report["machine"]
    fields(machine, "arch cpu macos")
    require(machine["arch"] == "arm64"
            and re.fullmatch(r"Apple M[0-9]+(?: Pro| Max| Ultra)?(?: \(Virtual\))?", machine["cpu"])
            and re.fullmatch(r"15\.[0-9]+(?:\.[0-9]+)?", machine["macos"])
            and re.fullmatch(r"3\.13\.[0-9]+", report["python"])
            and report["developer_tools"] == "clang found by xcrun", "invalid Mac prerequisites")
    browser = report["browser"]
    fields(browser, "quarantine compiler_and_facade_marked doctor_refused")
    require(browser["quarantine"] == "simulated" and browser["compiler_and_facade_marked"] is True
            and browser["doctor_refused"] is True, "missing quarantine check")

    rows = report["commands"]
    require(isinstance(rows, list), "expected a command list")
    total_ms = 0
    for i, (row, name) in enumerate(zip(rows, COMMANDS), 1):
        fields(row, "name expected exit ms")
        require(row["name"] == name, f"command {i} must be {name}")
        code = ERRORS.get(name, 0)
        require(type(row["exit"]) is int and row["exit"] == code
                and row["expected"] == ("error" if code else "success"), f"{name} must exit {code}")
        ms = row["ms"]
        require(type(ms) in (int, float) and 0 < ms <= deadline_ms(name) and round(ms, 3) == ms,
                "invalid duration for " + name)
        total_ms += ms
    require(len(rows) == len(COMMANDS), f"expected {len(COMMANDS)} commands")
    require(total_ms <= 20 * 60 * 1000, "commands exceed the CI job timeout")

    # The verifier already checks both medians and reconciles each sample with its command.
    try:
        archive.check_timings(report)
    except ValueError:
        raise InvalidReport("inconsistent timing samples or medians") from None
    timings = report["timings"]
    require(timings.keys() == archive.BUDGETS.keys(), "expected startup and compile timings")
    medians = {}
    for name, (limit, _) in archive.BUDGETS.items():
        summary = timings[name]
        fields(summary, "samples_ms median_ms limit_ms")
        require(summary["limit_ms"] == limit and summary["median_ms"] <= limit,
                name + " failed the CI budget check")
        medians[name] = summary["median_ms"]
    return medians


def audit(paths, *, commit=None, archive_sha256=None, artifact_sha256=None):
    require(paths, "supply at least one report")
    if any(pin is not None for pin in (commit, archive_sha256, artifact_sha256)):
        require(len(paths) == 1, "supply one report when matching an identity")
    archives, commits, platforms = set(), set(), set()
    medians = []
    for index, path in enumerate(paths, 1):
        try:
            doc = read_report(path, artifact_sha256)
            medians.append(check(doc))
            if commit is not None:
                require(doc["commit"] == commit, "source commit mismatch")
            if archive_sha256 is not None:
                require(doc["archive_sha256"] == archive_sha256, "compiler archive SHA-256 mismatch")
            require(doc["archive_sha256"] not in archives, "duplicate compiler archive")
            archives.add(doc["archive_sha256"])
            commits.add(doc["commit"])
            platforms.add((doc["machine"]["cpu"], doc["machine"]["macos"], doc["python"]))
        except InvalidReport as error:
            raise InvalidReport(f"report {index}: {error}") from None
        except (OSError, ValueError, KeyError, TypeError, RecursionError, zipfile.BadZipFile,
                NotImplementedError, zlib.error, EOFError, struct.error, OverflowError, UserWarning):
            raise InvalidReport(f"report {index}: cannot read a valid Mac report") from None
    # Avoid pooling dissimilar CPU, OS or Python versions.
    pooled = None
    if len(platforms) == 1:
        pooled = {key: statistics.median(row[key] for row in medians) for key in archive.BUDGETS}
    return dict(reports=len(paths), distinct_commits=len(commits), commands=len(paths) * len(COMMANDS),
                expected_errors=len(paths) * len(ERRORS), median_of_medians_ms=pooled)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path, metavar="REPORT")
    parser.add_argument("--commit", help="expected full source commit SHA")
    parser.add_argument("--archive-sha256", help="expected compiler tarball digest recorded in the report")
    parser.add_argument("--artifact-sha256", help="trusted SHA-256 of the supplied ZIP or JSON bytes")
    args = parser.parse_args()
    try:
        print(json.dumps(audit(**vars(args)), sort_keys=True, allow_nan=False))
    except InvalidReport as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
