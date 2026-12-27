#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check a trusted Mac preview in two clean installs, optionally comparing a hosted run."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tarfile
import tempfile
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import rattle_macos_archive as archive
import verify_target as target
import project_edits

IDENTITY = ("archive_sha256", "commit", "version", "compiler_sha256", "facade_sha256",
            "source_sha256", "files_checked")


def distinct(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate report key")
    return result


def reject_constant(value):
    raise ValueError("invalid JSON number")


def outcomes(run):
    """Project just the ordered command outcomes. Machines and timings may differ."""
    if (type(run["schema"]) is not int or run["schema"] != archive.SCHEMA
            or run["status"] != "passed" or run["phase"] != "complete"
            or run["machine"]["arch"] != "arm64"
            or type(run["files_checked"]) is not int or run["files_checked"] <= 0
            or not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)?", run["version"])
            or not all(re.fullmatch("[a-f0-9]{64}", run[k]) for k in IDENTITY if k.endswith("_sha256"))
            or not isinstance(run["commands"], list) or not run["commands"]):
        raise ValueError("expected a passing Apple silicon install")
    rows = []
    for cmd in run["commands"]:
        name, expected, code = cmd["name"], cmd["expected"], cmd["exit"]
        if (not isinstance(name, str) or not name or type(code) is not int or not 0 <= code <= 255
                or expected != ("error" if code else "success")):
            raise ValueError("invalid command outcome")
        rows.append((name, expected, code))
    return rows


def same_package(left, right):
    return all(type(left[k]) is type(right[k]) and left[k] == right[k] for k in IDENTITY)


def local_machine(machine):
    # Never echo a host name, device ID or free-form system string.
    result = {"arch": "arm64"}
    for key, pattern in (("cpu", r"Apple M[0-9]{1,2}(?: Pro| Max| Ultra)?(?: \(Virtual\))?"),
                         ("macos", r"[0-9]{1,2}(?:\.[0-9]{1,2}){1,2}")):
        value = machine.get(key)
        if isinstance(value, str) and re.fullmatch(pattern, value):
            result[key] = value
    return result


def compare_commands(actual, expected):
    summary = {"matches_reference": actual == expected, "reference_commands": len(expected)}
    if actual != expected:
        index = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                     min(len(actual), len(expected)))
        summary["first_difference"] = index + 1
        same_list = [c[:2] for c in actual] == [c[:2] for c in expected]
        summary["difference"] = "exit_code" if same_list else "command_list"
    return summary


def read_reference(path, checksum, commit):
    raw = path.read_bytes()
    reference = json.loads(raw, object_pairs_hook=distinct, parse_constant=reject_constant)
    expected = outcomes(reference)
    if reference["commit"] != commit or reference["archive_sha256"] != checksum:
        raise ValueError("report names another build")
    return reference, expected, sha256(raw).hexdigest()


def package_identity(path, checksum, commit):
    """Read the verified files without launching any of the packaged tools."""
    with tempfile.TemporaryDirectory() as tmp:
        kit = archive.unpack(path, Path(tmp), checksum)
        return dict(archive.inspect_package(kit, commit), archive_sha256=checksum)


def check(path, checksum, commit, compare=None, *, project=False, expected_version=None):
    result = {"schema": "a64-crosscheck.mac-preview.v1", "status": "error", "phase": "setup"}
    try:
        if sys.platform != "darwin" or platform.machine() != "arm64" or sys.version_info < (3, 11):
            raise ValueError("unsupported host")
        if any(key.startswith("DYLD_") for key in os.environ):
            raise ValueError("remove loader overrides")
        if not re.fullmatch("[a-f0-9]{40}", commit) or not re.fullmatch("[a-f0-9]{64}", checksum):
            raise ValueError("expected full commit and archive SHA-256")
        result.update(archive_sha256=checksum, commit=commit)
        if compare is not None:
            result["phase"] = "reference"
            reference, expected, result["reference_sha256"] = read_reference(compare, checksum, commit)

        # Keep the Foundation installer unchanged. It rechecks the archive digest
        # when it extracts its own clean copy.
        if compare is not None or expected_version is not None:
            result["phase"] = "identity"
            identity = package_identity(path, checksum, commit)
            if expected_version is not None and identity["version"] != expected_version:
                raise ValueError("unexpected release version")
            if compare is not None and not same_package(reference, identity):
                raise ValueError("inconsistent package identity")

        result["phase"] = "install"
        install = {"schema": archive.SCHEMA, "phase": "download", "commands": [], "timings": {}}
        args = argparse.Namespace(archive=path, sha256=checksum, commit=commit, samples=5, baseline=None)
        with tempfile.TemporaryDirectory(prefix="Preview Ω ") as tmp:
            root = Path(tmp).resolve()
            archive.verify(args, root, install)
            actual = outcomes(install)
            result["machine"] = local_machine(install["machine"])
            summary = {"commands": len(actual), "expected_errors": sum(code != 0 for _, _, code in actual)}
            result["install"] = summary
            if compare is not None or expected_version is not None:
                result["phase"] = "comparison"
                if not same_package(identity, install):
                    raise ValueError("installed package changed after inspection")
            if compare is not None:
                summary.update(compare_commands(actual, expected))
            if project:
                result.update(phase="project", project={})
                project_edits.exercise(root / archive.NAME, root / "Edits Ω", result["project"])

        # A new extraction prevents build cache or home state from carrying over.
        result["phase"] = "target"
        checked = target.check(path, checksum, commit)
        result["target"] = checked
        if checked["status"] == "error":
            return result
        if (checked["phase"] != "complete" or checked["status"] not in ("passed", "mismatch")
                or not same_package(install, checked)):
            raise ValueError("inconsistent target run")
        passed = checked["status"] == "passed" and summary.get("matches_reference", True)
        if project:
            passed = passed and not result["project"]["mismatches"]
        result.update(phase="complete", status="passed" if passed else "mismatch")
    except (OSError, ValueError, RuntimeError, TypeError, KeyError, EOFError,
            tarfile.TarError, zlib.error, subprocess.SubprocessError) as exc:
        # Never include a downloaded report, a local path or tool stderr in the public result.
        result["reason"] = type(exc).__name__
        if result["phase"] == "install":
            result["install_phase"] = install["phase"]
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="trusted .tar.gz with its adjacent .sha256 file")
    parser.add_argument("--commit", required=True)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--expected-version", help="require this exact release version before launching the kit")
    parser.add_argument("--compare-install", type=Path, help="five-sample archive report for the same build")
    parser.add_argument("--project-edits", action="store_true",
                        help="also change target-specific modules in a packaged cargo-rattle project")
    args = parser.parse_args(argv)
    report = check(args.archive, args.sha256, args.commit, args.compare_install,
                   project=args.project_edits, expected_version=args.expected_version)
    print(json.dumps(report, indent=2, sort_keys=True))
    return {"passed": 0, "mismatch": 1, "error": 2}[report["status"]]


if __name__ == "__main__":
    sys.exit(main())
