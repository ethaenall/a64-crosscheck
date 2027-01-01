#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Inspect a new trusted download without running it or adding it to the allowlist."""
import argparse
import json
from pathlib import Path
import re
import sys
import tarfile
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import manifest
import verify_preview as preview


class ReleaseError(ValueError):
    """A release check failed. Messages here contain no paths or report data."""


def inspect(path, checksum, commit, previous, *, expected_version=None, hosted_report=None):
    if not re.fullmatch("[a-f0-9]{40}", commit):
        raise ReleaseError("expected a full Foundation commit")
    if hosted_report is not None and expected_version is None:
        raise ReleaseError("--hosted-report requires --expected-version")
    old = manifest.read(previous)
    observed = preview.package_identity(path, checksum, commit)
    result = {"status": "needs-review", "compared_with": previous, "observed": observed,
              "changed": sorted(k for k, v in observed.items() if old[k] != v),
              "requires_independent_review": sorted(set(old) - set(observed))}
    if expected_version is not None:
        if observed["version"] != expected_version:
            raise ReleaseError("archive version differs from the expected version")
        result["expected_version"] = observed["version"]
    if hosted_report is not None:
        try:
            reference, commands, digest = preview.read_reference(hosted_report, checksum, commit)
        except (KeyError, TypeError, ValueError, RecursionError) as exc:
            raise ReleaseError("invalid hosted report or different build") from exc
        if not preview.same_package(observed, reference):
            raise ReleaseError("hosted report describes a different package")
        result["hosted_report"] = {"sha256": digest, "commands": len(commands)}
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--previous", choices=sorted(manifest.PINS), default=manifest.DEFAULT)
    parser.add_argument("--expected-version", help="exact VERSION announced for the build")
    parser.add_argument("--hosted-report", type=Path, help="check mac-report.json against the expected build")
    args = parser.parse_args(argv)
    try:
        result = inspect(args.archive, args.sha256, args.commit, args.previous,
                         expected_version=args.expected_version, hosted_report=args.hosted_report)
    except ReleaseError as exc:
        parser.error(str(exc))
    except (OSError, ValueError, EOFError, RecursionError, tarfile.TarError, zlib.error):
        parser.error("could not read or verify the supplied files")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
