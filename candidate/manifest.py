# SPDX-License-Identifier: Apache-2.0
"""Review the manifest diff and the proof inputs before adding a new pin."""
from hashlib import sha256
import json
from pathlib import Path
import re

DEFAULT = "foundation-f71c807"
PINS = {
    "foundation-ci-e8d88ca": "3696a924c8079b7837ca96e887d3a3d9fde0d3bdbede58f92e0682e661822e53",
    DEFAULT: "2608fd2c3f31d4d4bca376938565f63f51a96f4480c095216a8ed5b6c166406a",
}


def read(name=DEFAULT):
    # Accept a reviewed name only. The allowlist supplies the digest.
    if name not in PINS:
        raise ValueError("unknown candidate")
    raw = (Path(__file__).resolve().parent / "manifests" / (name + ".json")).read_bytes()
    if sha256(raw).hexdigest() != PINS[name]:
        raise ValueError("manifest changed since review")
    return parse(raw)


def parse(raw):
    data = json.loads(raw)
    hashes = {"archive_sha256", "compiler_sha256", "facade_sha256", "logic_sha256",
              "theorem_sha256", "source_sha256", "model", "xor_words", "and_words"}
    if not isinstance(data, dict) or set(data) != hashes | {"commit", "version", "files_checked", "libraries"}:
        raise ValueError("incomplete or unexpected manifest keys")
    for key in hashes | {"commit"}:
        pattern = "[a-f0-9]{40}" if key == "commit" else "[a-f0-9]{64}"
        if not isinstance(data[key], str) or not re.fullmatch(pattern, data[key]):
            raise ValueError("invalid digest for " + key)
    for key in ("files_checked", "libraries"):
        if type(data[key]) is not int or data[key] <= 0:
            raise ValueError("invalid count for " + key)
    if not isinstance(data["version"], str) or not re.fullmatch(r"\d+\.\d+\.\d+(-[\w.-]+)?", data["version"]):
        raise ValueError("invalid version")
    return data


def check_identity(report, spec):
    for k in ("commit", "archive_sha256", "compiler_sha256", "facade_sha256", "files_checked", "version", "source_sha256"):
        if report.get(k) != spec[k]:
            raise ValueError("different candidate: " + k)
