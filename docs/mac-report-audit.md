# Audit a Foundation Mac archive report offline

The [Foundation Mac CI job](https://github.com/rattle-foundation/rattle/blob/15f7075c05b58453bdd84841e2fa2090e03eeeb8/.github/workflows/rattle-macos-ci.yml#L280-L311) uploads `rattle-macos-archive-report` even if verification fails. To check a saved report, run either command from the repository root with Python 3.11 or newer on macOS or Linux. No compiler, network access or extraction is needed.

```sh
python3 -IB candidate/audit_reports.py mac-report.json
python3 -IB candidate/audit_reports.py reports/*.zip
```

Supply regular files up to 64 KiB each. The audit refuses symlinks. Use the original Actions ZIP containing just `mac-report.json`, stored or deflated, up to 64 KiB uncompressed. The ZIP member must start at byte zero and have no extra fields in the central directory. To check a compiler tarball, see the [archive guide](hosted-archive.md).

## Check a specific run

For a single input you can supply any of these independent checks. Use values from trusted build records.

```sh
python3 -IB candidate/audit_reports.py rattle-macos-archive-report.zip \
  --artifact-sha256 "$zip_digest" --commit "$build_commit" --archive-sha256 "$tarball_digest"
```

* `--artifact-sha256` hashes the supplied bytes. It accepts a lowercase hex digest with or without GitHub's `sha256:` prefix. An extracted JSON file has a different digest from its ZIP.
* `--commit` matches the full source commit recorded in the report. PR builds can use a test merge instead of the branch head.
* `--archive-sha256` compares the recorded compiler tarball digest with the supplied lowercase hex value.

## What a pass means

The audit accepts the five-sample schema 1 reports from Foundation #610's CI configuration. It requires a completed pass, package identifiers, Apple silicon on macOS 15, Python 3.13, developer tools and the simulated quarantine checks. The version (`0.1.0-ci`) and [hello.rt](https://github.com/rattle-foundation/rattle/blob/15f7075c05b58453bdd84841e2fa2090e03eeeb8/.github/release/rattle-macos/examples/hello.rt) digest must match the [reviewed example](../candidate/manifests/foundation-ci-e8d88ca.json). Other workflows, extra fields, baselines and different sample counts are outside this profile.

All 72 commands must appear once in order. `browser-doctor` and `cargo-run-invalid` must exit 101, `cargo-prove` must exit 1 and the other 69 must exit 0. The audit rejects durations above the configured timeouts of 15 seconds for startup, 45 seconds for `browser-doctor`, 120 seconds for other commands and 20 minutes for the job.

Each reported sample must equal the corresponding command duration. The audit recomputes both medians from the measured commands, excluding warm-ups and helper commands, and checks the [verifier's limits](../candidate/rattle_macos_archive.py) of 1 second for startup and 60 seconds for compilation. Repeating a compiler archive fails the batch. Different archives can share a source commit.

On success the command prints JSON with report, distinct commit, command and expected error counts. `median_of_medians_ms` summarizes startup and compile times across the reports. It is `null` when the CPU label, macOS version or Python version differs. On failure the command exits nonzero and identifies the first failing input by position. It prints no partial totals.

This checks the declared report for internal consistency. Use a trusted artifact digest to check the entire file, including any trailing bytes. Reports omit command output, so they cannot confirm the diagnostic text. A consistent report alone cannot establish provenance, hardware, independent execution, benchmark performance or a successful workflow.
