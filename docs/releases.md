# Mac release checks

## Install and measure

Use the current source for archive checks. The v0.1.0 archive script could overlook an extra status sent with the last incremental reply, as [PrivacyOnion reported](https://github.com/rattle-foundation/rattle/pull/610#pullrequestreview-6512419414). The [regression test](../candidate/test_incremental_replies.py) sends both replies in one write. The wheel and the separate differential runner do not use this reader.

Use a trusted Foundation Mac archive, the accompanying `.sha256`, and an independently recorded SHA-256 digest and 40-character source commit. Run these commands on native Apple silicon with macOS 15+, Xcode Command Line Tools and Python 3.11+. Set `ARCHIVE`, `SHA256` and `COMMIT` first. The test runs downloaded code. The checksum alone cannot identify the publisher.

```sh
python3 -EsB candidate/rattle_macos_archive.py "$ARCHIVE" \
    --commit "$COMMIT" --sha256 "$SHA256" --samples 7 --report current.json
python3 -IB candidate/performance.py previous.json current.json
```

The first command works without previous results. To check the new run against a saved one, add `--baseline previous.json`. Use individual JSON reports for the second command. The compatibility matrix uses result directories instead.

Keep the complete report, including the warmup commands. Both comparisons verify each numbered startup and compile time against its command in order, then check the medians. Warmups must succeed but do not count toward the medians. A mismatch means the report is inconsistent. A consistent report can still contain inaccurate measurements.

The archive verifier checks each file and the build metadata, marks a disposable archive copy as quarantined, extracts with macOS tar and checks the packaged doctor response. It leaves the original download alone. A separate install builds and runs projects with a fresh home and a system-only PATH, handles a bad edit and tests recovery. Browser UI and Gatekeeper approval remain manual checks.

Use a quiet machine with the same OS, power settings and workload. Startup measures `rattle --version`. Compile time includes building the packaged example via `build.sh`. Discard the first run and keep every subsequent raw sample. The comparison recomputes medians and compares every later report against the first. It exits 1 if a median exceeds both a 50% increase and the noise allowance (20 ms startup or 500 ms compilation), or the absolute limit of 1 s or 60 s respectively. Malformed, duplicate or mismatched reports exit 2. Rerun a flagged build before attributing it to a code change.

## Review a new compiler

1. Inspect the trusted download without executing it. The following command checks the supplied digest, file set and declared source revision and lists differences from the previous manifest.

   ```sh
   python3 -IB candidate/inspect_candidate.py "$ARCHIVE" --sha256 "$SHA256" --commit "$COMMIT"
   ```

2. Verify provenance independently. Rebuild the source proof twice and review the model fingerprint, logic digests, call addresses, instructions and executable hashes. Review changes to any fixture or verifier. A changed model or code layout can require new proof work.
3. Add a separate JSON file under [manifests](../candidate/manifests) and its SHA-256 entry in [PINS](../candidate/manifest.py). Keep the previous file. If the code changed, preserve the old replay at its release tag. A manifest alone cannot authorize different proof inputs.
4. Run the Python tests and full candidate check with `--candidate NAME`. Check the negative controls, inspect the reduction, and have another reviewer compare the raw evidence. Never relabel a partial check as a release result.

For an example of a change outside the instruction sections, see [two Mac builds](mac-image-review.md). If a signed file changes, review and pin the whole image even when the code words match. Only the image comments in the generated distance proof can vary by manifest.

The matrix checks the binary digests against a reviewed list in [matrix.py](../candidate/matrix.py). For each profile, concatenate the raw 32-byte SHA-256 values in mode order, then case order within each mode. Hash that byte string with SHA-256. Compare the shorter profile with the first 256 cases of each mode in the expanded run. A new combination needs an independent review before it can appear in the matrix. A report’s own checksum cannot authorize its binaries.

## Independent hardware runs

Use the same archive, source revision, suite commit, program count and native Python on each machine. Keep `report.json` and `differential.json` together in a new folder per run. Run `python3 -IB candidate/matrix.py first second` to compare reports. It rejects inconsistent inputs and deduplicates identical reports. It cannot authenticate hardware or the person submitting a file. Record the tester's public handle with permission when reviewing their evidence. Leave unknown machines untested.

| Chip generation | Local evidence for the pinned archive |
| --- | --- |
| M1 | Untested |
| M2 | Untested |
| M3 | Untested |
| M4 | Untested |
| M5 | Apple M5 Pro, macOS 27.2, [recorded run](../candidate/evidence/report.json) |

Rosetta translation, Linux guests and GitHub-hosted tests of the standalone runner are separate from this table.

## Archive a release of A64 Crosscheck

Before tagging a new version, update the version, date and release link in `CITATION.cff` and remove the previous release’s `doi` and `commit`. Verify the tag and published checksums. When Zenodo archives the tag, compare the deposited source against it. Set `doi` on the main branch to that version’s DOI and `commit` to the full tagged SHA. Leave the tag unchanged.
