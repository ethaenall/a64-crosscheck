# Mac release checks

## Check a release before running it

Use Python 3.11 or newer on macOS or Linux. Set `COMMIT` to the announced 40-character Foundation commit and `VERSION` to the exact version string from the announcement. Set `ARCHIVE` to the local tarball and `SHA256` to its independently checked digest. Get `mac-report.json` from the same build’s hosted install job. Verify both downloads’ origin separately.

```sh
python3 -IB candidate/inspect_candidate.py "$ARCHIVE" \
    --sha256 "$SHA256" --commit "$COMMIT" --expected-version "$VERSION" \
    --hosted-report mac-report.json
```

This offline check unpacks into a temporary directory without running the download. It rejects a CI build labeled `0.1.0-ci` when you request `0.1.0`, even if the hosted report agrees with the archive. The report must describe a completed, passing Apple silicon install and match the version, commit, archive digest, compiler, library, example source and file count. The output records the report’s SHA-256 and command count. It keeps the status `needs-review` because provenance, proofs and local execution still need separate checks.

Omit `--hosted-report` to check the announced version against the archive alone. Without either option, inspection still compares the download to a previous manifest. The [preview command](#recheck-a-mac-preview) also accepts `--expected-version "$VERSION"` and checks the version and, with `--compare-install`, the full package identity before running packaged tools.

## Compare two Mac builds

Use Python 3.11 or newer on macOS or Linux. Obtain the two archives and their SHA-256 digests from separate build records. Set `A` and `B` to distinct regular files and pass the digests in the same order. Use the same announced commit and version for both.

```sh
python3 -IB candidate/compare_archives.py "$A" "$B" \
    --sha256 "$SHA_A" "$SHA_B" --commit "$COMMIT" --expected-version "$VERSION"
```

The command checks both packages offline. It never runs their contents. For this command, exit 0 means the archives match byte for byte. Exit 2 means the inputs failed validation, including two names for the same file. On exit 1, read `difference` in the JSON output.

| Value | What changed |
|---|---|
| `files` | File names or contents. The count includes `SHA256SUMS` itself. |
| `tar` | The extracted files match, but the uncompressed streams differ. Check order, metadata and padding. |
| `gzip` | The uncompressed streams match. Check compression settings, headers and trailing bytes. |

Keep the two build records with the result. Identical downloads alone cannot establish that the compiler was built twice or that either archive came from the release builder.

### Compare two install reports offline

When each run also produced a `mac-report.json`, pass both reports and their recorded SHA-256 digests in archive order.

```sh
python3 -IB candidate/compare_archives.py "$A" "$B" \
    --sha256 "$SHA_A" "$SHA_B" --commit "$COMMIT" --expected-version "$VERSION" \
    --hosted-reports "$REPORT_A" "$REPORT_B" --report-sha256 "$REPORT_SHA_A" "$REPORT_SHA_B"
```

Each report must describe a completed, passing ARM64 install of its package. The reader checks the archive, compiler, library and sample source hashes, file count, commit and version. Use distinct regular report files up to 1 MiB each, with unique command names. Invalid inputs exit 2.

Exit 0 now also requires the command names, expected outcomes and exit codes to match in order. If only the commands differ, the tool exits 1 with `difference: "commands"`. If the archives differ too, the archive difference takes priority. In both cases, `install.first_difference` gives the first differing command, counting from 1. The output omits command names, machine details, paths and timings.

Two identical lists can both be incomplete. Check the reports against the intended test plan and retain the original run links. This comparison cannot establish who ran the commands or whether the compiler selected the right target.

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

## Recheck a Mac preview

Run this on native Apple silicon using the trusted archive, adjacent `.sha256` file and independently checked commit and digest described above. The first install exercises the packaged tools, sample project and error recovery. A second extraction uses a fresh home and build directory for the [target tests](#check-the-mac-target). Both installs must identify the same compiler, libraries and source revision.

```sh
python3 -IB candidate/verify_preview.py "$ARCHIVE" \
    --commit "$COMMIT" --sha256 "$SHA256" \
    --compare-install hosted.json > preview.json
```

Use a successful five-sample report from the same archive and install test suite for `hosted.json`. Omit `--compare-install hosted.json` to run both installs without a reference. The comparison checks the ordered command names, expected successes or errors and exact exit codes. It ignores timings and machine differences. Verify the reference’s origin separately. The report records its digest and the local chip and macOS version when recognized.

| Exit | What to check |
|---|---|
| 0 | All requested checks passed. If supplied, the reference also matched. |
| 1 | Read `target.mismatches`, `install` and, if requested, `project.mismatches` separately. A changed list of checks gives `command_list`. A different exit code on the same list gives `exit_code`. The first difference is numbered from 1. |
| 2 | The run was incomplete. Check `phase`, then `install_phase` or `target.phase` for the failing step. An invalid or unrelated reference also stops the check. |

For example, on [Foundation 15c09945](https://github.com/rattle-foundation/rattle/actions/runs/51959052333) all 72 installation outcomes matched between an M5 Pro and the hosted virtual M1. The combined check still exited 1. The target tests below show why.

### Test edits in a Cargo project

Add `--project-edits` to the preview command to exercise the packaged `cargo-rattle` driver. This runs 21 extra commands after creating a separate project and home. These commands stay out of the hosted install comparison. They use the first extraction, so the second extraction still starts clean.

The program prints a value from a sibling module. Its root file stays unchanged throughout.

| Edit | Expected behavior |
|---|---|
| Start with `pick.rt`, then add `pick.arm64-macos.rt` | Both debug and release switch from 17 to 53. Repeating either run reuses its executable. |
| Replace 53 with 55 while preserving file size and modification time | Both executables print 55. |
| Introduce a type error in the Mac module | `check` and both runs exit 101 and identify the Mac file. Neither run prints stale output. |
| Repair the Mac module and break the generic file | The check succeeds and both runs print 55. |
| Move an unused variable between modules | `check --warnings deny` fails twice for the Mac warning, ignores the inactive generic warning and reports it once the Mac file is removed. |
| Repair the remaining file | The warning check succeeds and both runs print 17 again. |

The verifier checks the driver’s forwarded text and independently launches each successful build. It checks the executable’s architecture, deployment target, signature, raw stdout, stderr and exit status. The driver’s text comparison normalizes line endings. The executable’s byte comparison does not.

Read `project.mismatches` for failed cases and `project.cases` for exit codes, output comparisons and diagnostic categories. For an incomplete project run, check `project.step`. The verifier only exposes known fixture values and diagnostic labels. A changed diagnostic format can cause a mismatch, so inspect the local reproduction before attributing one to the compiler.

## Check the Mac target

A compiler can emit an ARM64 Mach-O file while choosing a Linux branch in the source. Run this separate check on a **trusted** Foundation archive with the same native Mac prerequisites and independently verified digest and commit as above. It executes the compiler and its outputs in a temporary directory. It needs no Rattle checkout or network access.

```sh
python3 -IB candidate/verify_target.py "$ARCHIVE" \
    --commit "$COMMIT" --sha256 "$SHA256" > target.json
```

Exit 0 means every comparison passed. Exit 1 means a comparison disagreed. Read `mismatches` and the per-mode edit history. Exit 2 means the check could not finish. Look at `phase` and `reason` for an invalid archive, unsupported host, build failure or execution error. The report omits private paths and raw diagnostics.

| Check | Expected on Apple silicon |
|---|---|
| `--print cfg --target arm64-macos` | aarch64, macos, apple, unix family and the unix flag |
| [Conditional code](../candidate/target_cases/selection.rs) | 71 → 71 → 73 → 73 → 71. Change only the Linux branch, then the Mac branch, then undo each edit in order. |
| [Module choice](../candidate/verify_target.py) | 53 → 55 → 55 → 53. Edit the Mac file, edit the generic file, then restore the Mac file. The root source stays untouched. |
| [Packaged standard library](../candidate/target_cases/platform.rt) | Eight platform constants and the raw error number for opening an overlong filename must match [native Rust output](../candidate/target_cases/platform.stdout) byte for byte. |

The two edit sequences run in baseline, optimized and incremental modes. Each incremental sequence keeps one compiler alive and deletes the executable before each rebuild. The package's `build.sh` builds the library example once. These are concrete checks of unproved programs.

On the [Foundation CI build at 15c09945](https://github.com/rattle-foundation/rattle/actions/runs/51959052333), all three modes returned 19 → 61 → 61 → 19 → 19 for conditional code and 17 → 17 → 29 → 29 for modules. The library reported x86-64 Linux, `.so` and error 36. Native Rust reported Apple silicon macOS, `.dylib` and error 63. That build predates [Foundation #717](https://github.com/rattle-foundation/rattle/pull/717).

To check the reference independently on Apple silicon, run `A64_REQUIRE_RUST=1 python3 -IB candidate/test_target_reference.py -v` with native Rust installed. The Mac CI job runs this command. It builds the library fixture and the five conditional variants from scratch. Rattle-specific module selection and the actual archive still require the command above.

### Check recovery after a missing Mac module

Add `--sibling-recovery` to the `verify_target.py` command above to test the [rule proposed in Foundation #717](https://github.com/rattle-foundation/rattle/pull/717). This experiment is opt-in while that rule is under review. It leaves `main.rt` and `pick.rt` unchanged. Each edit runs through one live incremental compiler and a fresh baseline build.

| Files beside `pick.rt` | Expected result |
|---|---|
| None | Exit 17 |
| Add `pick.aarch64-linux.rt` | Name the missing Mac file and remove the previous executable |
| Add `pick.arm64-macos.rt` | Exit 53 |
| Remove the Mac file | Report the missing file again and remove the executable |
| Remove the Linux file | Exit 17 |

Read the two histories in `sibling_recovery`. Each refusal must name `pick.arm64-macos.rt` in the proposed diagnostic. A different error, an extra error or a leftover executable fails the check. Each successful build must produce a signed ARM64 executable that returns the expected value. A mismatch in both modes alone cannot isolate an incremental cache bug.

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
