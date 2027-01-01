# Verify a Foundation CI archive on Apple silicon

The [Mac workflow for Foundation #610](https://github.com/rattle-foundation/rattle/actions/runs/51897720755) built an archive from the [test merge at e8d88ca](https://github.com/rattle-foundation/rattle/commit/e8d88ca476e8b497dffd9cf6fab66480d01f7b8d). The PR head was `15f7075c0`. Use the test merge when checking the compiler’s build ID. This was a CI artifact. No compiler or Foundation release is distributed here.

If you already have `mac-report.json` or its Actions ZIP, [audit the report offline](mac-report-audit.md) without downloading the compiler.

## What changed

The archive, compiler and source commit changed from the first [local package](../candidate/manifests/foundation-f71c807.json). The old proof digest also failed. The new compiler UUID changes the kernel build ID embedded in the theorem file. Two fresh builds produced the same new theorem digest. Comparison of all 11 module bodies found no differences. The [second manifest](../candidate/manifests/foundation-ci-e8d88ca.json) keeps the original pin intact.

## Reproduce the run

Run these commands from the repository root with native Python 3.11 or newer as `python3`. See the [compiler prerequisites](../candidate/README.md) for the Lean toolchain and native Mac requirements. The download needs an authenticated GitHub CLI. GitHub can expire the artifact and the source commit. If either is unavailable, use a saved copy of that exact input. For another build, follow the [review procedure](releases.md#review-a-new-compiler).

```sh
work=$(mktemp -d)
commit=e8d88ca476e8b497dffd9cf6fab66480d01f7b8d
digest=dd33a4d48be4ce84fcb428d9fac8b33ad4ba7918ebb6c83e4c760095dce067bb
git init --bare -q "$work/upstream.git"
git -C "$work/upstream.git" fetch --no-tags --depth=1 \
  https://github.com/rattle-foundation/rattle.git "$commit"
gh run download 51897720755 -R rattle-foundation/rattle \
  -n rattle-aarch64-macos -D "$work/download"
archive="$work/download/rattle-aarch64-macos.tar.gz"
python3 -IB candidate/inspect_candidate.py "$archive" \
  --commit "$commit" --sha256 "$digest" --previous foundation-ci-e8d88ca
```

The inspection should show an empty `changed` list. It leaves the status at `needs-review` because it cannot establish proof identity or publisher authenticity. Check the source and provenance before continuing. The next commands execute code from the download and the Foundation sources.

```sh
python3 -IBu candidate/verify_candidate.py "$archive" \
  --candidate foundation-ci-e8d88ca --repo "$work/upstream.git" --out "$work/run"
python3 -IB candidate/matrix.py "$work/run"
```

## Results on one M5 Pro

[The saved summary](../results/foundation-ci-e8d88ca.json) records the candidate, machine, linked images, proof checks, execution counts and result digest. Running the commands generates the full comparison table locally.

* On macOS 27.2, 2,048 programs agreed with the reference in all three modes. The 6,144 rows had the same SHA-256 digest as the local candidate’s [v0.1.0 evidence](https://github.com/ethaenall/a64-crosscheck/releases/tag/v0.1.0). They exercise the same corpus.
* Lean replay audited the axiom dependencies of 28 named theorems. The [scope and assumptions](../candidate/README.md#what-is-proved) for distance, AND and XOR still apply. Native checks matched 103,175 full-width calls to a byte-checked copy of distance.
* The checks rejected 1,600 single-bit changes, four wrong source programs and three false Lean claims. In each compiler mode the reducer cut an injected shift error from nine operations to two.

Keep the two archives in separate matrix runs. Identical observations do not establish that other programs, chips or compiler revisions behave the same way.
