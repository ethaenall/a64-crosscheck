# Contributing

Start with `bash tools/test.sh` from the repository root on macOS or Linux. Use Python 3.11 or newer and a C compiler. The installed replay command supports Python 3.9+. For model work, run the [proof checks](proofs/README.md). For compiler changes, use the [release procedure](docs/releases.md).

For a disagreement, include the suite commit, model revision, compiler digest, command, mode, seed and smallest input that reproduces it. For incremental builds include the preceding edits. Remove local paths, identifiers and private sources. Do not upload executables or proprietary build inputs.

Keep changes focused. Include a negative test that would catch the original mistake. Explain the assumptions behind a theorem and list what remains unchecked. A changed dependency, assertion, proof boundary or approved digest needs explicit review.

Preserve the original authors and applicable notices. Contributions use [Apache 2.0](LICENSE).
