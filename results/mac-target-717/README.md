# Mac target selection in Foundation PR #717

Both archives installed successfully. Only the [PR #717 build](https://github.com/rattle-foundation/rattle/actions/runs/52017136096) selected the Mac source files in all three build modes. These checks ran on an Apple M5 Pro running macOS 27.2 on 27 December 2026. Each run used a fresh home with networking disabled.

| Comparison | [Joined branch](joined.json) | [PR #717](pr717.json) |
|---|---:|---:|
| Command outcomes matching hosted installation, including three expected errors | 72/72 | 72/72 |
| Edit results in baseline, optimized and incremental builds | 0/27 | 27/27 |
| Cargo project cases, including cache reuse, type errors and warnings | 6/21 | 21/21 |
| Module additions and removals in baseline and incremental builds | [4/10](joined-recovery.json) | [10/10](pr717-recovery.json) |

The same source selection issue affects multiple rows. In the recovery test, each compiler first returned 17 from the generic module. On the PR build, adding a Linux file without the corresponding Mac file stopped compilation. Adding the Mac file returned 53. Removing it caused the second refusal. Removing the Linux file restored 17. All four refusals named the missing Mac file and removed the previous executable.

## Which builds ran

- [Joined branch archive](https://github.com/rattle-foundation/rattle/actions/runs/52099470478) at `d8831b394`.
- [PR #717](https://github.com/rattle-foundation/rattle/pull/717) at `9c4bdb2a9`, built as the test merge `2dbd7bc9f` on `15c099450`. That base predates the joined branch archive. The four intervening files are Mac test and workflow changes. The later synthetic merge and the eventual release still need their own runs.

Each JSON report identifies its source revision and archive SHA-256. The [preview check](../../docs/releases.md#recheck-a-mac-preview) used `--compare-install` and `--project-edits` at [964bad0](https://github.com/ethaenall/a64-crosscheck/commit/964bad086ac2e0b1926054ef6578cfddccb83b50). The [target check](../../docs/releases.md#check-recovery-after-a-missing-mac-module) used `--sibling-recovery` at [c6ee745](https://github.com/ethaenall/a64-crosscheck/commit/c6ee745df87c42696e99e2869da216779634b5df). These runs exercise unproved native builds. The results cover these inputs on this machine.
