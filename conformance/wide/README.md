# The wrong branch can return the right number

At Darwin error 107, Rattle reads the final 16-bit entry, 1131. The fallback adds 1024 to the input. Both routes then negate 1131. If the guard branches on **greater than or equal** instead of **greater than**, a test that sees only the return value will pass.

The table route leaves the address of its last entry in X9. The fallback leaves X9 alone. [The native probe](lookup.S) saves that difference and [the Lean proof](Bridge.lean) checks the branch destination and final register. The edited branch is a deliberate control. The four compiler images have the correct guard.

| Input | Expected route | Returned X0 | X9 in the probe |
| ---: | --- | ---: | --- |
| 79 | Entry 79 | −1103 or −134, by revision | Table + 158 |
| 107 | Last entry | −1131 | Table + 214 |
| 107 with the edited guard | Fallback | −1131 | Original sentinel |
| 108 | Fallback | −1132 | Original sentinel |

## Run the checks

From the repository root, use Python 3.11 or later. The unit tests work offline. The native command needs Apple silicon, a native Python interpreter and Apple Command Line Tools.

```sh
python3 -IB -m unittest discover -s conformance/wide
python3 -IB conformance/wide/run.py --compare results/wide-m5.json > native.json
```

The native check assembles ten instructions and the table between the compare and the end of the negation. Before execution it verifies the local ad hoc signature, alignment and all 256 bytes between the labels. It runs only the local probe. It never runs a supplied compiler.

For each of two table revisions and two alignments, it checks 4,408 distinct inputs against a Python reference. It compares X0, NZCV and table-relative X9 or the unchanged sentinel. The domain includes 0 through 4,095 and selected 64-bit edge cases. Inputs above the 32-bit range exercise the compare and arithmetic directly.

For each configuration the clean probe must report zero mismatches. Four controls must produce exactly the predicted outputs for every input. They change the guard, truncate each entry to a byte, swap the translation at 79, or add 1025 on the fallback path. A missing or extra row fails the check.

## Replay the proof

Use Lean 4.33.1 on PATH. The model is external. This fetches the source into a new directory once. Replay uses the [pinned files](model.sha256) and ignores existing build products.

```sh
git clone --filter=blob:none --sparse https://github.com/rattle-foundation/rattle.git foundation-wide
git -C foundation-wide sparse-checkout set arm64-model
git -C foundation-wide checkout --detach 8678c364afbace73d228b4a33c83af240708dfe7
python3 -IBu conformance/wide/verify.py --foundation foundation-wide --controls --fresh --hardware results/wide-m5.json
```

The checker builds 17 model modules, instantiates the theorem once per distinct suffix, checks its axioms and asks Lean's kernel to replay the modules. The `--fresh` flag also replays imported dependencies. With `--controls` it requires Lean to reject 12 false witnesses at the assertion itself. A missing import or a parser error cannot count as a rejection.

[Boundary.lean](Boundary.lean) supplies a concrete stack, return address, code and memory for the 107 case. It also runs the original and altered branches in the model. The model returns after 12 and 7 steps respectively.

## Match the model to the hardware

The [saved M5 Pro report](../../results/wide-m5.json) contains 20 observations of 4,408 inputs each. Four clean configurations account for 17,632 executions. Sixteen control configurations account for 70,528 more. The four images per variant combine the two table revisions and both alignments. Repeated inputs are intentional.

With `--hardware`, [Replay.lean](Replay.lean) starts at the compare with X0 already loaded. It runs the same 256 bytes in the Foundation model. The checker validates the bytes of every image, input order, path length, Python result and exact changed fields. The model must reach the end after nine steps for a table lookup or four for a fallback. These counts are shorter than the theorem's 12 and seven steps because the native probe leaves out the initial load, frame restore and return.

Each row packs X0, NZCV and normalized X9 as three little-endian 64-bit words. The complete row stream for each image must hash to the same SHA-256 as the native capture. The report also includes the three fields at 107. Use `--hardware native.json` to check your own capture. The hardware does not measure the instruction count.

## Bind a saved compiler

The [compiler list](compilers.json) records each workflow head, artifact binary digest and the two file offsets. The checker reads a decompressed `rattle` executable as data. Pass multiple files to the first command, or repeat `--compiler` in the second.

```sh
python3 -IB conformance/wide/image.py /path/to/rattle
python3 -IBu conformance/wide/verify.py --foundation foundation-wide --compiler /path/to/rattle
```

| Foundation workflow head | Evidence | Error 79 |
| --- | --- | ---: |
| [702ac5bd9](https://github.com/rattle-foundation/rattle/actions/runs/52484412900) | Mac package | 1103 |
| [63f25520d](https://github.com/rattle-foundation/rattle/actions/runs/52524274734) | Stage A | 134 |
| [11d0d8f15](https://github.com/rattle-foundation/rattle/actions/runs/52560876598) | Stage A | 134 |
| [c5f96154d](https://github.com/rattle-foundation/rattle/actions/runs/52561058333) | [PR #1134](https://github.com/rattle-foundation/rattle/pull/1134) test merge `22d19e9eb`, Stage A | 134 |

The archive and stage binaries are external and may expire. Ordinary CI uses the offline measurements. A file supplied separately must match a whole-file digest, two 340-byte stub digests, the tail and the independent 108-row reference. The caller can use the printed digests to see which binaries were supplied. Replay without compiler files checks the two saved tails only.

In [compilers.json](compilers.json), `revision` identifies the workflow head. The compiler reports `built_revision` in its version string. These differ for PR #1134 because CI built a test merge.

For a new revision, inspect the Mach-O text section and the imported `_write` slot, locate both stubs, and compare them with the matching [Darwin error reference](https://github.com/rattle-foundation/rattle/blob/63f25520dfe8c5a890aac78ecb6d319205954db9/tools/library/test_darwin_numbers.py). Keep the original artifacts and record their digests. Review changes to the machine instructions, table, offsets and source independently before extending the pins. The checker rejects unrecognized executables.

## What the theorem covers

[Justin Leitgeb's Foundation proof](https://github.com/rattle-foundation/rattle/blob/3cf54f976ca2b0b2100fa844623cfaf101fc0e78/arm64-model/darwin/Darwin/Write/Wide.lean) supplies the ARM64 execution lemmas for the wide write tail. The bridge connects them to two measured tables. It starts at byte 72 of a 340-byte write stub, after the external error accessor, and covers the remaining 268 bytes through the return.

The theorem quantifies over nonnegative error values below 2³¹. Its premises include loaded instructions, room for the suffix and error cell, matching table bytes, an aligned stack and specific model reads for the error cell, frame pointer and link register. The model supplies zero for unmapped bytes. These assumptions say nothing about actual memory permissions on macOS. It establishes the guard's destination, exact model step count, restored stack and frame registers, return address, translated result, X9 and final NZCV. The flags encode whether the input is less than, equal to or at least 107. Signed overflow is false across the theorem's domain. File extraction, the preceding calls, the operating system and the rest of the compiler remain outside the theorem.
