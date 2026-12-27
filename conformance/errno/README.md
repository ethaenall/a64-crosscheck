# Darwin errno lookup on Apple silicon

Darwin error 60 maps to 110 in this compiler. The lookup leaves −110 in X0. Error 107 is the last table entry and produces −1. Input 108 takes a branch around the table and produces −108. A single change from `B.HI` to `B.HS` sends 107 down the wrong path.

This example checks the seven instructions and 108 inline bytes between `CMP` and `NEG` in two copies of a linked Mac write stub. Both copies contain the same 136 bytes. Their tables start at different offsets within an eight-byte memory cell.

## Run the checks

Use the repository root and Python 3.11 or later. The first command runs offline. The second requires native arm64 Python on macOS with Xcode Command Line Tools.

```sh
python3 -IB -m unittest discover -s conformance/errno
python3 -IB conformance/errno/run.py
```

The native probe assembles [lookup.S](lookup.S) at both alignments, checks the linked bytes between two symbols, then executes the reassembled code. It never executes the downloaded compiler. It compares X0, NZCV and X9 for 4,408 distinct inputs per alignment, including 0 through 4,095, the largest unsigned word and values near powers of two. For a load, the probe reports X9 relative to the table. On the bypass path X9 must retain a sentinel.

Each clean result must have an empty `disagreements` list. The probe also checks the exact bytes and mismatches of three altered builds per alignment.

| Change | Inputs that must disagree |
| --- | --- |
| Use a signed byte load | 104 and 105 |
| Branch on unsigned greater than or equal | 107 |
| Flip the low bit of entry 60 | 60 |

## Replay the proof

Use Lean and leanchecker 4.33.1. CI uses the same [Open Rattle model](https://github.com/openrattleorg/rattle/tree/ede3c87e0e8c25d30299356a74a65511fe7fb22f/arm64-model) on Linux ARM64. For a new checkout, run these commands once from the root.

```sh
git clone --filter=blob:none --no-checkout https://github.com/openrattleorg/rattle.git models/open-aligned
git -C models/open-aligned sparse-checkout set arm64-model
git -C models/open-aligned checkout --detach ede3c87e0e8c25d30299356a74a65511fe7fb22f
python3 -IB conformance/errno/verify.py --open models/open-aligned --controls --fresh
```

The verifier checks [source digests](model.sha256), rebuilds the model in a temporary directory and generates separate code, data and reference definitions for each address. [Slice.lean](Slice.lean) checks individual steps. [Verify.lean](Verify.lean) composes them into two results for any 64-bit X0, incoming X9 and flags. The initial PC is the listed CMP address. The code map holds seven instructions and the data map holds 14 aligned words, including bytes from a neighboring instruction at one edge.

| Unsigned X0 on entry | Instructions | Final X0 modulo 2⁶⁴ | Final X9 |
| --- | --- | --- | --- |
| 0–107 | 7 | −reference[X0] | table address + input |
| 108–2⁶⁴−1 | 3 | −input | unchanged |

Both paths finish at CMP + 136 with the flags from CMP. Missing memory reads yield zero in this model, so the proof checks that the cell actually exists even when the expected byte is zero. The control for missing memory sets the corresponding reference bytes to zero to isolate that requirement.

The verifier audits 15 theorem dependencies per site and allows only Lean’s `propext`, `Quot.sound` and `Classical.choice` axioms. It replays the three local modules at each site. `--fresh` also replays the imports at the first site. `--controls` checks that changing the branch condition, load width, branch destination, table byte, memory mapping or reference byte fails at the expected theorem.

This establishes lookup behavior under the pinned model. It assumes the reference table and the instruction and data maps. It does not establish the OS mapping policy, how X0 acquired the error number, the call, stack restoration, return or correctness of the compiler as a whole.

## Match the source binary

The fixture comes from the stage A `rattle` executable in [Foundation's 15c09945 CI archive](https://github.com/rattle-foundation/rattle/actions/runs/51959052333/artifacts/17916418290). CI artifacts can expire. The offline checks use [the recorded words](image.py) and do not download the archive. If you have the original executable, check it as data with the following command.

```sh
python3 -IB conformance/errno/image.py /path/to/rattle-aarch64-macos/rattle
```

| Preferred write address | CMP | Table | Table modulo 8 |
| --- | --- | --- | --- |
| `0x1000b46b4` | `0x1000b4700` | `0x1000b4710` | 0 |
| `0x1000f9f20` | `0x1000f9f6c` | `0x1000f9f7c` | 4 |

The command checks the whole compiler SHA-256 (`822e70f415670869ebb4daf41db0ca5a9a8b8ff0455d003bb1dd102dc7c777f1`), both 55-word stub digests and both lookup bodies. These addresses apply only to that build. A new compiler requires a new extraction and review.

The [Foundation runtime](https://github.com/rattle-foundation/rattle/blob/15c09945004344b65330eaa3e1152b3d2ca22d9f/rattle/compiler/backend/arm64/src/runtime.rt) emits the lookup. The reference bytes come separately from [the readback oracle](https://github.com/rattle-foundation/rattle/blob/15c09945004344b65330eaa3e1152b3d2ca22d9f/arm64-model/oracle/map_errno.py) in [Foundation #507](https://github.com/rattle-foundation/rattle/pull/507). Only the byte list is reused. The full stub in this archive includes an extra four-instruction count cap before the call.
