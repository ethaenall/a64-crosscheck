# Whole-function proofs for A64 Crosscheck

[`Mixed.image_correct`](Mixed/Image.lean) proves a result for **every finite program built from the 15 templates**, provided its code and stack fit the model. The theorem starts from literal instruction words. It uses each model's own `A64.step` to fetch, decode and execute them.

[`Mixed.replay_correct`](Mixed/Replay.lean) specializes that theorem to the portable recording layout. It discharges the address and memory assumptions for every program up to 48 operations and 32 calls, every pair of 64-bit inputs and all 16 starting NZCV combinations. The longest possible image fits in 225 words. Neither theorem depends on a fixed test corpus.

## What follows from the proof

- The first visit to the caller's return address comes from `RET X30`, at the exact dynamic step predicted by the source evaluator. The number of words in the image always suffices as fuel.
- X0 has the specified value. The negative, zero, carry and overflow flags have the specified values. All other general-purpose registers, the stack pointer, code and memory outside the reserved stack frames are preserved.
- A call executes its suffix in a new frame, then adds X1 after returning without changing the callee's flags. [`eval_iterative`](Mixed/Loop.lean) proves that accumulating all those additions at the end, as the Python evaluator does, gives the same result, flags and step count.
- [`legacy_correct`](foundation/Legacy.lean) recovers the entire earlier [Foundation #293](https://github.com/rattle-foundation/rattle/pull/293) guarantee without any new assumptions. The old programs have identical encodings, stack requirements, values and flags. Their step counts equal their image lengths.

### What the call itself preserves

[`bl16_step`](Mixed/Call.lean) starts with an arbitrary state that fetches `0x94000004` at the current PC. One step advances PC by 16 bytes and sets X30 to the original PC plus 4, with both addresses computed modulo 2⁶⁴. [`bl16_preserves`](Mixed/Call.lean) makes the unchanged flags, other register slots, SP, code and memory explicit. The step ends before the target instruction is fetched. The [native probe](../conformance/bl/) observes the offsets and flags separately on ARM64.

### Why signed overflow matters

Consider `vl`, which compares X0 with X1 and skips a decrement when X0 is signed less than X1. Both examples overflow when subtracting. Reading the sign bit alone would choose the wrong path in each case.

| Signed X0 | Signed X1 | N | V | B.LT | Final X0 | Steps including RET |
| ---: | ---: | ---: | ---: | --- | ---: | ---: |
| 2⁶³ − 1 | −1 | 1 | 1 | Falls through | 2⁶³ − 2 | 4 |
| −2⁶³ | 1 | 0 | 1 | Taken | −2⁶³ | 3 |

[`cmp_lt`](Mixed/Flags.lean) proves the signed comparison for all operand pairs. The same file proves equality and unsigned carry comparisons. [`prefix_correct`](Mixed/Prefix.lean) establishes both outcomes for `B.EQ`, `B.LT`, `B.CS` and 64-bit `CBZ` using actual instruction decoding. The other new operations are `ADDS`, `SUBS`, `ANDS` and `CMP`.

## Reproduce from the source checkout

Use Python 3.9 or newer and the pinned Lean 4.33.1 toolchain with Lake. Use trusted local trees at the revisions in the [CI workflow](../.github/workflows/check.yml). The [earlier results](../results/README.md) reference the pins used for those runs. No project patch is required. From the suite root run

```sh
OPEN=/path/to/open-rattle
FOUNDATION=/path/to/foundation-rattle
python3 -m unittest discover -s proofs
python3 proofs/verify.py --open "$OPEN" --foundation "$FOUNDATION" --fresh --controls
```

Supply either project or both. The verifier copies Lean sources into temporary directories and builds the selected proof modules, original model tests and reader with warnings treated as errors. It runs `leanchecker` on every proof module and audits key theorems for axiom dependencies. The only permitted dependencies are Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

- `--fresh` also replays all imported declarations from an empty kernel environment.
- `--controls` changes five rules in temporary copies, one at a time. Each changed specification must build successfully. Then the branch proof must fail in the expected lemma. The verifier also changes the BL rule in a temporary copy of each model. Clearing Z and linking to PC + 8 must each build and then fail at the equality in `bl16_step`. It restores and rechecks the clean sources.
- `--live` requires native ARM64 and a C compiler. It captures the requested schedule again, checks the original addresses before discarding them and requires byte-identical portable results. A plain replay uses synthetic addresses.

With no recording arguments, the driver uses the 1,024-case sample. To reproduce the larger comparison, generate the three recordings using the [run commands](../README.md) and [dimensions](../results/README.md). Give each run a separate `--record` path, then use

```sh
python3 proofs/verify.py --open "$OPEN" --foundation "$FOUNDATION" --live \
  mixed-23.json mixed-20261224.json calls-23.json
```

[Bridge.lean](Bridge.lean) receives the symbols, operands and starting flags. It independently produces the emitted words, X0, NZCV and dynamic step count. The verifier checks every indexed answer and the totals, then runs the compiled model reader on the same cases. [The verification logs](../results/proofs.md) separate these executable checks from kernel replay.

## Assumptions and limits

The code array is aligned to four bytes and contains the exact [template words](Mixed/Templates.lean). Each nested call needs 16 bytes below the entry stack pointer. The return address is outside the image. Both Open Rattle models remove address tags. The image must fit below 2⁵⁵ and SP and LR must be below 2⁵⁵. The native driver checks stack and link alignment.

| Model | Stack assumption in the proof |
| --- | --- |
| [Foundation](foundation/Frame.lean) | Byte memory over the full 64-bit range. The proof needs space for each frame. |
| [Earlier Open Rattle](open/Frame.lean) | A store writes a word at its exact address. Space suffices. |
| [Open Rattle with aligned memory cells](open-aligned/Frame.lean) | SP must also be a multiple of 16. Each push preserves this alignment. |

The [aligned model](https://github.com/openrattleorg/rattle/tree/ede3c87e0e8c25d30299356a74a65511fe7fb22f/arm64-model) stores bytes in aligned eight-byte cells. An example checked by Lean starts with SP at 17. A push reserves bytes 1 through 16 and changes the cell at 0. Without alignment we could no longer promise that cells below the frame stay unchanged. The replay stack starts at `0x800000`, which satisfies the new requirement. The recording format and the conclusion of `replay_correct` are unchanged.

The proofs concern the two Lean models. The Python, C and assembly code, assembler, linker, parser and hardware are checked empirically. This work does not establish correctness of the full compiler, every ARM64 instruction, faults, concurrency, arbitrary binaries or timing.
