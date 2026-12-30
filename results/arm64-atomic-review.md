# ARM64 atomic instruction review

A test can miss an instruction that does nothing if the register or memory location already holds the expected result. The original [Wave 3](arm64-proofs-w3.md) probe also discarded the return value of nine exchange operations at each of four widths.

## What changed

- The [hardware probe](../backend/oracle/wave3.py) flips the low bit of the input before testing a release store and an acquire load. The test can now distinguish either missing operation even when the inputs are equal.
- Two compare-and-swap operations use different replacement operands. The first changes the compared field when the inputs differ at the selected width. The second must then leave memory alone.
- Each exchange records the old value and the full memory word afterward. [The Lean observer](../backend/Backend/Probe.lean) reads both stores using the address before writeback. The test checks the slot number as well as the value.
- [The atomic model](../backend/Backend/Atomic.lean) still decodes the fields of STLXR. It declines to execute a status register that overlaps the data register or a non-SP base. Register 31 as a base denotes SP. As a status or data operand it denotes the zero register.

## Local measurements

On Apple Silicon, the 1,011 linked words occupy 4,044 bytes of one aligned 4 KiB page. For each of 1,553 inputs, the Python reference and the Open Rattle and Foundation model executions matched all 377 recorded hardware results. That gives **585,481 values** and **1,543,682 modeled steps per model**. The last 104 results per input come from atomic operations.

[Five controls](../backend/oracle/integers.py) change the input to each model after native execution. They remove STLR, remove LDAR, replace the second conditional swap with an unconditional swap, discard the old values of all 36 exchange variants or redirect an output pair. Both models showed the expected changes to individual results or rejected the store address. These five changes never enter the native probe.

The [assembler check](../backend/oracle/stlxr.py) enumerated all four widths and 32 choices for each of three register fields. Apple clang 21 matched all 123,132 expected words and rejected the other 7,940 lines with the expected overlap diagnostic. The [dispatch test](../backend/oracle/CheckDispatch.lean) ran the corresponding encoder outputs through the complete instruction dispatcher of each locally extended model. Both matched the Python acceptance rule on every tuple. Lean separately proves that `Atomic.step` rejects overlapping registers after masking. The enumeration checks decoder behavior under a fixed starting state and makes no claim about physical execution of the rejected encodings.

## Reproduce

Follow the [pinned setup](../backend/README.md#reproduce-locally) and run from the suite root.

```sh
python3 -B backend/oracle/stlxr.py
python3 -B backend/check.py --compiler "$MAC_PORT" --open "$OPEN" --foundation "$FOUNDATION"
```

These results cover aligned, single-thread data effects. The hardware probe forces a failed exclusive store by clearing the reservation. The successful exclusive-store theorem assumes a matching token. The checks do not establish cross-thread ordering, scheduling, forward progress, faults, the correctness of the complete compiler or the behavior of a different release.
