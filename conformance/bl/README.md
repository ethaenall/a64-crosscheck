# Does BL change the flags?

A call can reach the right address and still leave a conditional branch with the wrong input. This probe reads NZCV before the call, at the destination and immediately after returning. It checks the instruction in the linked executable and reads the return address from X30.

From the source checkout on little-endian ARM64 macOS or Linux, use Python 3.9+ and a native C compiler with an AArch64 assembler.

```sh
python3 -IB conformance/bl/run.py
```

The command writes one JSON object on success. A missing compiler, an unsupported host or any unexpected observation makes the command fail. The [reader tests](test_run.py) run on other hosts with `python3 -IB conformance/bl/test_run.py`.

## Read the result

The word `0x94000004` encodes a direct call four instructions forward. Given a call at address P, the callee should start at P + 16 with X30 set to P + 4. The report records both offsets in bytes and omits absolute addresses. The first instruction at the destination is a flag-preserving `ADR` that reads its own address.

| Build | Before BL | At entry | After RET |
| --- | --- | --- | --- |
| `preserved` | 15 | 15 | 15 |
| `clear_z` | 15 | 15 | 11 |

This example starts with all four flags set. In the control build the callee clears Z **after** the entry sample. Exactly eight inputs change on return, numbered 4–7 and 12–15. The C driver checks preservation in both builds. The Python reader requires a clean exit for the first build and a mismatch exit for the control. It checks every field in both sets of 16 records before accepting that exit.

## Compare with Rattle

Function 16 of the [shared recording](../../a64check/sample.json) contains the same call word as its third instruction. The [recording test](../../tests/test_calls.py) checks the seven-step result for its 32 inputs. The probe uses a different callee to take measurements inside the call.

[The Lean proof](../../proofs/Mixed/Call.lean) covers one step from any model state that fetches this word. [Run it against both models](../../proofs/README.md#reproduce-from-the-source-checkout) with `--controls` to see what happens when the **model** clears Z during BL or links to P + 8. Both faults should break the proof. The native control changes Z later, in the callee. A general callee can freely change NZCV.

The proof applies to the pinned models. The hand-written probe tests the processor and toolchain used for the run. Neither establishes that a compiler always emits the correct call.
