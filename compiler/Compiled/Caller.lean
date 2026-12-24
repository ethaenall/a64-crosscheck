-- SPDX-License-Identifier: Apache-2.0
import Compiled.Words

/-! A concrete execution of Rattle's main and distance at their linked addresses.
Only these two functions are mapped. Stepping out of either into a stack
overflow handler or an unrelated runtime function would fail the proof. -/

namespace Compiled
open A64 Mixed

def callerStart : State where
  pc := mainPC
  sp := 0x80000000
  regs := fun i =>
    if i = 28 then 0x7fff0000
    else if i = 30 then 0x10000a000
    else 0x1122334455667700 + BitVec.ofNat 64 i.val
  mem := fun _ => none
  code := fun a =>
    if a < fnPC.toNat then imageAt mainPC.toNat mainWords a
    else imageAt fnPC.toNat fnWords a

/-- The branch with link reaches the first word of distance with both
arguments, the correct link and a distinct 192-byte caller frame. -/
theorem main_calls :
    (run 10 callerStart).map (fun s => (s.pc, s.regs 0, s.regs 1, s.regs 30, s.sp)) =
      some (fnPC, 19, 61, mainPC + 44, callerStart.sp - 192) := by
  decide +kernel

/-- The first RET returns to the instruction immediately after BL.
The value in X0 is already 42 before main compares it. -/
theorem distance_back :
    (run 32 callerStart).map (fun s => (s.pc, s.regs 0, s.regs 30, s.sp, s.regs 29)) =
      some (mainPC + 44, 42, mainPC + 44, callerStart.sp - 192, callerStart.sp - 16) := by
  decide +kernel

/-- 10 instructions through BL, 22 in distance, then 11 through main's RET.
Besides the returned value, check the caller's original link, frame pointer,
stack pointer, and each callee-saved register spilled by either function. -/
theorem main_returns : ∃ t, run 43 callerStart = some t ∧
    t.regs 0 = 42 ∧ t.pc = callerStart.regs 30 ∧ t.sp = callerStart.sp ∧
    t.regs 30 = callerStart.regs 30 ∧ t.regs 29 = callerStart.regs 29 ∧
    t.regs 19 = callerStart.regs 19 ∧ t.regs 20 = callerStart.regs 20 ∧
    t.regs 21 = callerStart.regs 21 ∧ t.regs 22 = callerStart.regs 22 := by
  refine ⟨(run 43 callerStart).getD callerStart, ?_, ?_⟩
  · have done : (run 43 callerStart).isSome = true := by decide +kernel
    cases h : run 43 callerStart with
    | none => simp [h] at done
    | some t => rfl
  · decide +kernel

/-- Give the same compiled code a smaller aligned stack region. -/
def constrained (bytes : Word) : State :=
  { callerStart with regs := fun i =>
    if i = 28 then callerStart.sp - bytes else callerStart.regs i }

private def position (bytes : Word) (n : Nat) :=
  (run n (constrained bytes)).map (fun s => (s.pc, s.sp, s.regs 29, s.regs 30))

/-- Main's frame alone needs 192 bytes. Stop at the overflow handler. -/
theorem main_guard : position 176 4 =
    some (mainPC + 0x2ac, callerStart.sp, callerStart.regs 29, callerStart.regs 30) := by
  decide +kernel

/-- With room for the first frame only, distance branches to the same
handler. The return address and frame pointer still belong to main. -/
theorem nested_guard : position 368 14 =
    some (mainPC + 0x2ac, callerStart.sp - 192, callerStart.sp - 16, mainPC + 44) := by
  decide +kernel

/-- Equality at the second unsigned guard must allow normal return. -/
theorem exact_fit :
    (run 43 (constrained 384)).map (fun s => (s.pc, s.sp, s.regs 0)) =
      some (callerStart.regs 30, callerStart.sp, 42) := by
  decide +kernel

end Compiled
