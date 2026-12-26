-- SPDX-License-Identifier: Apache-2.0
import Mixed.Image

/-! Discharge the placement, fuel and memory hypotheses for the fixed
addresses used in portable recordings. -/
namespace Mixed
open A64

theorem image_size (ops : List Op) :
    (emit ops).length ≤ 2 * ops.length + 4 * ops.count .call + 1 := by
  induction ops with
  | nil => simp [emit]
  | cons op ops ih =>
    rw [layout, List.length_append, List.length_map, List.length_cons, List.count_cons]
    cases op <;> simp [lower] <;> omega

/-- Portable replay puts code at 4 MiB and the return site at 2 MiB.
Registers other than the inputs, FP and LR start at zero. -/
def replayState (ops : List Op) (x y : Word) (f : Flags) : State where
  regs := fun i => match i.val with
    | 0 => x | 1 => y | 29 => 0x800100 | 30 => 0x200000 | _ => 0
  sp := 0x800000
  pc := 0x400000
  flags := f
  code := imageAt 0x400000 (emit ops).toArray
  mem := fun _ => none

/-- All admitted template sequences have a valid concrete replay for
every pair of 64-bit operands and every choice of the four flags. -/
theorem replay_correct (ops : List Op) (x y : Word) (f : Flags)
    (length : ops.length ≤ 48) (depth : ops.count .call ≤ 32) :
    let s := replayState ops x y f
    let r := eval ops x y f
    (emit ops).length ≤ 225 ∧ r.2.2 ≤ (emit ops).length ∧
    (∀ j, j < r.2.2 → ∀ u, run j s = some u → u.pc ≠ s.regs 30) ∧
    ∃ t, Finishes r.2.2 s t ∧ Returns s t r.1 r.2.1 (stackBytes ops) := by
  have size : (emit ops).length ≤ 225 := by have := image_size ops; omega
  have bytes : stackBytes ops ≤ 0x800000 := by unfold stackBytes; omega
  have fits : 0x400000 + 4 * (emit ops).toArray.size ≤ limit := by
    rw [List.size_toArray]
    have : 0x400000 + 4 * 225 ≤ limit := by decide
    omega
  have h := image_correct ops (replayState ops x y f) (emit ops).toArray
    (by rw [List.toList_toArray, emit_words]) rfl
    (show 0x400000 % 4 = 0 by decide) fits
    (show 0x800000 < limit by decide) bytes
    (show 0x200000 < limit by decide) rfl
    (by change StackOK 0x800000; unfold StackOK; decide)
  rw [List.size_toArray] at h
  exact ⟨size, h⟩

end Mixed
