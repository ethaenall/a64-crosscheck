-- SPDX-License-Identifier: Apache-2.0
import A64

/-! One BL instruction from the call template. Both addresses wrap modulo
2^64. The step fetches the call word, without fetching the target. -/
namespace Mixed
open A64

theorem bl16_decode : decode 0x94000004 = some (.bl 4) := by
  rfl

/-- The full state update for a direct call four instructions ahead. -/
theorem bl16_step (s : State) (fetch : s.code s.pc.toNat = some 0x94000004) :
    step s = some { s with
      pc := s.pc + 16
      regs := fun r => if r = 30 then s.pc + 4 else s.regs r } := by
  simp only [step, fetch, bl16_decode]
  rfl

theorem bl16_preserves (s t : State) (fetch : s.code s.pc.toNat = some 0x94000004)
    (ran : step s = some t) :
    t.pc = s.pc + 16 ∧ t.regs 30 = s.pc + 4 ∧ t.flags = s.flags ∧
    (∀ r : Fin 32, r ≠ 30 → t.regs r = s.regs r) ∧
    t.sp = s.sp ∧ t.code = s.code ∧ t.mem = s.mem := by
  rw [bl16_step s fetch] at ran
  cases ran
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro r h
  exact if_neg h

end Mixed
