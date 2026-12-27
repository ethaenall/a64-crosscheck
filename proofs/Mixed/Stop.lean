-- SPDX-License-Identifier: Apache-2.0
import Mixed.Basic

namespace Mixed
open A64

private theorem execCode (s : State) (i : Instr) : (exec s i).code = s.code := by
  have reg (u : State) (i : Fin 32) (w : Word) : (writeReg u i w).code = u.code := by
    unfold writeReg; split <;> rfl
  have regSP (u : State) (i : Fin 32) (w : Word) : (writeRegSP u i w).code = u.code := by
    unfold writeRegSP; split
    · rfl
    · exact reg u i w
  cases i <;> simp only [exec, reg, regSP, nextPc]
  all_goals first
    | rfl
    | (refine (reg _ _ _).trans ?_; rfl)
    | (split <;> first | rfl | (simp only [reg, regSP] <;> rfl))

private theorem runCode {n : Nat} {s t : State} (h : run n s = some t) :
    t.code = s.code := by
  induction n generalizing s with
  | zero => simp [run] at h; subst t; rfl
  | succ n ih =>
    rw [run, step] at h
    split at h
    · contradiction
    split at h
    · contradiction
    exact (ih h).trans (execCode s _)

/-- The reader stops when PC reaches the original link register. If the
return site lies outside the instruction image, no successful execution
can visit it before the last step. -/
theorem noEarlyReturn {n : Nat} {s t : State} (finish : run n s = some t)
    (outside : s.code (s.regs 30).toNat = none) :
    ∀ j, j < n → ∀ u, run j s = some u → u.pc ≠ s.regs 30 := by
  intro j hj u start early
  have stuck : step u = none := by simp [step, runCode start, early, outside]
  rw [show n = j + (n - j - 1 + 1) by omega, appendRun, start] at finish
  simp [run, stuck] at finish

end Mixed
