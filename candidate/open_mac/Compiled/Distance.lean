-- SPDX-License-Identifier: Apache-2.0
import Compiled.Caller
import Mixed.Flags

namespace Compiled
open A64 Mixed

def distance (x y : Word) : Nat := (x.toNat - y.toNat) + (y.toNat - x.toNat)

/-- Start at CMP, after the prologue has copied X0 and X1 to X19 and X20.
The linked caller runs separately for nine concrete inputs. -/
private def inputs (x y : Word) : State :=
  { callerStart with
    pc := fnPC + 44
    regs := fun i => if i = 0 ∨ i = 19 then x else
                     if i = 1 ∨ i = 20 then y else callerStart.regs i }

private def compared (x y : Word) := exec (inputs x y) (.subsReg 31 0 1 0)

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local macro "fromImage" : tactic =>
  `(tactic| (simp (config := { decide := true }) [inputs, compared, exec, writeReg, nextPc]; try decide +kernel))

private theorem branch (x y : Word) (n : Nat) :
    run (n + 2) (inputs x y) =
      run n (if decide (y.toNat ≤ x.toNat) then
               { compared x y with pc := fnPC + 68 } else
               { compared x y with pc := fnPC + 52 }) := by
  have h : run (n + 2) (inputs x y) =
      run n (exec (compared x y) (.bCond 2 5)) := by
    rw [fetch (i := .subsReg 31 0 1 0) (s := inputs x y) (by fromImage) (by decide +kernel) (n+1)]
    exact fetch (s := compared x y) (by fromImage) (by decide +kernel) n
  rw [h, exec]
  have c : condHolds (compared x y).flags 2 = decide (y.toNat ≤ x.toNat) := by
    change condHolds (addFlags x (~~~(y <<< 0)) 1) 2 = _
    rw [BitVec.shiftLeft_zero, minus_correct, cmp_cs]
  rw [c]
  split <;> rfl

/-- For arbitrary unsigned 64-bit operands the linked arithmetic path
produces the absolute difference in X0, stopping before the frame restore. -/
theorem distance_core (x y : Word) :
    (run (if y.toNat ≤ x.toNat then 6 else 7) (inputs x y)).map (fun s => (s.regs 0, s.pc)) =
      some (BitVec.ofNat 64 (distance x y), fnPC + 84) := by
  by_cases h : y.toNat ≤ x.toNat
  · rw [if_pos h, show 6 = 4 + 2 from rfl, branch, if_pos (decide_eq_true h)]
    have diff : BitVec.ofNat 64 (distance x y) = x - (y <<< 0) := by
      rw [BitVec.shiftLeft_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [distance, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [diff]
    rw [fetch (i := .orrReg 1 31 20 0) (s := _) (by fromImage) (by decide +kernel) 3]
    rw [fetch (i := .subReg 0 19 20 0) (s := _) (by fromImage) (by decide +kernel) 2]
    rw [fetch (i := .orrReg 21 31 0 0) (s := _) (by fromImage) (by decide +kernel) 1]
    rw [fetch (i := .orrReg 0 31 21 0) (s := _) (by fromImage) (by decide +kernel) 0]
    simp (config := { decide := true }) [run, exec, readReg, writeReg, nextPc, compared, inputs, fnPC]
  · rw [if_neg h, show 7 = 5 + 2 from rfl, branch, if_neg (by simpa using h)]
    have diff : BitVec.ofNat 64 (distance x y) = y - (x <<< 0) := by
      rw [BitVec.shiftLeft_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [distance, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [diff]
    rw [fetch (i := .orrReg 1 31 19 0) (s := _) (by fromImage) (by decide +kernel) 4]
    rw [fetch (i := .subReg 0 20 19 0) (s := _) (by fromImage) (by decide +kernel) 3]
    rw [fetch (i := .orrReg 21 31 0 0) (s := _) (by fromImage) (by decide +kernel) 2]
    rw [fetch (i := .b 4) (s := _) (by fromImage) (by decide +kernel) 1]
    rw [fetch (i := .orrReg 0 31 21 0) (s := _) (by fromImage) (by decide +kernel) 0]
    simp (config := { decide := true }) [run, exec, readReg, writeReg, nextPc, compared, inputs, branchTarget, fnPC, BitVec.add_assoc]

end Compiled
