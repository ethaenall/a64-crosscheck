-- SPDX-License-Identifier: Apache-2.0
import Backend.Access

/-! A fixed-width alternative to CodeBuf.load_imm. Either MOVN or MOVZ can
seed the low halfword, and three MOVKs replace the other lanes. -/
namespace Backend.Wide
open A64 Backend.Arithmetic

def lane (v : Word) (j : Nat) := (v >>> (j * 16)).setWidth 16

def put (x v : Word) (j : Nat) :=
  (x &&& ~~~(0xffff#64 <<< (j*16))) ||| ((lane v j).setWidth 64 <<< (j*16))

def seed (neg : Bool) (v : Word) : Word :=
  if neg then ~~~((~~~(lane v 0)).setWidth 64) else (lane v 0).setWidth 64

theorem reconstruct (neg : Bool) (v : Word) :
    put (put (put (seed neg v) v 1) v 2) v 3 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 64
    rcases i with _|i
    · simp [put, lane, seed] <;> cases neg <;> simp
  omega

def start (neg : Bool) (d : Reg) (v : Word) : BitVec 32 :=
  if neg then Generated.movn (d.setWidth 32) ((~~~(lane v 0)).setWidth 32) 0
  else emit (.movZ d (lane v 0) 0)

def rest (d : Reg) (v : Word) : List Op :=
  [.movK d (lane v 1) 1, .movK d (lane v 2) 2, .movK d (lane v 3) 3]

def words (neg : Bool) (d : Reg) (v : Word) :=
  start neg d v :: (rest d v).map emit

private theorem first (neg : Bool) (d : Reg) (v : Word) (s : State)
    (fetch : s.code s.pc.toNat = some (start neg d v)) :
    MoveNot.step s = some (writeReg (nextPc s) d.toFin (seed neg v)) := by
  cases neg
  · rw [MoveNot.step, step_correct s (.movZ d (lane v 0) 0) fetch]
    simp [eval, change, seed, nextPc]
  · rw [MoveNot.movn_step s d (~~~(lane v 0)) 0 fetch]
    simp [MoveNot.movn, seed, nextPc]

theorem materialize (neg : Bool) (d : Reg) (v : Word) (s : State) (valid : d.toNat < 31)
    (image : Mixed.loaded s.code s.pc (words neg d v)) :
    ∃ t, Access.run 4 s = some t ∧ t.regs d.toFin = v ∧
      (∀ i, i ≠ d.toFin → t.regs i = s.regs i) ∧ t.pc = s.pc + 16 ∧
      t.sp = s.sp ∧ t.flags = s.flags ∧ t.mem = s.mem ∧ t.code = s.code := by
  let u := writeReg (nextPc s) d.toFin (seed neg v)
  have nz : (d.toFin.val == 31) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt valid)
  rw [words, Mixed.loaded] at image
  have tail : Mixed.loaded u.code u.pc ((rest d v).map emit) := by
    simp only [u, writeReg, nz, Bool.false_eq_true, if_false, nextPc]
    exact image.2
  have ran := (program_correct _ u tail).1
  let t := (rest d v).foldl eval u
  have four : MoveNot.run 4 s = some t := by
    rw [MoveNot.run, first neg d v s image.1]
    exact MoveNot.run_of_mixed _ _ _ ran
  refine ⟨t, Access.run_of_extra _ _ _ (Extra.run_of_movn _ _ _ four), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t, rest, List.foldl_cons, List.foldl_nil, eval, change, u, readReg,
      writeReg, nz, Bool.false_eq_true, if_false, if_true]
    exact reconstruct neg v
  · intro i ne
    simp only [t, rest, List.foldl_cons, List.foldl_nil, eval, change, u, nextPc,
      writeReg, nz, Bool.false_eq_true, if_false, if_neg ne]
  all_goals
    simp only [t, rest, List.foldl_cons, List.foldl_nil, eval, change, u, nextPc,
      writeReg, nz, Bool.false_eq_true, if_false]
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Backend.Wide
