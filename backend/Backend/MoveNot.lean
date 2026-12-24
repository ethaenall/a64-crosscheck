-- SPDX-License-Identifier: Apache-2.0
import Backend.Constant

/-! A conservative extension of the shared A64 model by 64-bit MOVN.
The shared decoder and Mixed.run are unchanged. The extra rule is used
only when the shared step fails and the fetched word has the MOVN prefix. -/
namespace Backend.MoveNot
open A64 Backend.Arithmetic Backend.Constant

/-- MOVN shifts a zero-extended halfword, then inverts all 64 bits.
The shared register writer discards writes to XZR. -/
def movn (s : State) (rd : Reg) (imm : BitVec 16) (hw : BitVec 2) : State :=
  writeReg { s with pc := s.pc + 4 } rd.toFin
    (~~~(imm.setWidth 64 <<< (hw.toNat * 16)))

def step (s : State) : Option State :=
  match A64.step s with
  | some t => some t
  | none =>
    match s.code s.pc.toNat with
    | none => none
    | some w =>
      if w.extractLsb' 23 9 = 0x125#9 then
        some (movn s (w.extractLsb' 0 5) (w.extractLsb' 5 16) (w.extractLsb' 21 2))
      else none

def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => step s >>= run n

/-- Every execution already accepted by Mixed.run keeps its exact result. -/
theorem run_of_mixed (n : Nat) (s t : State) (h : Mixed.run n s = some t) :
    run n s = some t := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [Mixed.run] at h
    cases hs : A64.step s with
    | none => simp [hs] at h
    | some u =>
      rw [hs] at h
      rw [run, step, hs]
      exact ih u h

private theorem readField {n : Nat} (w : BitVec n) (hi lo : Nat) :
    field w.toNat hi lo = (w.extractLsb' lo (hi - lo + 1)).toNat := by
  rw [field, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- The shared decoder rejects the entire 64-bit MOVN format. -/
theorem undecoded (rd : Reg) (imm : BitVec 16) (hw : BitVec 2) :
    decode (0x125#9 ++ hw ++ imm ++ rd) = none := by
  have reg : mkFin rd.toNat 32 = some rd.toFin := by
    unfold mkFin; rw [dif_pos rd.isLt]; rfl
  have lane : mkFin hw.toNat 4 = some hw.toFin := by
    unfold mkFin; rw [dif_pos hw.isLt]; rfl
  simp +ground (disch := decide) only [decode, readField,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, reg, lane, if_true, if_false,
    Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_true]

/-- Fetch and execute any MOVN emitted by the compiler's encoder. -/
theorem movn_step (s : State) (rd : Reg) (imm : BitVec 16) (hw : BitVec 2)
    (fetch : s.code s.pc.toNat =
      some (Generated.movn (rd.setWidth 32) (imm.setWidth 32) (hw.setWidth 32))) :
    step s = some (movn s rd imm hw) := by
  simp (disch := decide) only [Layout.movn, BitVec.setWidth_setWidth_of_le,
    BitVec.setWidth_eq] at fetch
  simp only [step, A64.step, fetch, undecoded]
  simp +ground (disch := decide) only [BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_eq_self, if_true]

/-- Constant materialization for every 64-bit value with MOVN enabled. -/
theorem load_imm_correct (rd : Reg) (v : Word) (s : State)
    (valid : rd.toNat < 31) (image : Mixed.loaded s.code s.pc (loadImm rd v)) :
    ∃ t, run (loadImm rd v).length s = some t ∧
      t.regs rd.toFin = v ∧ (∀ i, i ≠ rd.toFin → t.regs i = s.regs i) ∧
      t.sp = s.sp ∧ t.flags = s.flags ∧ t.code = s.code ∧ t.mem = s.mem ∧
      t.pc = s.pc + BitVec.ofNat 64 (4 * (loadImm rd v).length) := by
  by_cases ones : v = 0xffffffffffffffff
  · subst v
    rw [loadImm, if_pos rfl, Mixed.loaded] at image
    rw [loadImm, if_pos rfl, List.length_cons, List.length_nil, run,
      movn_step s rd 0 0 image.1]
    have k : (rd.toFin.val == 31) = false := by
      change (rd.toNat == 31) = false
      simp [Nat.ne_of_lt valid]
    refine ⟨movn s rd 0 0, rfl, ?_⟩
    simp only [movn, writeReg, k, Bool.false_eq_true, if_false, if_true]
    exact ⟨rfl, fun i h => if_neg h, trivial, trivial, trivial, trivial, rfl⟩
  · obtain ⟨t, ran, post⟩ := Constant.load_imm_correct rd v s valid ones image
    exact ⟨t, run_of_mixed _ s t ran, post⟩

end Backend.MoveNot
