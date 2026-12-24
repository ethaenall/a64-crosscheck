-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Rattle's buf.rt, copyright 2026 Anthropic PBC.
import Backend.Arithmetic

/-! CodeBuf.load_imm for a 64-bit constant. The A64 models implement MOVZ
and MOVK. MOVN for the all-ones input is checked at the encoding level. -/
namespace Backend.Constant
open A64 Backend.Arithmetic

private abbrev Half := BitVec 16
private abbrev Lane := BitVec 2

private inductive Move where
  | z (imm : Half) (lane : Lane)
  | k (imm : Half) (lane : Lane)

private def lower (rd : Reg) : Move → Op
  | .z imm lane => .movZ rd imm lane
  | .k imm lane => .movK rd imm lane

private def half (v : Word) (shift : Nat) : Half := (v >>> shift).setWidth 16

private def optional (x : Half) (j : Lane) : List Move :=
  if x = 0 then [] else [.k x j]

-- Keep the same first-nonzero halfword selection and early returns as buf.rt.
private def plan (v : Word) : List Move :=
  let c0 := half v 0
  let c1 := half v 16
  let c2 := half v 32
  let c3 := half v 48
  let upper := optional c2 2 ++ optional c3 3
  if c0 ≠ 0 ∨ v = 0 then .z c0 0 :: optional c1 1 ++ upper
  else if c1 ≠ 0 then .z c1 1 :: upper
  else if c2 ≠ 0 then .z c2 2 :: optional c3 3
  else [.z c3 3]

def loadImm (rd : Reg) (v : Word) : List (BitVec 32) :=
  if v = 0xffffffffffffffff then [Generated.movn (rd.setWidth 32) 0 0]
  else ((plan v).map (lower rd)).map emit

private def part (x : Half) (j : Lane) : Word :=
  x.setWidth 64 <<< (j.toNat * 16)

private def applyMove (x : Word) : Move → Word
  | .z imm j => part imm j
  | .k imm j => (x &&& ~~~(0xffff#64 <<< (j.toNat * 16))) ||| part imm j

-- Use kernel-checked extensionality on 64 bit positions. Operands remain arbitrary.
local macro "word_bits" : tactic =>
  `(tactic| (
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    iterate 64
      rcases i with _|i
      · simp [part, half, BitVec.getLsbD_setWidth]
    omega
  ))

private theorem reassemble (v : Word) :
    part (half v 0) 0 ||| part (half v 16) 1 ||| part (half v 32) 2 ||| part (half v 48) 3 = v := by
  word_bits

private theorem separate (x : Half) (i j : Lane) (lt : i.toNat < j.toNat) :
    part x i &&& ~~~(0xffff#64 <<< (j.toNat * 16)) = part x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k bound
  rw [BitVec.getLsbD_and]
  by_cases h : k < j.toNat * 16
  · simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, bound, h,
      decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true]
  · have zero : x.getLsbD (k - i.toNat * 16) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [part, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, zero,
      Bool.and_false, Bool.false_and]

private theorem part_zero (j : Lane) : part 0 j = 0#64 := by
  simp [part]

private theorem evaluate (x v : Word) : (plan v).foldl applyMove x = v := by
  conv => rhs; rw [← reassemble v]
  by_cases h0 : half v 0 = 0 <;> by_cases h1 : half v 16 = 0 <;>
    by_cases h2 : half v 32 = 0 <;> by_cases h3 : half v 48 = 0
  all_goals
    simp (disch := decide) only [plan, optional, h0, h1, h2, h3, ne_eq, not_true_eq_false,
      not_false_eq_true, true_or, false_or, if_true, if_false, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_nil, applyMove, part_zero,
      BitVec.zero_or, BitVec.or_zero, BitVec.and_or_distrib_right, separate]
  all_goals
    split <;> simp (disch := decide) only [List.foldl_cons, List.foldl_nil, applyMove,
      part_zero, BitVec.zero_or, BitVec.zero_and, BitVec.and_or_distrib_right, separate]

private theorem update (rd : Reg) (h : rd.toNat < 31) (m : Move) (s : State) :
    eval s (lower rd m) =
      { s with pc := s.pc + 4
               regs := fun i => if i = rd.toFin then applyMove (s.regs rd.toFin) m else s.regs i } := by
  have k : (rd.toFin.val == 31) = false := by
    change (rd.toNat == 31) = false
    simp [Nat.ne_of_lt h]
  cases m <;> simp only [eval, change, lower, applyMove, part, writeReg, readReg,
    k, Bool.false_eq_true, if_false]
  all_goals rfl

private theorem state (rd : Reg) (h : rd.toNat < 31) (moves : List Move) (s : State) :
    let t := (moves.map (lower rd)).foldl eval s
    t.regs rd.toFin = moves.foldl applyMove (s.regs rd.toFin) ∧
    (∀ i, i ≠ rd.toFin → t.regs i = s.regs i) ∧ t.sp = s.sp ∧ t.flags = s.flags := by
  induction moves generalizing s with
  | nil => exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons m ms ih =>
    simp only [List.map_cons, List.foldl_cons]
    obtain ⟨value, rest, sp, flags⟩ := ih (eval s (lower rd m))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [value, update rd h]; simp
    · intro i ne
      rw [rest i ne, update rd h]
      simp [ne]
    · rw [sp, update rd h]
    · rw [flags, update rd h]

/-- Every constant fits in one to four instructions, including zero and all ones. -/
theorem length_bounds (rd : Reg) (v : Word) :
    1 ≤ (loadImm rd v).length ∧ (loadImm rd v).length ≤ 4 := by
  unfold loadImm
  split
  · simp
  · simp only [List.length_map, plan, optional]
    repeat' split
    all_goals simp

/-- At all ones the compiler switches to MOVN Rd,#0. This theorem states
only the emitted bits, since the current decoder does not model MOVN. -/
theorem all_ones (rd : Reg) :
    loadImm rd 0xffffffffffffffff = [0x125#9 ++ 0#2 ++ 0#16 ++ rd] := by
  rw [loadImm, if_pos rfl, Layout.movn, BitVec.setWidth_setWidth_of_le _ (by decide)]
  rfl

/-- Zero is materialized by an explicit clearing move, even if Rd held
a nonzero value on entry. -/
theorem zero (rd : Reg) :
    loadImm rd 0 = [Generated.movz (rd.setWidth 32) 0 0] := by
  rw [loadImm, if_neg (by decide)]
  rfl

/-- For every supported constant, execution reconstructs the complete value
and advances PC by the exact number of emitted bytes. -/
theorem load_imm_correct (rd : Reg) (v : Word) (s : State)
    (valid : rd.toNat < 31) (supported : v ≠ 0xffffffffffffffff)
    (image : Mixed.loaded s.code s.pc (loadImm rd v)) :
    ∃ t, Mixed.run (loadImm rd v).length s = some t ∧
      t.regs rd.toFin = v ∧ (∀ i, i ≠ rd.toFin → t.regs i = s.regs i) ∧
      t.sp = s.sp ∧ t.flags = s.flags ∧ t.code = s.code ∧ t.mem = s.mem ∧
      t.pc = s.pc + BitVec.ofNat 64 (4 * (loadImm rd v).length) := by
  rw [loadImm, if_neg supported] at image ⊢
  rw [List.length_map]
  obtain ⟨ran, code, mem, pc⟩ := program_correct _ s image
  obtain ⟨value, rest, sp, flags⟩ := state rd valid (plan v) s
  exact ⟨_, ran, value.trans (evaluate _ _), rest, sp, flags, code, mem, pc⟩

end Backend.Constant
