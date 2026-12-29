-- SPDX-License-Identifier: Apache-2.0
import A64

/-! Prove the shared A64 decoder recognizes the compiler's instruction formats.
Use the real decoder on concatenated fields. No enumeration of register tuples
or immediate values is needed. -/
namespace Backend.RoundTrip
open A64

private theorem readField {n : Nat} (w : BitVec n) (hi lo : Nat) :
    field w.toNat hi lo = (w.extractLsb' lo (hi - lo + 1)).toNat := by
  rw [field, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem reg (r : BitVec 5) : mkFin r.toNat 32 = some r.toFin := by
  unfold mkFin
  rw [dif_pos r.isLt]
  rfl

private theorem cond (r : BitVec 4) : mkFin r.toNat 16 = some r.toFin := by
  unfold mkFin
  rw [dif_pos r.isLt]
  rfl

private theorem hw (r : BitVec 2) : mkFin r.toNat 4 = some r.toFin := by
  unfold mkFin
  rw [dif_pos r.isLt]
  rfl

local macro "decode_fields" : tactic =>
  `(tactic| simp +ground (disch := decide) only [decode, readField,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, reg, cond, hw, if_true, if_false,
    Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true])

-- Register arithmetic and logic.
theorem add_reg (rd rn rm : BitVec 5) :
    decode (0x458#11 ++ rm ++ 0#6 ++ rn ++ rd) =
      some (.addReg rd.toFin rn.toFin rm.toFin 0) := by
  decode_fields

theorem sub_reg (rd rn rm : BitVec 5) :
    decode (0x658#11 ++ rm ++ 0#6 ++ rn ++ rd) =
      some (.subReg rd.toFin rn.toFin rm.toFin 0) := by
  decode_fields

theorem adds_reg (rd rn rm : BitVec 5) :
    decode (0x558#11 ++ rm ++ 0#6 ++ rn ++ rd) =
      some (.addsReg rd.toFin rn.toFin rm.toFin 0) := by
  decode_fields

theorem subs_reg (rd rn rm : BitVec 5) :
    decode (0x758#11 ++ rm ++ 0#6 ++ rn ++ rd) =
      some (.subsReg rd.toFin rn.toFin rm.toFin 0) := by
  decode_fields

theorem and_reg (rd rn rm : BitVec 5) :
    decode (0x450#11 ++ rm ++ 0#6 ++ rn ++ rd) =
      some (.andReg rd.toFin rn.toFin rm.toFin 0) := by
  decode_fields

theorem orr_reg (rd rn rm : BitVec 5) :
    decode (0x550#11 ++ rm ++ 0#6 ++ rn ++ rd) =
      some (.orrReg rd.toFin rn.toFin rm.toFin 0) := by
  decode_fields

theorem eor_reg (rd rn rm : BitVec 5) :
    decode (0x650#11 ++ rm ++ 0#6 ++ rn ++ rd) =
      some (.eorReg rd.toFin rn.toFin rm.toFin 0) := by
  decode_fields

theorem add_imm (rd rn : BitVec 5) (imm : BitVec 12) :
    decode (0x244#10 ++ imm ++ rn ++ rd) = some (.addImm rd.toFin rn.toFin imm.toNat) := by
  decode_fields

theorem sub_imm (rd rn : BitVec 5) (imm : BitVec 12) :
    decode (0x344#10 ++ imm ++ rn ++ rd) = some (.subImm rd.toFin rn.toFin imm.toNat) := by
  decode_fields

theorem adds_imm (rd rn : BitVec 5) (imm : BitVec 12) :
    decode (0x2c4#10 ++ imm ++ rn ++ rd) = some (.addsImm rd.toFin rn.toFin imm.toNat) := by
  decode_fields

theorem subs_imm (rd rn : BitVec 5) (imm : BitVec 12) :
    decode (0x3c4#10 ++ imm ++ rn ++ rd) = some (.subsImm rd.toFin rn.toFin imm.toNat) := by
  decode_fields

theorem ldr_uoff (rd rn : BitVec 5) (imm : BitVec 12) :
    decode (0x3e5#10 ++ imm ++ rn ++ rd) = some (.ldr rd.toFin rn.toFin imm.toNat) := by
  decode_fields

theorem str_uoff (rd rn : BitVec 5) (imm : BitVec 12) :
    decode (0x3e4#10 ++ imm ++ rn ++ rd) = some (.str rd.toFin rn.toFin imm.toNat) := by
  decode_fields

theorem add_sp_reg (rd rn rm : BitVec 5) :
    decode (0x459#11 ++ rm ++ 3#3 ++ 0#3 ++ rn ++ rd) =
      some (.addExt rd.toFin rn.toFin rm.toFin 3 0) := by
  decode_fields

theorem sub_sp_reg (rd rn rm : BitVec 5) :
    decode (0x659#11 ++ rm ++ 3#3 ++ 0#3 ++ rn ++ rd) =
      some (.subExt rd.toFin rn.toFin rm.toFin 3 0) := by
  decode_fields

theorem movz (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode (0x1a5#9 ++ hw ++ imm16 ++ rd) = some (.movZ rd.toFin imm16.toNat hw.toFin) := by
  decode_fields

theorem movk (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode (0x1e5#9 ++ hw ++ imm16 ++ rd) = some (.movK rd.toFin imm16.toNat hw.toFin) := by
  decode_fields

-- The low 26 bits are the entire word displacement.
private theorem branchFields (op : BitVec 6) (words : BitVec 26) :
    field (op ++ words).toNat 31 26 = op.toNat ∧
    field (op ++ words).toNat 25 0 = words.toNat := by
  constructor
  · rw [readField, BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact congrArg BitVec.toNat (BitVec.extractLsb'_eq_self (x := op))
  · rw [readField, BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    exact congrArg BitVec.toNat (BitVec.extractLsb'_eq_self (x := words))

theorem b_rel (words : BitVec 26) :
    decode (5#6 ++ words) = some (.b words.toNat) := by
  obtain ⟨high, low⟩ := branchFields 5#6 words
  rw [decode]
  dsimp only
  rw [high, low]
  rfl

theorem bl_rel (words : BitVec 26) :
    decode (37#6 ++ words) = some (.bl words.toNat) := by
  obtain ⟨high, low⟩ := branchFields 37#6 words
  rw [decode]
  dsimp only
  rw [high, low]
  rfl

theorem b_cond (c : BitVec 4) (words : BitVec 19) :
    decode (0x54#8 ++ words ++ 0#1 ++ c) = some (.bCond c.toFin words.toNat) := by
  decode_fields

theorem cbz (rt : BitVec 5) (words : BitVec 19) :
    decode (0xb4#8 ++ words ++ rt) = some (.cbz rt.toFin words.toNat) := by
  decode_fields

theorem cbnz (rt : BitVec 5) (words : BitVec 19) :
    decode (0xb5#8 ++ words ++ rt) = some (.cbnz rt.toFin words.toNat) := by
  decode_fields

theorem ret : decode 0xd65f03c0 = some (.ret 30) := by decide

-- The decoder rejects overlapping writeback registers, and LDP also
-- requires different destination fields.
theorem stp_off (rt rt2 rn : BitVec 5) (off : BitVec 7) :
    decode (0x2a4#10 ++ off ++ rt2 ++ rn ++ rt) =
      some (.stp rt.toFin rt2.toFin rn.toFin 2 off.toNat) := by
  decode_fields

theorem ldp_off (rt rt2 rn : BitVec 5) (off : BitVec 7) (diff : rt.toFin ≠ rt2.toFin) :
    decode (0x2a5#10 ++ off ++ rt2 ++ rn ++ rt) =
      some (.ldp rt.toFin rt2.toFin rn.toFin 2 off.toNat) := by
  decode_fields
  simp [diff]

theorem stp_pre (rt rt2 rn : BitVec 5) (off : BitVec 7)
    (safe : rn.toNat = 31 ∨ (rt.toFin ≠ rn.toFin ∧ rt2.toFin ≠ rn.toFin)) :
    decode (0x2a6#10 ++ off ++ rt2 ++ rn ++ rt) =
      some (.stp rt.toFin rt2.toFin rn.toFin 3 off.toNat) := by
  decode_fields
  rcases safe with h | ⟨h1, h2⟩
  · simp [h]
  · simp [h1, h2]

theorem ldp_post (rt rt2 rn : BitVec 5) (off : BitVec 7)
    (safe : rn.toNat = 31 ∨ (rt.toFin ≠ rn.toFin ∧ rt2.toFin ≠ rn.toFin)) (diff : rt.toFin ≠ rt2.toFin) :
    decode (0x2a3#10 ++ off ++ rt2 ++ rn ++ rt) =
      some (.ldp rt.toFin rt2.toFin rn.toFin 1 off.toNat) := by
  decode_fields
  rcases safe with h | ⟨h1, h2⟩
  · simp [h, diff]
  · simp [h1, h2, diff]

theorem stp_post (rt rt2 rn : BitVec 5) (off : BitVec 7)
    (safe : rn.toNat = 31 ∨ (rt.toFin ≠ rn.toFin ∧ rt2.toFin ≠ rn.toFin)) :
    decode (0x2a2#10 ++ off ++ rt2 ++ rn ++ rt) =
      some (.stp rt.toFin rt2.toFin rn.toFin 1 off.toNat) := by
  decode_fields
  rcases safe with h | ⟨h1, h2⟩
  · simp [h]
  · simp [h1, h2]

theorem ldp_pre (rt rt2 rn : BitVec 5) (off : BitVec 7)
    (safe : rn.toNat = 31 ∨ (rt.toFin ≠ rn.toFin ∧ rt2.toFin ≠ rn.toFin)) (diff : rt.toFin ≠ rt2.toFin) :
    decode (0x2a7#10 ++ off ++ rt2 ++ rn ++ rt) =
      some (.ldp rt.toFin rt2.toFin rn.toFin 3 off.toNat) := by
  decode_fields
  rcases safe with h | ⟨h1, h2⟩
  · simp [h, diff]
  · simp [h1, h2, diff]

/-- The Mac encoder lacks test-bit branches. Encode b5 in bit 31,
separately from b40 in bits 23:19. The shared decoder implements both. -/
def testBit (nz : Bool) (rt : BitVec 5) (bit : Fin 64) (words : Word) : BitVec 32 :=
  let tag : BitVec 8 := if bit.val < 32 then (if nz then 0x37 else 0x36)
                          else (if nz then 0xb7 else 0xb6)
  tag ++ BitVec.ofNat 5 bit.val ++ words.setWidth 14 ++ rt

theorem decode_testBit (nz : Bool) (rt : BitVec 5) (bit : Fin 64) (words : Word) :
    decode (testBit nz rt bit words) = some
      (if nz then .tbnz rt.toFin bit (words.setWidth 14).toNat
       else .tbz rt.toFin bit (words.setWidth 14).toNat) := by
  have mk (x : Nat) (h : x = bit.val) : mkFin x 64 = some bit := by
    rw [h, mkFin, dif_pos bit.isLt]
  unfold testBit
  cases nz <;> split <;> simp only [if_true, Bool.false_eq_true, if_false] <;> decode_fields
  all_goals rw [mk _ (by rw [BitVec.toNat_ofNat]; omega)]
  all_goals rfl

end Backend.RoundTrip
