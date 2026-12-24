-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Rattle's buf.rt and lib.rt, copyright 2026 Anthropic PBC.
import Backend.Arithmetic

/-! U32Offset after symbol resolution, assuming both reserved words exist and
are patched in order. The offset and the address addition each wrap at 64 bits.
No claim about symbol lookup, buffer bounds or the surrounding linker. -/
namespace Backend.Offset
open A64 Backend.Arithmetic

private def ops (rd : Reg) (v : Word) (address : Bool) : List Op :=
  [.movZ rd (v.setWidth 16) 0, .movK rd ((v >>> 16).setWidth 16) 1] ++
    if address then [.add rd 27 rd] else []

/-- The guard in lib.rt checks the wrapped sum, including a possible carry out. -/
def fixup (rd : Reg) (target addend : Word) (address : Bool) : Option (List (BitVec 32)) :=
  let v := target + addend
  if v.toNat > 0xffffffff then none else some ((ops rd v address).map emit)

theorem rejected_iff (rd : Reg) (target addend : Word) (address : Bool) :
    fixup rd target addend address = none ↔
      2^32 ≤ (target.toNat + addend.toNat) % 2^64 := by
  simp only [fixup, BitVec.toNat_add]
  split <;> simp_all <;> omega

/-- With no 64-bit overflow, the guard tests the mathematical sum. -/
theorem no_wrap (rd : Reg) (target addend : Word) (address : Bool)
    (fits : target.toNat + addend.toNat < 2^64) :
    fixup rd target addend address = none ↔ 2^32 ≤ target.toNat + addend.toNat := by
  rw [rejected_iff, Nat.mod_eq_of_lt fits]

/-- A zero high halfword is still patched into the second instruction. -/
theorem linked (rd : Reg) (target addend : Word) (address : Bool)
    (fits : (target + addend).toNat < 2^32) :
    let v := target + addend
    fixup rd target addend address = some
      ([Generated.movz (rd.setWidth 32) ((v.setWidth 16).setWidth 32) 0,
        Generated.movk (rd.setWidth 32) (((v >>> 16).setWidth 16).setWidth 32) 1] ++
        if address then [Generated.add_reg (rd.setWidth 32) 27 (rd.setWidth 32)] else []) := by
  rw [fixup]
  dsimp only
  rw [if_neg (by omega)]
  cases address <;> rfl

private theorem halves (v : Word) (fits : v.toNat < 2^32) :
    (((v.setWidth 16).setWidth 64 &&& ~~~(0xffff#64 <<< 16)) |||
      (((v >>> 16).setWidth 16).setWidth 64 <<< 16)) = v := by
  have ext : (v.setWidth 32).setWidth 64 = v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
  conv => rhs; rw [← ext]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 64
    rcases i with _|i
    · simp
  omega

private theorem compute (rd : Reg) (s : State) (v : Word) (address : Bool)
    (valid : rd.toNat < 31) (base : address = true → rd.toFin ≠ 27)
    (fits : v.toNat < 2^32) :
    let t := (ops rd v address).foldl eval s
    t.regs rd.toFin = (if address then s.regs 27 + v else v) ∧
    (∀ i, i ≠ rd.toFin → t.regs i = s.regs i) ∧ t.sp = s.sp ∧ t.flags = s.flags := by
  have k := Nat.ne_of_lt valid
  have recon := halves v fits
  simp at recon
  cases address
  · simp [ops, eval, change, writeReg, readReg, k, recon]
    intro i h; simp [h]
  · have sep : (27 : Fin 32) ≠ rd.toFin := (base rfl).symm
    simp [ops, eval, change, writeReg, readReg, k, sep, recon]
    intro i h; simp [h]

/-- Execute either the 8-byte offset or 12-byte address sequence. The address
form must leave X27 available as the original image base until the ADD. -/
theorem fixup_correct (rd : Reg) (target addend : Word) (address : Bool)
    (s : State) (words : List (BitVec 32)) (valid : rd.toNat < 31)
    (base : address = true → rd.toFin ≠ 27)
    (patched : fixup rd target addend address = some words)
    (image : Mixed.loaded s.code s.pc words) :
    let v := target + addend
    v.toNat < 2^32 ∧ words.length = (if address then 3 else 2) ∧
    ∃ t, Mixed.run words.length s = some t ∧
      t.regs rd.toFin = (if address then s.regs 27 + v else v) ∧
      (∀ i, i ≠ rd.toFin → t.regs i = s.regs i) ∧
      (rd.toFin ≠ 27 → t.regs 27 = s.regs 27) ∧
      t.sp = s.sp ∧ t.flags = s.flags ∧ t.code = s.code ∧ t.mem = s.mem ∧
      t.pc = s.pc + (if address then 12 else 8) := by
  simp only [fixup] at patched
  split at patched
  · contradiction
  · have fits : (target + addend).toNat < 2^32 := by omega
    have eq := Option.some.inj patched
    subst words
    rw [List.length_map]
    obtain ⟨ran, code, mem, pc⟩ := program_correct _ s image
    obtain ⟨value, rest, sp, flags⟩ := compute rd s _ address valid base fits
    refine ⟨fits, ?_, _, ran, value, rest, fun h => rest 27 h.symm, sp, flags, code, mem, ?_⟩
    · cases address <;> rfl
    · rw [pc]
      cases address <;> rfl

end Backend.Offset
