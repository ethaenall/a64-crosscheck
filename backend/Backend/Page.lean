-- SPDX-License-Identifier: Apache-2.0
import Backend.Indirect

/-! ADRP is a local extension. Its immediate counts 4 KiB pages even
when the operating system uses a different translation granule. -/
namespace Backend.Page
open A64 Backend.Bridge Backend.Indirect Backend.Labels

def encode (d : BitVec 32) (pages : Word) :=
  1#1 ++ pages.setWidth 2 ++ 16#5 ++ (pages >>> 2).setWidth 19 ++ d.setWidth 5

def parse (w : BitVec 32) : Option (Fin 32 × BitVec 21) :=
  if w.extractLsb' 31 1 == 1 && w.extractLsb' 24 5 == 16 then
    some ((w.extractLsb' 0 5).toFin, w.extractLsb' 5 19 ++ w.extractLsb' 29 2)
  else none

def page (x : Word) : Word := BitVec.ofNat 64 (x.toNat / 4096) * 4096

def step (s : State) : Option State := do
  let (d, imm) ← s.code s.pc.toNat >>= parse
  return writeReg (nextPc s) d (page s.pc + imm.signExtend 64 * 4096)

theorem decode_adrp (d : BitVec 32) (pages : Word) :
    parse (encode d pages) = some (reg d, pages.setWidth 21) := by
  have join : (pages >>> 2).setWidth 19 ++ pages.setWidth 2 = pages.setWidth 21 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := pages) (start₁ := 0) (len₁ := 2) (start₂ := 2) (len₂ := 19) rfl
  simp +ground (disch := decide) only [encode, parse, reg, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_eq_self, if_true, join]

theorem step_adrp (s : State) (d : BitVec 32) (p : Word) (fit : Fits21 p)
    (h : s.code s.pc.toNat = some (encode d p)) :
    step s = some (writeReg (nextPc s) (reg d) (page s.pc + p * 4096)) := by
  simp [step, h, decode_adrp, recover p fit]

def checked (d : BitVec 32) (pc target : Word) :=
  let p := delta (pc.toNat / 4096) (target.toNat / 4096)
  if -(2^20) ≤ p.toInt ∧ p.toInt < 2^20 then some (encode d p) else none

theorem rejected (d : BitVec 32) (pc target : Word) :
    checked d pc target = none ↔
      let p : Int := (target.toNat / 4096 : Nat) - (pc.toNat / 4096 : Nat)
      p < -(2^20) ∨ p ≥ 2^20 := by
  simp only [checked, signed_delta _ _ (by omega : pc.toNat / 4096 < 2^63)
    (by omega : target.toNat / 4096 < 2^63)]
  split <;> simp <;> omega

theorem resolve (s : State) (d w : BitVec 32) (target : Word)
    (ok : checked d s.pc target = some w) (h : s.code s.pc.toNat = some w) :
    step s = some (writeReg (nextPc s) (reg d) (page target)) := by
  simp only [checked] at ok
  split at ok
  · rename_i fit
    rw [← Option.some.inj ok] at h
    rw [step_adrp s d _ fit h, page, page, delta, ← BitVec.add_mul,
        BitVec.add_comm, BitVec.sub_add_cancel]
  · contradiction

theorem low_bits (x : Word) : (page x).toNat % 4096 = 0 ∧ page x + x % 4096 = x := by
  have e : (page x).toNat = x.toNat / 4096 * 4096 := by
    rw [page, BitVec.toNat_mul, BitVec.toNat_ofNat, show (4096 : Word).toNat = 4096 from rfl]
    omega
  constructor
  · rw [e]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, e, BitVec.toNat_umod, show (4096 : Word).toNat = 4096 from rfl]
  omega

theorem wrap (d : BitVec 32) :
    encode d (2^20) = encode d (-(2^20)) ∧
    encode d (-(2^20)-1) = encode d (2^20-1) := by
  constructor <;> rfl

theorem boundary :
    checked 9 0x1fff 0x2000 = some (encode 9 1) ∧
    checked 9 0x2000 0x1fff = some (encode 9 (-1)) ∧
    checked 9 0xffc 0x100000000 = none ∧
    checked 9 0x100000ffc 0 = some (encode 9 (-(2^20))) ∧
    checked 9 0x100001000 0 = none := by decide +kernel

end Backend.Page
