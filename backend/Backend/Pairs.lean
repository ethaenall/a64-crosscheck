-- SPDX-License-Identifier: Apache-2.0
import Backend.Access
import Compiled.Pair

/-! All three temporal pair modes, using the pinned 64-bit pair rules.
Only LDP pre-index and STP post-index require local encoders. -/
namespace Backend.Pairs
open A64 Backend.Bridge Backend.Access Compiled.Pair

def Fits7 (u : Word) : Prop := -64 ≤ u.toInt ∧ u.toInt < 64

theorem offset (u : Word) (fit : Fits7 u) :
    pairOffset (u.setWidth 7).toNat = u * 8 := by
  unfold pairOffset
  apply congrArg (· * (8 : Word))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  unfold Fits7 BitVec.toInt at fit
  split
  · rw [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_neg, BitVec.toNat_ofNat]; omega

theorem byte_range (b : Int) :
    (∃ i : Int, -64 ≤ i ∧ i < 64 ∧ b = 8*i) ↔ -512 ≤ b ∧ b ≤ 504 ∧ b % 8 = 0 := by
  constructor
  · rintro ⟨i, _, _, _⟩; omega
  · intro h; exact ⟨b / 8, by omega⟩

def index : Mode → Fin 4
  | .offset => 2
  | .post => 1
  | .pre => 3

def encode (load : Bool) (mode : Mode) (t r n : BitVec 32) (u : Word) : BitVec 32 :=
  match load, mode with
  | false, .offset => Generated.stp_off t r n u
  | true, .offset => Generated.ldp_off t r n u
  | false, .pre => Generated.stp_pre t r n u
  | true, .post => Generated.ldp_post t r n u
  | false, .post => 0x2a2#10 ++ u.setWidth 7 ++ r.setWidth 5 ++ n.setWidth 5 ++ t.setWidth 5
  | true, .pre => 0x2a7#10 ++ u.setWidth 7 ++ r.setWidth 5 ++ n.setWidth 5 ++ t.setWidth 5

theorem decode_pair (load : Bool) (mode : Mode) (t r n : BitVec 32) (u : Word)
    (safe : mode = .offset ∨ SafeBase t r n) (diff : load → reg t ≠ reg r) :
    decode (encode load mode t r n u) =
      some ((if load then Instr.ldp else Instr.stp) (reg t) (reg r) (reg n)
        (index mode) (u.setWidth 7).toNat) := by
  cases load <;> cases mode
  · exact decode_stp_off t r n u
  · exact decode_stp_pre t r n u (safe.resolve_left (by simp))
  · exact RoundTrip.stp_post _ _ _ _ (safe.resolve_left (by simp))
  · exact decode_ldp_off t r n u (diff rfl)
  · exact RoundTrip.ldp_pre _ _ _ _ (safe.resolve_left (by simp)) (diff rfl)
  · exact decode_ldp_post t r n u (safe.resolve_left (by simp)) (diff rfl)

def action (s : State) (load : Bool) (t r : Fin 32) (a : Word) : State :=
  if load then writeReg (writeReg (nextPc s) t (read s a)) r (read s (a+8))
  else writePair (nextPc s) a (readReg s t) (readReg s r)

def effect (s : State) (load : Bool) (mode : Mode) (t r n : Fin 32) (delta : Word) : State :=
  let base := readRegSP s n
  let ptr := base + delta
  match mode with
  | .offset => action s load t r ptr
  | .pre => writeRegSP (action s load t r ptr) n ptr
  | .post => writeRegSP (action s load t r base) n ptr

private theorem exec_pair (s : State) (load : Bool) (mode : Mode) (t r n : Fin 32) (i : Nat)
    (lo : (if (index mode).val = 1 then readRegSP s n else readRegSP s n + pairOffset i).toNat
      < Mixed.limit) :
    exec s ((if load then Instr.ldp else Instr.stp) t r n (index mode) i) =
      effect s load mode t r n (pairOffset i) := by
  let base := readRegSP s n
  have identity (x : Word) (h : x.toNat < Mixed.limit) : slot x 0 = x := by
    have z : x + pairOffset 0 = x := BitVec.add_zero _
    exact (slotLow x 0 (by rw [z]; exact h)).trans z
  let addr := if (index mode).val = 1 then base else base + pairOffset i
  have norm : slot addr 0 = addr := identity addr lo
  have raw : exec s ((if load then Instr.ldp else Instr.stp) t r n (index mode) i) =
      if (index mode).val = 2 then action s load t r (slot addr 0)
      else writeRegSP (action s load t r (slot addr 0)) n (base + pairOffset i) := by
    have z : addr + pairOffset 0 = addr := BitVec.add_zero _
    unfold slot
    rw [z]
    cases load <;> cases mode <;> rfl
  rw [raw, norm]
  cases mode <;> rfl

theorem step_pair (s : State) (load : Bool) (mode : Mode) (t r n : BitVec 32) (u : Word)
    (safe : mode = .offset ∨ SafeBase t r n) (diff : load → reg t ≠ reg r) (fit : Fits7 u)
    (lo : (if (index mode).val = 1 then readRegSP s (reg n)
      else readRegSP s (reg n) + u * 8).toNat < Mixed.limit)
    (fetch : s.code s.pc.toNat = some (encode load mode t r n u)) :
    A64.step s = some (effect s load mode (reg t) (reg r) (reg n) (u * 8)) := by
  simp only [A64.step, fetch, decode_pair load mode t r n u safe diff]
  rw [exec_pair _ _ _ _ _ _ _ (by rw [offset u fit]; exact lo), offset u fit]

end Backend.Pairs
