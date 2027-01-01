-- SPDX-License-Identifier: Apache-2.0
import Backend.Extra
import Backend.Labels
import Mixed.Frame

/-! PC-relative label addresses and register calls in buf.rt. ADR encodes a
signed byte count, including the two low bits separated from the high 19.
For a bound label the compiler scales the word displacement by four. -/
namespace Backend.Indirect
open A64 Backend.Bridge Backend.Labels

def Fits21 (bytes : Word) : Prop := -(2^20) ≤ bytes.toInt ∧ bytes.toInt < 2^20

theorem recover (bytes : Word) (fit : Fits21 bytes) :
    (bytes.setWidth 21).signExtend 64 = bytes := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  unfold Fits21 BitVec.toInt at *
  rw [BitVec.toNat_setWidth]
  split <;> split <;> omega

theorem step_adr (s : State) (d : BitVec 32) (bytes : Word) (fit : Fits21 bytes)
    (word : s.code s.pc.toNat = some (Generated.adr d bytes)) :
    Extra.step s = some (writeReg (nextPc s) (reg d) (s.pc + bytes)) := by
  rw [Extra.fetched (Extra.decode_adr d bytes) word, Extra.execute, recover bytes fit]

/-- The final write at this site wins. Earlier patches may overlap it.
Any later branch patches must leave this address materialization alone. -/
theorem resolve_adr (base site target : Nat) (rd : BitVec 32)
    (buffer : Array (BitVec 32)) (later : List Patch)
    (last : site ∉ later.map Patch.site) (inside : site < buffer.size)
    (aligned : base % 4 = 0) (fits : base + 4 * buffer.size ≤ 2^64)
    (hs : site < 2^63) (ht : target < 2^63)
    (range : -(2^18) ≤ (target : Int) - site ∧ (target : Int) - site < 2^18)
    (s : State) (pc : s.pc = address base site)
    (image : s.code = Mixed.imageAt base (resolve later
      (buffer.setIfInBounds site (Generated.adr rd (delta site target * 4))))) :
    Extra.step s = some (writeReg (nextPc s) (reg rd) (address base target)) := by
  have fit : Fits21 (delta site target * 4) := by
    have h := signed_delta site target hs ht
    unfold Fits21 BitVec.toInt at *
    rw [BitVec.toNat_mul, show (4 : Word).toNat = 4 from rfl]
    split <;> omega
  have addr : s.pc + delta site target * 4 = address base target := by
    rw [pc, address, address, Nat.mul_comm 4 site, Nat.mul_comm 4 target,
      BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_mul,
      BitVec.add_assoc, BitVec.ofNat_eq_ofNat (n := 64) (i := 4),
      ← BitVec.add_mul, BitVec.add_comm _ (delta site target), delta, BitVec.sub_add_cancel]
  rw [← addr]
  apply step_adr s rd _ fit
  have atPC : s.pc.toNat = base + 4 * site := by
    rw [pc, address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ok : (base + 4 * site) % 4 = 0 := by omega
  rw [image, atPC, Mixed.imageAt]
  simp [ok, untouched later _ site last, inside]

private theorem target (s : State) (n : Fin 32) (lo : (readReg s n).toNat < Mixed.limit) :
    exec s (.ret n) = {s with pc := readReg s n} := by
  have h := Mixed.ret {s with regs := fun _ => readReg s n} lo
  have eq : (exec s (.ret n)).pc = readReg s n := congrArg State.pc h
  exact congrArg (fun pc => {s with pc := pc}) eq

theorem step_br (s : State) (n : BitVec 32) (lo : (readReg s (reg n)).toNat < Mixed.limit)
    (word : s.code s.pc.toNat = some (Generated.br n)) :
    Extra.step s = some {s with pc := readReg s (reg n)} := by
  rw [Extra.fetched (Extra.decode_br n) word, Extra.execute, target s _ lo]
  rfl

/-- Read the target before writing X30, including when Rn itself is X30. -/
theorem step_blr (s : State) (n : BitVec 32) (lo : (readReg s (reg n)).toNat < Mixed.limit)
    (word : s.code s.pc.toNat = some (Generated.blr n)) :
    Extra.step s = some { s with
      pc := readReg s (reg n)
      regs := fun i => if i = 30 then s.pc + 4 else s.regs i } := by
  rw [Extra.fetched (Extra.decode_blr n) word, Extra.execute, target s _ lo]
  rfl

theorem blr_ret (s : State) (n : BitVec 32) (lo : (readReg s (reg n)).toNat < Mixed.limit)
    (_link : (s.pc + 4).toNat < Mixed.limit)
    (call : s.code s.pc.toNat = some (Generated.blr n))
    (callee : s.code (readReg s (reg n)).toNat = some Generated.RET) :
    Extra.run 2 s = some {s with
      pc := s.pc + 4
      regs := fun i => if i = 30 then s.pc + 4 else s.regs i } := by
  let t := {s with
            pc := readReg s (reg n)
            regs := fun i => if i = 30 then s.pc + 4 else s.regs i}
  have word : t.code t.pc.toNat = some Generated.RET := callee
  have back : A64.step t = some {t with pc := t.regs 30} := by
    simp only [A64.step, word, decode_RET, Mixed.ret t _link]
  rw [Extra.run, step_blr s n lo call]
  change Extra.run 1 t = _
  rw [Extra.run, Extra.step_of_shared back]
  rfl

end Backend.Indirect
