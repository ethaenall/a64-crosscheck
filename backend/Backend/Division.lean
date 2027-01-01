-- SPDX-License-Identifier: Apache-2.0
import Backend.Extra

/-! The 64-bit remainder sequence from ops.rt. The compiler branches to the
panic path on zero before the pair. The machine instructions themselves
are total, even on zero and signed overflow. -/
namespace Backend.Division
open A64 Backend.Extra

theorem unsigned_msub (x y : Word) :
    x - (x / y) * y = BitVec.ofNat 64 (x.toNat % y.toNat) := by
  have eq := congrArg (BitVec.ofNat 64) (Nat.mod_add_div x.toNat y.toNat)
  rw [Nat.mul_comm, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.ofNat_toNat] at eq
  rw [BitVec.sub_eq_iff_eq_add, BitVec.udiv_def]
  exact eq.symm

theorem signed_msub (x y : Word) :
    x - x.sdiv y * y = BitVec.ofInt 64 (x.toInt.tmod y.toInt) := by
  have eq := congrArg (BitVec.ofInt 64) (Int.tmod_add_tdiv_mul x.toInt y.toInt)
  rw [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt] at eq
  have quotient : x.sdiv y = BitVec.ofInt 64 (x.toInt.tdiv y.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]
  rw [BitVec.sub_eq_iff_eq_add, quotient]
  exact eq.symm

theorem step_binary (s : State) (op : Binary) (d n m : BitVec 32)
    (fetch : s.code s.pc.toNat = some (encodeBinary op d n m)) :
    Extra.step s = some (writeReg (nextPc s) (Bridge.reg d)
      (binary op (readReg s (Bridge.reg n)) (readReg s (Bridge.reg m)))) :=
  fetched (decode_binary op d n m) fetch

def pair (signed : Bool) : List (BitVec 32) :=
  [encodeBinary (if signed then .sdiv else .udiv) 2 0 1, Generated.msub 0 2 1 0]

def quotient (signed : Bool) (x y : Word) : Word :=
  if signed then x.sdiv y else x / y

def remainder (signed : Bool) (x y : Word) : Word :=
  if signed then BitVec.ofInt 64 (x.toInt.tmod y.toInt)
  else BitVec.ofNat 64 (x.toNat % y.toNat)

/-- X2 receives the quotient. MSUB must read the original X0 before
replacing it. Every other register, NZCV, SP, code and memory survive. -/
theorem pair_correct (s : State) (signed : Bool)
    (image : Mixed.loaded s.code s.pc (pair signed)) :
    let x := s.regs 0
    let y := s.regs 1
    Extra.run 2 s = some { s with
      pc := s.pc + 8
      regs := fun i => if i = 0 then remainder signed x y
                       else if i = 2 then quotient signed x y else s.regs i } := by
  let op : Binary := if signed then .sdiv else .udiv
  let t := writeReg (nextPc s) 2 (binary op (s.regs 0) (s.regs 1))
  have first : Extra.step s = some t := step_binary s op 2 0 1 image.1
  have second := fetched (s := t) (decode_msub 0 2 1 0) image.2.1
  rw [Extra.run, first]
  change Extra.run 1 t = _
  rw [Extra.run, second]
  change some { s with
    pc := s.pc + 4 + 4
    regs := fun i => if i = 0 then s.regs 0 - binary op (s.regs 0) (s.regs 1) * s.regs 1
                     else if i = 2 then binary op (s.regs 0) (s.regs 1) else s.regs i } = _
  rw [BitVec.add_assoc]
  cases signed
  · simp only [op, Bool.false_eq_true, if_false, binary, unsigned_msub, remainder, quotient]
    rfl
  · simp only [op, if_true, binary, signed_msub, remainder, quotient]
    rfl

theorem zero_divisor (signed : Bool) (x : Word) :
    quotient signed x 0 = 0 ∧ remainder signed x 0 = x := by
  cases signed <;> simp [quotient, remainder]

theorem signed_overflow :
    quotient true (BitVec.intMin 64) (-1) = BitVec.intMin 64 ∧
    remainder true (BitVec.intMin 64) (-1) = 0 := by decide +kernel

end Backend.Division
