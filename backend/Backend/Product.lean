-- SPDX-License-Identifier: Apache-2.0
import Backend.Bridge

namespace Backend.Product
open A64 Backend.Bridge

inductive Op where
  | accumulate (sub : Bool) (d n m a : Fin 32)
  | high (signed : Bool) (d n m : Fin 32)
  | long (signed : Bool) (d n m : Fin 32)

def parse (w : BitVec 32) : Option Op :=
  let tag := w.extractLsb' 21 11
  let d := (w.extractLsb' 0 5).toFin
  let n := (w.extractLsb' 5 5).toFin
  let m := (w.extractLsb' 16 5).toFin
  if tag == 0x4d8 then
    some (.accumulate (w.extractLsb' 15 1 == 1) d n m (w.extractLsb' 10 5).toFin)
  else if w.extractLsb' 10 6 != 31 then none
  else if tag == 0x4da || tag == 0x4de then some (.high (tag == 0x4da) d n m)
  else if tag == 0x4d9 || tag == 0x4dd then some (.long (tag == 0x4d9) d n m)
  else none

def high (signed : Bool) (x y : Word) : Word :=
  let widen := fun v : Word => if signed then v.signExtend 128 else v.setWidth 128
  (widen x * widen y).extractLsb' 64 64

def widen32 (signed : Bool) (x : Word) : Word :=
  if signed then (x.setWidth 32).signExtend 64 else (x.setWidth 32).setWidth 64

def execute (s : State) : Op → State
  | .accumulate sub d n m a =>
    let p := readReg s n * readReg s m
    writeReg (nextPc s) d (if sub then readReg s a - p else readReg s a + p)
  | .high signed d n m => writeReg (nextPc s) d (high signed (readReg s n) (readReg s m))
  | .long signed d n m => writeReg (nextPc s) d
      (widen32 signed (readReg s n) * widen32 signed (readReg s m))

def step (s : State) := (s.code s.pc.toNat >>= parse).map (execute s)

-- MADD and the widening aliases are local. MUL is MADD with Ra = XZR.
def madd (d n m a : BitVec 32) :=
  0x4d8#11 ++ m.setWidth 5 ++ 0#1 ++ a.setWidth 5 ++ n.setWidth 5 ++ d.setWidth 5

def mull (signed : Bool) (d n m : BitVec 32) :=
  (if signed then 0x4d9#11 else 0x4dd#11) ++ m.setWidth 5 ++ 31#6 ++ n.setWidth 5 ++ d.setWidth 5

def mulh (signed : Bool) := if signed then Generated.smulh else Generated.umulh

local macro "unpackProduct" : tactic =>
  `(tactic| simp +ground (disch := decide) only [parse, reg,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true])

theorem decode_mul (d n m : BitVec 32) :
    parse (Generated.mul d n m) = some (.accumulate false (reg d) (reg n) (reg m) 31) := by
  rw [Layout.mul]
  unpackProduct

theorem decode_madd (d n m a : BitVec 32) :
    parse (madd d n m a) = some (.accumulate false (reg d) (reg n) (reg m) (reg a)) := by
  unfold madd
  unpackProduct

theorem decode_msub (d n m a : BitVec 32) :
    parse (Generated.msub d n m a) = some (.accumulate true (reg d) (reg n) (reg m) (reg a)) := by
  rw [Layout.msub]
  unpackProduct

theorem decode_high (b : Bool) (d n m : BitVec 32) :
    parse (mulh b d n m) = some (.high b (reg d) (reg n) (reg m)) := by
  cases b <;> simp only [mulh, if_true, if_false, Bool.false_eq_true,
    Layout.smulh, Layout.umulh] <;> unpackProduct

theorem decode_long (b : Bool) (d n m : BitVec 32) :
    parse (mull b d n m) = some (.long b (reg d) (reg n) (reg m)) := by
  cases b <;> unfold mull <;> unpackProduct

theorem step_mul (s : State) (d n m : BitVec 32)
    (h : s.code s.pc.toNat = some (Generated.mul d n m)) :
    step s = some (writeReg (nextPc s) (reg d) (readReg s (reg n) * readReg s (reg m))) := by
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_mul, Option.map_some,
    execute, Bool.false_eq_true, if_false, show readReg s 31 = 0#64 from rfl, BitVec.zero_add]

theorem step_accumulate (s : State) (sub : Bool) (d n m a : BitVec 32)
    (h : s.code s.pc.toNat = some ((if sub then Generated.msub else madd) d n m a)) :
    let p := readReg s (reg n) * readReg s (reg m)
    let v := readReg s (reg a)
    step s = some (writeReg (nextPc s) (reg d) (if sub then v - p else v + p)) := by
  cases sub <;> simp only [step, h, if_true, if_false, Bool.false_eq_true, Option.bind_eq_bind,
    Option.bind_some, decode_msub, decode_madd, Option.map_some, execute]

theorem step_long (s : State) (b : Bool) (d n m : BitVec 32)
    (h : s.code s.pc.toNat = some (mull b d n m)) :
    step s = some (writeReg (nextPc s) (reg d)
      (widen32 b (readReg s (reg n)) * widen32 b (readReg s (reg m)))) := by
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_long, Option.map_some, execute]

theorem step_high (s : State) (b : Bool) (d n m : BitVec 32)
    (h : s.code s.pc.toNat = some (mulh b d n m)) :
    step s = some (writeReg (nextPc s) (reg d)
      (high b (readReg s (reg n)) (readReg s (reg m)))) := by
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_high, Option.map_some, execute]

theorem full_product (b : Bool) (x y : Word) :
    high b x y ++ (x * y) =
      if b then BitVec.ofInt 128 (x.toInt * y.toInt) else BitVec.ofNat 128 (x.toNat * y.toNat) := by
  let widen := fun v : Word => if b then v.signExtend 128 else v.setWidth 128
  let p := widen x * widen y
  have low : p.extractLsb' 0 64 = x * y := by
    change p.setWidth 64 = _
    rw [show p = widen x * widen y from rfl, BitVec.setWidth_mul _ _ (by decide)]
    have cut (v : Word) : (widen v).setWidth 64 = v := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases b <;> simp only [widen, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
        Bool.false_eq_true, if_false, if_true, hi, show i < 128 by omega, decide_true, Bool.true_and]
    rw [cut, cut]
  have both : high b x y ++ p.extractLsb' 0 64 = p := by
    exact (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := p) (start₁ := 0) (len₁ := 64) (start₂ := 64) (len₂ := 64) rfl).trans BitVec.extractLsb'_eq_self
  rw [← low, both]
  cases b
  · rw [BitVec.ofNat_mul]
    have up (z : Word) : z.setWidth 128 = BitVec.ofNat 128 z.toNat := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    rw [← up, ← up]; rfl
  · rw [BitVec.ofInt_mul]; rfl

end Backend.Product
