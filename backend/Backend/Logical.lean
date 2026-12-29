-- SPDX-License-Identifier: Apache-2.0
import Backend.Bridge
import Mixed.Flags

namespace Backend.Logical
open A64 Backend.Bridge

structure Op where
  opc : BitVec 2
  shift : BitVec 2
  invert : BitVec 1
  d : Fin 32
  n : Fin 32
  m : Fin 32
  count : BitVec 6

def encode (op sh : BitVec 2) (inv : BitVec 1) (d n m : BitVec 32) (k : BitVec 6) :=
  1#1 ++ op ++ 10#5 ++ sh ++ inv ++ m.setWidth 5 ++ k ++ n.setWidth 5 ++ d.setWidth 5

def parse (w : BitVec 32) : Option Op :=
  if w.extractLsb' 31 1 == 1 && w.extractLsb' 24 5 == 10 then
    some ⟨w.extractLsb' 29 2, w.extractLsb' 22 2, w.extractLsb' 21 1,
          (w.extractLsb' 0 5).toFin, (w.extractLsb' 5 5).toFin,
          (w.extractLsb' 16 5).toFin, w.extractLsb' 10 6⟩
  else none

def shifted (sh : BitVec 2) (k : BitVec 6) (y : Word) :=
  if sh == 0 then y <<< k.toNat else if sh == 1 then y >>> k.toNat
  else if sh == 2 then y.sshiftRight k.toNat else y.rotateRight k.toNat

def combine (op : BitVec 2) (x y : Word) :=
  if op == 1 then x ||| y else if op == 2 then x ^^^ y else x &&& y

def result (s : State) (op : BitVec 2) (d : Fin 32) (v : Word) :=
  let t := if op == 3 then { nextPc s with flags := ⟨v.msb, v == 0, false, false⟩ } else nextPc s
  writeReg t d v

def execute (s : State) (o : Op) : State :=
  let y := shifted o.shift o.count (readReg s o.m)
  result s o.opc o.d (combine o.opc (readReg s o.n) (if o.invert == 1 then ~~~y else y))

def step (s : State) := (s.code s.pc.toNat >>= parse).map (execute s)

local macro "logicFields" : tactic =>
  `(tactic| simp +ground (disch := decide) only [parse, reg,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.and_true])

theorem decode_shifted (op sh : BitVec 2) (inv : BitVec 1) (d n m : BitVec 32) (k : BitVec 6) :
    parse (encode op sh inv d n m k) = some ⟨op, sh, inv, reg d, reg n, reg m, k⟩ := by
  unfold encode
  logicFields

/-- Opc 0..3 selects AND, ORR, EOR, ANDS or BIC, ORN, EON, BICS.
Inversion comes after the shift, including for ASR and ROR. -/
theorem step_shifted (s : State) (op sh : BitVec 2) (inv : BitVec 1)
    (d n m : BitVec 32) (k : BitVec 6)
    (h : s.code s.pc.toNat = some (encode op sh inv d n m k)) :
    let y := shifted sh k (readReg s (reg m))
    step s = some (result s op (reg d)
      (combine op (readReg s (reg n)) (if inv == 1 then ~~~y else y))) := by
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_shifted, Option.map_some, execute]

theorem pinned (d n m : BitVec 32) :
    Generated.and_reg d n m = encode 0 0 0 d n m 0 ∧
    Generated.orr_reg d n m = encode 1 0 0 d n m 0 ∧
    Generated.eor_reg d n m = encode 2 0 0 d n m 0 ∧
    Generated.mvn_reg d m = encode 1 0 1 d 31 m 0 := by
  rw [Layout.and_reg, Layout.orr_reg, Layout.eor_reg, Layout.mvn_reg]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem step_mvn (s : State) (d m : BitVec 32)
    (h : s.code s.pc.toNat = some (Generated.mvn_reg d m)) :
    step s = some (writeReg (nextPc s) (reg d) (~~~readReg s (reg m))) := by
  rw [(pinned d 0 m).2.2.2] at h
  rw [step_shifted s _ _ _ _ _ _ _ h]
  change some (writeReg (nextPc s) (reg d) (0#64 ||| ~~~(readReg s (reg m) <<< 0))) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

-- Use the shared decoder and execution rules for every 64-bit extended operand.
inductive Arith where
  | add | sub | adds | subs

def ext (op : Arith) (d n m : BitVec 5) (option amount : BitVec 3) :=
  let tag := match op with
    | .add => 0x459#11 | .sub => 0x659#11 | .adds => 0x559#11 | .subs => 0x759#11
  tag ++ m ++ option ++ amount ++ n ++ d

def instr (op : Arith) (d n m : Fin 32) (opt : Fin 8) (k : Nat) : Instr :=
  match op with
  | .add => .addExt d n m opt k
  | .sub => .subExt d n m opt k
  | .adds => .addsExt d n m opt k
  | .subs => .subsExt d n m opt k

private theorem field_bits {n : Nat} (w : BitVec n) (hi lo : Nat) :
    field w.toNat hi lo = (w.extractLsb' lo (hi - lo + 1)).toNat := by
  rw [field, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem mk {n : Nat} (x : BitVec n) : mkFin x.toNat (2^n) = some x.toFin := by
  unfold mkFin
  rw [dif_pos x.isLt]
  rfl

set_option maxHeartbeats 1000000 in
theorem decode_extended (op : Arith) (d n m : BitVec 5) (o k : BitVec 3) (valid : k.toNat ≤ 4) :
    decode (ext op d n m o k) = some (instr op d.toFin n.toFin m.toFin o.toFin k.toNat) := by
  have reg5 (x : BitVec 5) : mkFin x.toNat 32 = some x.toFin := mk x
  have opt3 : mkFin o.toNat 8 = some o.toFin := mk o
  cases op <;> simp +ground (disch := decide) only [ext, instr, decode, field_bits, reg5, opt3,
    valid, decide_true, BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.and_true]

theorem step_extended (s : State) (op : Arith) (d n m : BitVec 5) (o k : BitVec 3)
    (valid : k.toNat ≤ 4) (h : s.code s.pc.toNat = some (ext op d n m o k)) :
    let x := readRegSP s n.toFin
    let y := extendReg (readReg s m.toFin) o.toFin k.toNat
    A64.step s = some (match op with
      | .add => writeRegSP (nextPc s) d.toFin (x + y)
      | .sub => writeRegSP (nextPc s) d.toFin (x - y)
      | .adds => writeReg {nextPc s with flags := Mixed.plusFlags x y} d.toFin (x + y)
      | .subs => writeReg {nextPc s with flags := Mixed.minusFlags x y} d.toFin (x - y)) := by
  cases op <;> simp only [A64.step, h, decode_extended _ d n m o k valid,
    instr, exec, Mixed.plus_correct, Mixed.minus_correct]

end Backend.Logical
