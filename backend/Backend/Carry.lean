-- SPDX-License-Identifier: Apache-2.0
import Backend.Bridge

namespace Backend.Carry
open A64 Backend.Bridge

inductive Shift where
  | lsl | lsr | asr | ror

inductive Op where
  | arithmetic (sub flags : Bool) (d n m : Fin 32)
  | immediate (sub : Bool) (d n : Fin 32) (imm : BitVec 12)
  | shift (op : Shift) (d n m : Fin 32)

def parse (w : BitVec 32) : Option Op :=
  let d := (w.extractLsb' 0 5).toFin
  let n := (w.extractLsb' 5 5).toFin
  let m := (w.extractLsb' 16 5).toFin
  let top := w.extractLsb' 22 10
  let tag := w.extractLsb' 21 11
  let tail := w.extractLsb' 10 6
  if top == 0x245 || top == 0x345 then some (.immediate (top == 0x345) d n (w.extractLsb' 10 12))
  else if tag == 0xd6 then
    if tail == 8 then some (.shift .lsl d n m)
    else if tail == 9 then some (.shift .lsr d n m)
    else if tail == 10 then some (.shift .asr d n m)
    else if tail == 11 then some (.shift .ror d n m)
    else none
  else if tail == 0 && w.extractLsb' 21 8 == 0xd0 && w.extractLsb' 31 1 == 1 then
    some (.arithmetic (w.extractLsb' 30 1 == 1) (w.extractLsb' 29 1 == 1) d n m)
  else none

def shift (op : Shift) (x y : Word) : BitVec 32 :=
  let v := x.setWidth 32
  let k := y.toNat % 32
  match op with
  | .lsl => v <<< k
  | .lsr => v >>> k
  | .asr => v.sshiftRight k
  | .ror => v.rotateRight k

def execute (s : State) : Op → State
  | .arithmetic sub flags d n m =>
    let x := readReg s n
    let y := if sub then ~~~readReg s m else readReg s m
    let carry := s.flags.c.toNat
    let t := if flags then {nextPc s with flags := addFlags x y carry} else nextPc s
    writeReg t d (x + y + BitVec.ofNat 64 carry)
  | .immediate sub d n i =>
    let v := i.setWidth 64 <<< 12
    let x := readRegSP s n
    writeRegSP (nextPc s) d (if sub then x - v else x + v)
  | .shift k d n m => writeReg (nextPc s) d ((shift k (readReg s n) (readReg s m)).setWidth 64)

def step (s : State) := (s.code s.pc.toNat >>= parse).map (execute s)

def emit (sub flags : Bool) :=
  if sub then (if flags then Generated.sbcs_reg else Generated.sbc_reg)
  else (if flags then Generated.adcs_reg else Generated.adc_reg)

def emitShift : Shift → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
  | .lsl => Generated.lslv32
  | .lsr => Generated.lsrv32
  | .asr => Generated.asrv32
  | .ror => Generated.rorv32

local macro "carryFields" : tactic =>
  `(tactic| simp +ground (disch := decide) only [parse, reg,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true])

theorem decode_carry (sub flags : Bool) (d n m : BitVec 32) :
    parse (emit sub flags d n m) = some (.arithmetic sub flags (reg d) (reg n) (reg m)) := by
  cases sub <;> cases flags <;> simp only [emit, if_true, if_false, Bool.false_eq_true,
    Layout.adc_reg, Layout.adcs_reg, Layout.sbc_reg, Layout.sbcs_reg] <;> carryFields

theorem decode_imm12 (sub : Bool) (d n i : BitVec 32) :
    parse ((if sub then Generated.sub_imm12 else Generated.add_imm12) d n i) =
    some (.immediate sub (reg d) (reg n) (i.setWidth 12)) := by
  cases sub <;> simp only [if_true, if_false, Bool.false_eq_true, Layout.add_imm12,
    Layout.sub_imm12] <;> carryFields

theorem decode_shift32 (k : Shift) (d n m : BitVec 32) :
    parse (emitShift k d n m) = some (.shift k (reg d) (reg n) (reg m)) := by
  cases k <;> simp only [emitShift, Layout.lslv32, Layout.lsrv32, Layout.asrv32,
    Layout.rorv32] <;> carryFields

theorem step_carry (s : State) (sub flags : Bool) (d n m : BitVec 32)
    (h : s.code s.pc.toNat = some (emit sub flags d n m)) :
    let x := readReg s (reg n)
    let y := readReg s (reg m)
    let c := BitVec.ofNat 64 s.flags.c.toNat
    let f := if flags then addFlags x (if sub then ~~~y else y) s.flags.c.toNat else s.flags
    step s = some (writeReg {nextPc s with flags := f} (reg d)
      (if sub then x - y - 1 + c else x + y + c)) := by
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_carry, Option.map_some, execute]
  cases flags <;> cases sub <;> simp only [if_true, if_false, Bool.false_eq_true]
  all_goals first | rfl | (simp only [BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg,
    BitVec.add_assoc] <;> rfl)

theorem step_shift32 (s : State) (op : Shift) (d n m : BitVec 32)
    (h : s.code s.pc.toNat = some (emitShift op d n m)) :
    step s = some (writeReg (nextPc s) (reg d)
      ((shift op (readReg s (reg n)) (readReg s (reg m))).setWidth 64)) := by
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_shift32, Option.map_some, execute]

theorem step_imm12 (s : State) (sub : Bool) (d n i : BitVec 32)
    (h : s.code s.pc.toNat = some ((if sub then Generated.sub_imm12 else Generated.add_imm12) d n i)) :
    let v := (i.setWidth 12).setWidth 64 <<< 12
    let x := readRegSP s (reg n)
    step s = some (writeRegSP (nextPc s) (reg d) (if sub then x - v else x + v)) := by
  simp only [step, h, Option.bind_eq_bind, Option.bind_some, decode_imm12, Option.map_some, execute]

end Backend.Carry
