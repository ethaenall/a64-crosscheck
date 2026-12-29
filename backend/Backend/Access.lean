-- SPDX-License-Identifier: Apache-2.0
import Backend.Bytes
import Backend.Extra
import Backend.Branches

/-! Additional scalar instructions absent from the pinned decoders. Keep
every successful shared or Wave 1 step. As for aligned stack proofs, use
untagged addresses, mapped data and no address-space crossing. -/
namespace Backend.Access
open A64

inductive Select where
  | sel | inc | inv | neg

inductive Kind where
  | store | zero | signed | signedW

inductive Mode where
  | offset | pre | post

inductive Op where
  | choose (op : Select) (d n m : Fin 32) (c : BitVec 4)
  | compareW (nz : Bool) (t : Fin 32) (words : BitVec 19)
  | transfer (kind : Kind) (size : BitVec 2) (t n : Fin 32) (mode : Mode) (delta : Word)

def access (opc size : BitVec 2) (t n : Fin 32) (mode : Mode) (delta : Word) : Option Op :=
  if opc == 0 then some (.transfer .store size t n mode delta)
  else if opc == 1 then some (.transfer .zero size t n mode delta)
  else if opc == 2 && size != 3 then some (.transfer .signed size t n mode delta)
  else if opc == 3 && size.toNat < 2 then some (.transfer .signedW size t n mode delta)
  else none

def parse (w : BitVec 32) : Option Op :=
  let t := (w.extractLsb' 0 5).toFin
  let n := (w.extractLsb' 5 5).toFin
  let size := w.extractLsb' 30 2
  let opc := w.extractLsb' 22 2
  let tag := w.extractLsb' 24 6
  let group := w.extractLsb' 21 11
  let idx := w.extractLsb' 10 2
  if tag == 0x39 then
    access opc size t n .offset (BitVec.ofNat 64 ((w.extractLsb' 10 12).toNat * 2^size.toNat))
  else if tag == 0x38 && w.extractLsb' 21 1 == 0 then
    let delta := (w.extractLsb' 12 9).signExtend 64
    if idx == 0 then access opc size t n .offset delta
    else if idx == 2 || (n.val != 31 && n == t) then none
    else access opc size t n (if idx == 1 then .post else .pre) delta
  else if w.extractLsb' 25 7 == 0x1a then
    some (.compareW (w.extractLsb' 24 1 == 1) t (w.extractLsb' 5 19))
  else if (group == 0x4d4 || group == 0x6d4) && w.extractLsb' 11 1 == 0 then
    let op := if group == 0x4d4 then (if idx == 0 then Select.sel else .inc)
              else (if idx == 0 then Select.inv else .neg)
    some (.choose op t n (w.extractLsb' 16 5).toFin (w.extractLsb' 12 4))
  else none

def otherwise (op : Select) (x : Word) : Word :=
  match op with
  | .sel => x
  | .inc => x + 1
  | .inv => ~~~x
  | .neg => -x

def transfer (s : State) (kind : Kind) (size : BitVec 2) (t : Fin 32) (addr : Word) : State :=
  let k := 2^size.toNat
  let x := Bytes.load s.mem addr.toNat k
  match kind with
  | .store => {nextPc s with mem := Bytes.store s.mem addr.toNat (readReg s t) k}
  | .zero => writeReg (nextPc s) t (x.setWidth 64)
  | .signed => writeReg (nextPc s) t (x.signExtend 64)
  | .signedW => writeReg (nextPc s) t ((x.signExtend 32).setWidth 64)

def execute (s : State) : Op → State
  | .choose op d n m c => writeReg (nextPc s) d
      (if condHolds s.flags c.toFin then readReg s n else otherwise op (readReg s m))
  | .compareW nz t words =>
    if ((readReg s t).setWidth 32 != 0) == nz then
      {s with pc := branchTarget19 s.pc words.toNat}
    else nextPc s
  | .transfer kind size t n mode delta =>
    let base := readRegSP s n
    let ptr := base + delta
    match mode with
    | .offset => transfer s kind size t ptr
    | .pre => writeRegSP (transfer s kind size t ptr) n ptr
    | .post => writeRegSP (transfer s kind size t base) n ptr

def step (s : State) : Option State :=
  match Extra.step s with
  | some t => some t
  | none => (s.code s.pc.toNat >>= parse).map (execute s)

def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => step s >>= run n

theorem run_of_extra (n : Nat) (s t : State) (h : Extra.run n s = some t) :
    run n s = some t := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [Extra.run] at h
    cases hs : Extra.step s with
    | none => simp [hs] at h
    | some u =>
      rw [hs] at h
      rw [run, step, hs]
      exact ih u h

def Miss (w : BitVec 32) : Prop :=
  decode w = none ∧ w.extractLsb' 23 9 ≠ 0x125#9 ∧ Extra.parse w = none

theorem fetched {s : State} {w : BitVec 32} {op : Op} (miss : Miss w)
    (parsed : parse w = some op) (fetch : s.code s.pc.toNat = some w) :
    step s = some (execute s op) := by
  simp only [step, Extra.step, MoveNot.step, A64.step, fetch, miss.1, if_neg miss.2.1,
    Option.bind_eq_bind, Option.bind_some, miss.2.2, Option.map_none, parsed, Option.map_some]

end Backend.Access
