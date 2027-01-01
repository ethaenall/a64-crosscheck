-- SPDX-License-Identifier: Apache-2.0
import Backend.Dispatch

namespace Backend.Select
open A64 Backend.Access Backend.Bridge

/-- Direct truth table, independent of the model's paired-test implementation. -/
def holds (f : Flags) (c : BitVec 4) : Bool :=
  match c.toNat with
  | 0 => f.z
  | 1 => !f.z
  | 2 => f.c
  | 3 => !f.c
  | 4 => f.n
  | 5 => !f.n
  | 6 => f.v
  | 7 => !f.v
  | 8 => f.c && !f.z
  | 9 => !f.c || f.z
  | 10 => f.n == f.v
  | 11 => f.n != f.v
  | 12 => !f.z && f.n == f.v
  | 13 => f.z || f.n != f.v
  | _ => true

theorem conditions (f : Flags) (c : BitVec 4) : condHolds f c.toFin = holds f c := by
  have table : ∀ (n z k v : Bool) (d : BitVec 4),
      condHolds ⟨n,z,k,v⟩ d.toFin = holds ⟨n,z,k,v⟩ d := by decide +kernel
  exact table f.n f.z f.c f.v c

/-- Only CSEL and the CSET alias of CSINC occur in the pinned source. -/
def encode (op : Access.Select) (d n m : BitVec 32) (c : BitVec 4) : BitVec 32 :=
  match op with
  | .sel => Generated.csel d n m c
  | .inc => 0x4d4#11 ++ m.setWidth 5 ++ c ++ 1#2 ++ n.setWidth 5 ++ d.setWidth 5
  | .inv => 0x6d4#11 ++ m.setWidth 5 ++ c ++ 0#2 ++ n.setWidth 5 ++ d.setWidth 5
  | .neg => 0x6d4#11 ++ m.setWidth 5 ++ c ++ 1#2 ++ n.setWidth 5 ++ d.setWidth 5

local macro "fields" : tactic =>
  `(tactic| simp +ground (disch := decide) only [Dispatch.Header, parse,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, or_true, false_or, true_or])

theorem decode_select (op : Access.Select) (d n m : BitVec 32) (c : BitVec 4) :
    Miss (encode op d n m c) ∧ parse (encode op d n m c) =
      some (.choose op (reg d) (reg n) (reg m) c) := by
  constructor
  · apply Dispatch.miss
    cases op <;> simp only [encode, Layout.csel] <;> fields
  · cases op <;> simp only [encode, Layout.csel] <;> fields

theorem step_select (s : State) (op : Access.Select) (d n m : BitVec 32) (c : BitVec 4)
    (fetch : s.code s.pc.toNat = some (encode op d n m c)) :
    Access.step s = some (writeReg (nextPc s) (reg d)
      (if holds s.flags c then readReg s (reg n) else otherwise op (readReg s (reg m)))) := by
  obtain ⟨miss, parsed⟩ := decode_select op d n m c
  rw [fetched miss parsed fetch, execute, conditions]

theorem discard (s : State) (op : Access.Select) (n m : BitVec 32) (c : BitVec 4)
    (fetch : s.code s.pc.toNat = some (encode op 31 n m c)) :
    Access.step s = some (nextPc s) := by
  rw [step_select s op 31 n m c fetch]
  rfl

theorem step_cset (s : State) (d : BitVec 32) (c : BitVec 4) (valid : c.toNat < 14)
    (fetch : s.code s.pc.toNat = some (Generated.cset d c)) :
    Access.step s = some (writeReg (nextPc s) (reg d) (if holds s.flags c then 1 else 0)) := by
  rw [Layout.cset] at fetch
  rw [step_select s .inc d 31 31 (Generated.invert c) fetch, ← conditions, ← conditions,
    Branches.invert_cond _ _ valid]
  cases condHolds s.flags c.toFin <;> rfl

def cbW (nz : Bool) (rt : BitVec 5) (words : Word) : BitVec 32 :=
  (if nz then 0x35#8 else 0x34#8) ++ words.setWidth 19 ++ rt

theorem decode_cbW (nz : Bool) (rt : BitVec 5) (words : Word) :
    Miss (cbW nz rt words) ∧ parse (cbW nz rt words) =
      some (.compareW nz rt.toFin (words.setWidth 19)) := by
  constructor
  · apply Dispatch.miss
    cases nz <;> unfold cbW <;> fields
  · cases nz <;> unfold cbW <;> fields

theorem step_cbW (s : State) (nz : Bool) (rt : BitVec 5) (words : Word)
    (fit : Branches.Fits19 words) (fetch : s.code s.pc.toNat = some (cbW nz rt words)) :
    Access.step s = some {s with pc :=
      if ((readReg s rt.toFin).setWidth 32 != 0) = nz then s.pc + words * 4 else s.pc + 4} := by
  obtain ⟨miss, parsed⟩ := decode_cbW nz rt words
  simp only [fetched miss parsed fetch, execute, Branches.target19 _ _ fit, beq_iff_eq]
  split <;> rfl

end Backend.Select
