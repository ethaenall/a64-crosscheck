-- SPDX-License-Identifier: Apache-2.0
import Backend.Bridge

namespace Backend.FloatCode
open Backend.Bridge

inductive Binary where
  | fmul | fdiv | fadd | fsub | fmax | fmin | fmaxnm | fminnm

inductive Unary where
  | fabs | fneg | fsqrt | frintn | frintp | frintm | frintz | frinta

inductive Convert where
  | scvtf | ucvtf | fcvtzs | fcvtzu

inductive Op where
  | binary (k : Binary) (double : Bool) (d n m : Fin 32)
  | unary (k : Unary) (double : Bool) (d n : Fin 32)
  | convert (k : Convert) (wide double : Bool) (d n : Fin 32)
  | move (fromGPR double : Bool) (d n : Fin 32)
  | change (toDouble : Bool) (d n : Fin 32)
  | compare (double : Bool) (n m : Fin 32)
  | fused (double : Bool) (d n m a : Fin 32)
  | cnt (d n : Fin 32)
  | addv (d n : Fin 32)
  | umov (d n : Fin 32)

def two : Binary → Bool → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
  | .fmul => Generated.fmul
  | .fdiv => Generated.fdiv
  | .fadd => Generated.fadd
  | .fsub => Generated.fsub
  | .fmax => Generated.fmax
  | .fmin => Generated.fmin
  | .fmaxnm => Generated.fmaxnm
  | .fminnm => Generated.fminnm

def one : Unary → Bool → BitVec 32 → BitVec 32 → BitVec 32
  | .fabs => Generated.fabs
  | .fneg => Generated.fneg
  | .fsqrt => Generated.fsqrt
  | .frintn => Generated.frintn
  | .frintp => Generated.frintp
  | .frintm => Generated.frintm
  | .frintz => Generated.frintz
  | .frinta => Generated.frinta

def castOp : Convert → Bool → Bool → BitVec 32 → BitVec 32 → BitVec 32
  | .scvtf => Generated.scvtf
  | .ucvtf => Generated.ucvtf
  | .fcvtzs => Generated.fcvtzs
  | .fcvtzu => Generated.fcvtzu

private def scalar (wide dbl : Bool) (m tail : Nat) (d n : Fin 32) : Option Op :=
  let pair := fun k => some (Op.binary k dbl d n (Fin.ofNat 32 m))
  if tail == 0 then
    match m with
    | 2 => some (.convert .scvtf wide dbl d n)
    | 3 => some (.convert .ucvtf wide dbl d n)
    | 24 => some (.convert .fcvtzs wide dbl d n)
    | 25 => some (.convert .fcvtzu wide dbl d n)
    | 6 | 7 => if wide == dbl then some (.move (m == 7) dbl d n) else none
    | _ => none
  else if wide then none
  else match tail with
    | 2 => pair .fmul
    | 6 => pair .fdiv
    | 10 => pair .fadd
    | 14 => pair .fsub
    | 18 => pair .fmax
    | 22 => pair .fmin
    | 26 => pair .fmaxnm
    | 30 => pair .fminnm
    | 8 => if d == 0 then some (.compare dbl n (Fin.ofNat 32 m)) else none
    | 16 | 48 =>
      match m * 4 + tail / 16 with
      | 3 => some (.unary .fabs dbl d n)
      | 5 => some (.unary .fneg dbl d n)
      | 7 => some (.unary .fsqrt dbl d n)
      | 17 => some (.unary .frintn dbl d n)
      | 19 => some (.unary .frintp dbl d n)
      | 21 => some (.unary .frintm dbl d n)
      | 23 => some (.unary .frintz dbl d n)
      | 25 => some (.unary .frinta dbl d n)
      | 9 => if dbl then some (.change false d n) else none
      | 11 => if dbl then none else some (.change true d n)
      | _ => none
    | _ => none

def parse (w : BitVec 32) : Option Op :=
  let d := (w.extractLsb' 0 5).toFin
  let n := (w.extractLsb' 5 5).toFin
  let m := w.extractLsb' 16 5
  let dbl := w.extractLsb' 22 1 == 1
  let tag := w.extractLsb' 23 8
  let tail := w.extractLsb' 10 6
  if tag == 0x3c && w.extractLsb' 21 1 == 1 then
    scalar (w.extractLsb' 31 1 == 1) dbl m.toNat tail.toNat d n
  else if w.extractLsb' 23 9 == 0x3e && w.extractLsb' 21 1 == 0 && w.extractLsb' 15 1 == 0 then
    some (.fused dbl d n m.toFin (w.extractLsb' 10 5).toFin)
  else if w.extractLsb' 16 16 == 0xe20 && tail == 22 then some (.cnt d n)
  else if w.extractLsb' 16 16 == 0xe31 && tail == 46 then some (.addv d n)
  else if w.extractLsb' 16 16 == 0xe01 && tail == 15 then some (.umov d n)
  else none

private theorem field5 (m : BitVec 5) : Fin.ofNat 32 m.toNat = m.toFin := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt m.isLt

local macro "fpFields" : tactic =>
  `(tactic| (simp +ground (disch := decide) only [parse, reg,
    BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_of_add_le,
    BitVec.extractLsb'_eq_self, if_true, if_false, Bool.false_eq_true, Bool.false_and,
    Bool.true_and, Bool.and_false, Bool.and_true]
    <;> first | rfl | simp +ground only [scalar, field5, if_true, if_false, Bool.false_eq_true]))

set_option maxHeartbeats 1200000 in
theorem decode_two (k : Binary) (b : Bool) (d n m : BitVec 32) :
    parse (two k b d n m) = some (.binary k b (reg d) (reg n) (reg m)) := by
  cases k <;> cases b <;> simp only [two, Layout.fmul, Layout.fdiv, Layout.fadd, Layout.fsub,
    Layout.fmax, Layout.fmin, Layout.fmaxnm, Layout.fminnm] <;> fpFields

set_option maxHeartbeats 1200000 in
theorem decode_one (k : Unary) (b : Bool) (d n : BitVec 32) :
    parse (one k b d n) = some (.unary k b (reg d) (reg n)) := by
  cases k <;> cases b <;> simp only [one, Layout.fabs, Layout.fneg, Layout.fsqrt, Layout.frintn,
    Layout.frintp, Layout.frintm, Layout.frintz, Layout.frinta] <;> fpFields

set_option maxHeartbeats 1200000 in
theorem decode_convert (k : Convert) (wide b : Bool) (d n : BitVec 32) :
    parse (castOp k wide b d n) = some (.convert k wide b (reg d) (reg n)) := by
  cases k <;> cases b <;> cases wide <;>
    simp only [castOp, Layout.scvtf, Layout.ucvtf, Layout.fcvtzs, Layout.fcvtzu] <;> fpFields

theorem decode_move (b : Bool) (d n : BitVec 32) :
    parse (Generated.fmov_from_gpr b d n) = some (.move true b (reg d) (reg n)) ∧
    parse (Generated.fmov_to_gpr b d n) = some (.move false b (reg d) (reg n)) := by
  rw [Layout.fmov_from_gpr, Layout.fmov_to_gpr]
  cases b <;> constructor <;> fpFields

theorem decode_change (d n : BitVec 32) :
    parse (Generated.fcvt_s2d d n) = some (.change true (reg d) (reg n)) ∧
    parse (Generated.fcvt_d2s d n) = some (.change false (reg d) (reg n)) := by
  rw [Layout.fcvt_s2d, Layout.fcvt_d2s]
  constructor <;> fpFields

theorem decode_fmadd (b : Bool) (d n m a : BitVec 32) :
    parse (Generated.fmadd b d n m a) = some (.fused b (reg d) (reg n) (reg m) (reg a)) := by
  rw [Layout.fmadd]
  cases b <;> fpFields

theorem decode_fcmp (b : Bool) (n m : BitVec 32) :
    parse (Generated.fcmp b n m) = some (.compare b (reg n) (reg m)) := by
  rw [Layout.fcmp]
  cases b <;> fpFields

theorem decode_neon (d n : BitVec 32) :
    parse (Generated.cnt_8b d n) = some (.cnt (reg d) (reg n)) ∧
    parse (Generated.addv_8b d n) = some (.addv (reg d) (reg n)) ∧
    parse (Generated.umov_b0 d n) = some (.umov (reg d) (reg n)) := by
  rw [Layout.cnt_8b, Layout.addv_8b, Layout.umov_b0]
  refine ⟨?_,?_,?_⟩ <;> fpFields

end Backend.FloatCode
