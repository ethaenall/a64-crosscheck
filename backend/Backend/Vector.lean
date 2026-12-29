-- SPDX-License-Identifier: Apache-2.0
import Backend.Finite

namespace Backend.Vector
open A64 Backend.Bridge Backend.FloatCode

def counts (v : Word) : Word :=
  (v.extractLsb' 56 8).cpop ++
    (v.extractLsb' 48 8).cpop ++
    (v.extractLsb' 40 8).cpop ++
    (v.extractLsb' 32 8).cpop ++
    (v.extractLsb' 24 8).cpop ++
    (v.extractLsb' 16 8).cpop ++
    (v.extractLsb' 8 8).cpop ++
    (v.extractLsb' 0 8).cpop

def sum (v : Word) : Nat :=
  (v.extractLsb' 56 8).toNat +
    (v.extractLsb' 48 8).toNat +
    (v.extractLsb' 40 8).toNat +
    (v.extractLsb' 32 8).toNat +
    (v.extractLsb' 24 8).toNat +
    (v.extractLsb' 16 8).toNat +
    (v.extractLsb' 8 8).toNat +
    (v.extractLsb' 0 8).toNat

private theorem lanes (a b c d e f g h : BitVec 8) :
    let x := a ++ b ++ c ++ d ++ e ++ f ++ g ++ h
    sum (counts x) = x.cpop.toNat := by
  simp +ground (disch := decide) only [sum, counts, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_eq_self, BitVec.toNat_cpop_append]

theorem popcount (v : Word) :
    (BitVec.ofNat 8 (sum (counts v))).setWidth 64 = v.cpop := by
  have h := lanes (v.extractLsb' 56 8)
    (v.extractLsb' 48 8)
    (v.extractLsb' 40 8)
    (v.extractLsb' 32 8)
    (v.extractLsb' 24 8)
    (v.extractLsb' 16 8)
    (v.extractLsb' 8 8)
    (v.extractLsb' 0 8)
  dsimp only at h
  simp (disch := decide) only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
    BitVec.extractLsb'_eq_self] at h
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  have := BitVec.toNat_cpop_le v
  omega

structure Bank where
  core : State
  vec : Fin 32 → BitVec 128

def read (s : Bank) (b : Bool) (n : Fin 32) : Word :=
  ((s.vec n).setWidth (Finite.bits b)).setWidth 64

def put (s : Bank) (d : Fin 32) (x : Word) : Bank :=
  ⟨nextPc s.core, fun i => if i = d then x.setWidth 128 else s.vec i⟩

def out (s : Bank) (d : Fin 32) (x : Word) : Bank :=
  {s with core := writeReg (nextPc s.core) d x}

def convert (s : Bank) (k : Convert) (wide b : Bool) (d n : Fin 32) : Option Bank :=
  match k with
  | .scvtf => some (put s d (Finite.fromInteger true wide b (readReg s.core n)))
  | .ucvtf => some (put s d (Finite.fromInteger false wide b (readReg s.core n)))
  | .fcvtzs => (Finite.toInteger true wide b (read s b n)).map (out s d)
  | .fcvtzu => (Finite.toInteger false wide b (read s b n)).map (out s d)

def execute (s : Bank) : Op → Option Bank
  | .binary k b d n m => (Finite.binary k b (read s b n) (read s b m)).map (put s d)
  | .unary k b d n => (Finite.unary k b (read s b n)).map (put s d)
  | .convert k wide b d n => convert s k wide b d n
  | .move true b d n => some (put s d (((readReg s.core n).setWidth (Finite.bits b)).setWidth 64))
  | .move false b d n => some (out s d (read s b n))
  | .change b d n => (Finite.change b (read s (!b) n)).map (put s d)
  | .compare b n m => some {s with core := {nextPc s.core with
      flags := Finite.compare b (read s b n) (read s b m)}}
  | .fused b d n m a =>
    (Finite.fused b (read s b n) (read s b m) (read s b a)).map (put s d)
  | .cnt d n => some (put s d (counts (read s true n)))
  | .addv d n => some (put s d ((BitVec.ofNat 8 (sum (read s true n))).setWidth 64))
  | .umov d n => some (out s d (((s.vec n).setWidth 8).setWidth 64))

def step (s : Bank) := (s.core.code s.core.pc.toNat >>= parse) >>= execute s

theorem upper_clear (s : Bank) (d : Fin 32) (x : Word) :
    (put s d x).vec d = 0#64 ++ x ∧ (∀ i, i ≠ d → (put s d x).vec i = s.vec i) := by
  constructor
  · simp only [put, if_true]
    change x.setWidth (64+64) = 0#64 ++ x
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append, BitVec.toNat_setWidth]
    simp [Nat.mod_eq_of_lt (show x.toNat < 2^128 by omega)]
  · intro i h
    simp [put, h]

theorem step_two (s : Bank) (k : Binary) (b : Bool) (d n m : BitVec 32)
    (h : s.core.code s.core.pc.toNat = some (two k b d n m)) :
    step s = (Finite.binary k b (read s b (reg n)) (read s b (reg m))).map (put s (reg d)) := by
  simp [step,h,decode_two,execute]

theorem step_one (s : Bank) (k : Unary) (b : Bool) (d n : BitVec 32)
    (h : s.core.code s.core.pc.toNat = some (one k b d n)) :
    step s = (Finite.unary k b (read s b (reg n))).map (put s (reg d)) := by
  simp [step,h,decode_one,execute]

theorem step_convert (s : Bank) (k : Convert) (wide b : Bool) (d n : BitVec 32)
    (h : s.core.code s.core.pc.toNat = some (castOp k wide b d n)) :
    step s = convert s k wide b (reg d) (reg n) := by
  simp [step,h,decode_convert,execute]

theorem step_fmadd (s : Bank) (b : Bool) (d n m a : BitVec 32)
    (h : s.core.code s.core.pc.toNat = some (Generated.fmadd b d n m a)) :
    step s = (Finite.fused b (read s b (reg n)) (read s b (reg m)) (read s b (reg a))).map
      (put s (reg d)) := by
  simp [step,h,decode_fmadd,execute]

theorem step_fcmp (s : Bank) (b : Bool) (n m : BitVec 32)
    (h : s.core.code s.core.pc.toNat = some (Generated.fcmp b n m)) :
    step s = some {s with core := {nextPc s.core with
      flags := Finite.compare b (read s b (reg n)) (read s b (reg m))}} := by
  simp [step,h,decode_fcmp,execute]

theorem step_move (s : Bank) (b : Bool) (d n : BitVec 32) :
    (s.core.code s.core.pc.toNat = some (Generated.fmov_from_gpr b d n) →
      step s = some (put s (reg d) (((readReg s.core (reg n)).setWidth (Finite.bits b)).setWidth 64))) ∧
    (s.core.code s.core.pc.toNat = some (Generated.fmov_to_gpr b d n) →
      step s = some (out s (reg d) (read s b (reg n)))) := by
  constructor <;> intro h <;> simp [step,h,decode_move,execute]

theorem step_change (s : Bank) (d n : BitVec 32) :
    (s.core.code s.core.pc.toNat = some (Generated.fcvt_s2d d n) →
      step s = (Finite.change true (read s false (reg n))).map (put s (reg d))) ∧
    (s.core.code s.core.pc.toNat = some (Generated.fcvt_d2s d n) →
      step s = (Finite.change false (read s true (reg n))).map (put s (reg d))) := by
  constructor <;> intro h <;> simp [step,h,decode_change,execute]

theorem step_neon (s : Bank) (d n : BitVec 32) :
    (s.core.code s.core.pc.toNat = some (Generated.cnt_8b d n) →
      step s = some (put s (reg d) (counts (read s true (reg n))))) ∧
    (s.core.code s.core.pc.toNat = some (Generated.addv_8b d n) →
      step s = some (put s (reg d) ((BitVec.ofNat 8 (sum (read s true (reg n)))).setWidth 64))) ∧
    (s.core.code s.core.pc.toNat = some (Generated.umov_b0 d n) →
      step s = some (out s (reg d) (((s.vec (reg n)).setWidth 8).setWidth 64))) := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> simp [step,h,decode_neon,execute]

end Backend.Vector
