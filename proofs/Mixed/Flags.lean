-- SPDX-License-Identifier: Apache-2.0
import A64

/-! NZCV from mathematical addition and subtraction. Signed overflow uses the
unbounded result, and subtraction sets C when there is no unsigned borrow. -/

namespace Mixed
open A64

def overflow (z : Int) : Bool := (z ≥ 2 ^ 63) || (z < -2 ^ 63)

def plusFlags (x y : Word) : Flags :=
  let r := x + y
  { n := r.msb, z := r == 0, c := x.toNat + y.toNat ≥ 2 ^ 64,
    v := overflow (x.toInt + y.toInt) }

def minusFlags (x y : Word) : Flags :=
  let r := x - y
  { n := r.msb, z := r == 0, c := x.toNat ≥ y.toNat,
    v := overflow (x.toInt - y.toInt) }

def andFlags (x y : Word) : Flags :=
  let r := x &&& y
  { n := r.msb, z := r == 0, c := false, v := false }

theorem plus_correct (x y : Word) : addFlags x y 0 = plusFlags x y := by
  have ov : overflow (x.toInt + y.toInt) = x.saddOverflow y := rfl
  unfold plusFlags addFlags
  rw [ov, BitVec.saddOverflow_eq, BitVec.add_zero]
  rfl

theorem minus_correct (x y : Word) : addFlags x (~~~y) 1 = minusFlags x y := by
  have ov : overflow (x.toInt - y.toInt) = x.ssubOverflow y := rfl
  have carry : decide (x.toNat + (~~~y).toNat + 1 ≥ 2 ^ 64) = decide (x.toNat ≥ y.toNat) := by
    rw [BitVec.toNat_not, decide_eq_decide]
    have := y.isLt
    omega
  unfold minusFlags addFlags
  rw [ov, BitVec.ssubOverflow_eq, carry, BitVec.add_assoc, ← BitVec.neg_eq_not_add,
    ← BitVec.sub_eq_add_neg, BitVec.msb_not]
  dsimp only
  cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> rfl

/-- CMP and SUBS set Z exactly on equal operands. -/
theorem cmp_eq (x y : Word) : condHolds (minusFlags x y) 0 = (x == y) := by
  change ((x - y) == 0) = (x == y)
  rw [Bool.eq_iff_iff]
  simp [BitVec.sub_eq_iff_eq_add]

/-- CS compares the original operands as unsigned integers. -/
theorem cmp_cs (x y : Word) : condHolds (minusFlags x y) 2 = decide (y.toNat ≤ x.toNat) := by
  rfl

/-- LT compares the original operands as signed integers, even on overflow. -/
theorem cmp_lt (x y : Word) : condHolds (minusFlags x y) 11 = decide (x.toInt < y.toInt) := by
  change (!((x - y).msb == overflow (x.toInt - y.toInt))) = _
  have := BitVec.le_two_mul_toInt (x := x)
  have := BitVec.two_mul_toInt_lt (x := x)
  have := BitVec.le_two_mul_toInt (x := y)
  have := BitVec.two_mul_toInt_lt (x := y)
  simp only [BitVec.msb_eq_toInt, BitVec.toInt_sub, overflow, bool_to_prop, ← decide_not,
    decide_eq_decide]
  rw [Int.bmod_neg_iff (by omega) (by omega)]
  omega

end Mixed
