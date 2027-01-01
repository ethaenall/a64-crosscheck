-- SPDX-License-Identifier: Apache-2.0
import Backend.FloatCode

/-! Finite scalar operands, gradual underflow, nearest-even arithmetic.
Scaled integers count minimum subnormals. No host floating point, FPSR
or NaN propagation. Unsupported arithmetic returns none. -/
namespace Backend.Finite
open A64 Backend.FloatCode

def bits (b : Bool) : Nat := if b then 64 else 32
def precision (b : Bool) : Nat := if b then 52 else 23
def bias (b : Bool) : Nat := if b then 1023 else 127
def unit (b : Bool) : Nat := 2^(bias b + precision b - 1)
def sign (b : Bool) : Nat := 2^(bits b - 1)
def inf (b : Bool) : Nat := (2 * bias b + 1) * 2^precision b
def mag (b : Bool) (x : Word) := x.toNat % sign b
def neg (b : Bool) (x : Word) := x.getLsbD (bits b - 1)
abbrev finite (b : Bool) (x : Word) := mag b x < inf b

def scaled (b : Bool) (x : Word) : Int :=
  let base := 2^precision b
  let e := mag b x / base
  let f := mag b x % base
  let a : Nat := if e == 0 then f else (base+f)*2^(e-1)
  if neg b x then -(a : Int) else a

def nearest (a d : Nat) : Nat :=
  let q := a / d
  let r := 2 * (a % d)
  if r > d ∨ (r = d ∧ q % 2 = 1) then q+1 else q

def pack (b negative : Bool) (shift sig : Nat) : Word :=
  BitVec.ofNat 64 ((if negative then sign b else 0) + min (inf b) (shift * 2^precision b + sig))

def round (b : Bool) (num : Int) (den : Nat) (minusZero : Bool) : Word :=
  let shift := (num.natAbs / den).log2 - precision b
  pack b (decide (num < 0) || (num == 0 && minusZero)) shift
    (nearest num.natAbs (den * 2^shift))

def binary (k : Binary) (b : Bool) (x y : Word) : Option Word := do
  guard (finite b x ∧ finite b y)
  let a := scaled b x
  let c := scaled b y
  let minus := neg b x != neg b y
  match k with
  | .fadd => return round b (a + c) 1 (neg b x && neg b y)
  | .fsub => return round b (a - c) 1 (neg b x && !neg b y)
  | .fmul => return round b (a*c) (unit b) minus
  | .fdiv =>
    guard (c ≠ 0)
    return round b (a * unit b * c.sign) c.natAbs minus
  | .fmin | .fminnm => return if a == c then x ||| y else if a < c then x else y
  | .fmax | .fmaxnm => return if a == c then x &&& y else if a > c then x else y

def fused (b : Bool) (x y z : Word) : Option Word := do
  guard (finite b x ∧ finite b y ∧ finite b z)
  return round b (scaled b x * scaled b y + scaled b z * unit b) (unit b)
    ((neg b x != neg b y) && neg b z)

-- Compare the exact square of the half-way point before rounding.
def root (b : Bool) (a : Nat) : Word :=
  let n := a * unit b
  let r := n.sqrt
  let shift := r.log2 - precision b
  let q := r / 2^shift
  let mid := ((2*q+1)*2^shift)^2
  pack b false shift (if 4*n > mid ∨ (4*n = mid ∧ q % 2 = 1) then q+1 else q)

def unary (k : Unary) (b : Bool) (x : Word) : Option Word := do
  let a := scaled b x
  let u := unit b
  let q := a.natAbs / u
  let r := a.natAbs % u
  let integral := fun j : Nat => round b (a.sign * j * u) 1 (neg b x)
  match k with
  | .fabs => return BitVec.ofNat 64 (mag b x)
  | .fneg => return x ^^^ BitVec.ofNat 64 (sign b)
  | _ =>
    guard (finite b x)
    match k with
    | .fsqrt =>
      guard (0 ≤ a)
      return if a == 0 then x else root b a.natAbs
    | .frintn => return integral (nearest a.natAbs u)
    | .frintp => return integral (if a > 0 ∧ r > 0 then q+1 else q)
    | .frintm => return integral (if a < 0 ∧ r > 0 then q+1 else q)
    | .frinta => return integral (if 2*r ≥ u then q+1 else q)
    | _ => return integral q

def change (toDouble : Bool) (x : Word) : Option Word := do
  guard (finite (!toDouble) x)
  return round toDouble (scaled (!toDouble) x * unit toDouble) (unit (!toDouble))
    (neg (!toDouble) x)

def toInteger (signed wide b : Bool) (x : Word) : Option Word := do
  guard (finite b x)
  let limit : Int := 2^(bits wide - (if signed then 1 else 0))
  let z := (scaled b x).tdiv (unit b)
  return (BitVec.ofInt (bits wide) (min (limit-1) (max (if signed then -limit else 0) z))).setWidth 64

def fromInteger (signed wide b : Bool) (x : Word) :=
  let v := x.setWidth (bits wide)
  let z : Int := if signed then v.toInt else v.toNat
  round b (z * unit b) 1 false

-- Negative magnitudes are ordered backwards. Both signed zeros compare equal.
def compare (b : Bool) (x y : Word) : Flags :=
  let ord := fun v => if neg b v then -(mag b v : Int) else (mag b v : Int)
  if mag b x > inf b ∨ mag b y > inf b then ⟨false,false,true,true⟩
  else if ord x = ord y then ⟨false,true,true,false⟩
  else if ord x < ord y then ⟨true,false,false,false⟩
  else ⟨false,false,true,false⟩

theorem tie_even (a d : Nat) (mid : 2 * (a % d) = d) :
    nearest a d % 2 = 0 := by
  simp only [nearest]
  split <;> omega

theorem single_round (b : Bool) (x y z : Word) (h : finite b x ∧ finite b y ∧ finite b z) :
    fused b x y z = some (round b (scaled b x * scaled b y + scaled b z * unit b) (unit b)
      ((neg b x != neg b y) && neg b z)) := by
  simp [fused, h, guard]

theorem signed_zero (b : Bool) :
    let m := BitVec.ofNat 64 (sign b)
    compare b 0 m = ⟨false,true,true,false⟩ ∧
    binary .fmin b 0 m = some m ∧ binary .fmax b m 0 = some 0 := by
  cases b <;> decide +kernel

theorem rounding_cases :
    unary .frintn false 0x40200000 = some 0x40000000 ∧
    unary .frinta false 0x40200000 = some 0x40400000 ∧
    binary .fdiv false 1 0x40000000 = some 0 ∧
    binary .fmul false 0x7f7fffff 0x40000000 = some 0x7f800000 ∧
    fused false 0x3f800001 0x3f7ffffe 0xbf800000 = some 0xa8800000 ∧
    compare true 0x7ff8000000000000 0 = ⟨false,false,true,true⟩ := by
  decide +kernel

end Backend.Finite
