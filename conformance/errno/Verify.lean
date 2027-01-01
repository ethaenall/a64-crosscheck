-- SPDX-License-Identifier: Apache-2.0
import Slice
namespace Darwin
open A64

-- Unmapped loads return zero in this model. Require a real cell even for errno 0.
def mapped (x : Word) : Bool :=
  let a := (registerTarget (base + x)).toNat
  (linkedMemory (a - a % 8)).isSome

-- A missing oracle entry cannot match any byte.
def target (n : Nat) : Word := BitVec.ofNat 64 (reference[n]?.getD 256)

def correctRow (n : Nat) : Bool :=
  let x := BitVec.ofNat 64 n
  mapped x && readByte x == target n && (registerTarget (base + x)).toNat == base.toNat + n

-- Check every oracle byte and the actual aligned load word, including index zero.
set_option maxHeartbeats 2000000 in
theorem table : (List.range 108).all correctRow = true := by
  decide +kernel

theorem mappedRead (x : Word) (h : x.toNat < 108) :
    mapped x = true ∧ readByte x = target x.toNat ∧
    (registerTarget (base + x)).toNat = base.toNat + x.toNat := by
  have row := List.all_eq_true.mp table x.toNat (List.mem_range.mpr h)
  unfold correctRow at row
  simp only [show BitVec.ofNat 64 x.toNat = x by simp, Bool.and_eq_true, beq_iff_eq] at row
  exact ⟨row.1.1, row.1.2, row.2⟩

/-- Exactly n fetched steps, aborted on a missed fetch or an unsupported instruction. -/
def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (step s).bind (run n)

theorem advance {s t : State} (n : Nat) (hs : step s = some t) :
    run (n+1) s = run n t := by
  rw [run, hs]
  rfl

-- Both paths stop before the epilogue. Neither executes the table as instructions.
theorem inRange (s : State) (x y : Word) (f : Flags) (h : x.toNat < 108) :
    run 7 (frame s 0 x y f) =
      some (frame s 136 (0 - target x.toNat) (base + x) (flags x)) := by
  have lo : ¬condHolds (flags x) 8 = true := by rw [higher]; omega
  rw [advance 6 (cmpStep s x y f), advance 5 (guardStep s x y (flags x)), if_neg lo]
  rw [advance 4 (adrStep s x y (flags x)), advance 3 (branchStep s x base (flags x))]
  rw [advance 2 (addStep s x (flags x)), advance 1 (loadStep s x (flags x))]
  rw [(mappedRead x h).2.1, advance 0 (negStep s _ _ _)]
  rfl

theorem outside (s : State) (x y : Word) (f : Flags) (h : 108 ≤ x.toNat) :
    run 3 (frame s 0 x y f) = some (frame s 136 (0 - x) y (flags x)) := by
  have hi : condHolds (flags x) 8 = true := by rw [higher]; omega
  rw [advance 2 (cmpStep s x y f), advance 1 (guardStep s x y (flags x)), if_pos hi]
  rw [advance 0 (negStep s x y (flags x))]
  rfl

end Darwin
