-- SPDX-License-Identifier: Apache-2.0
-- Extends the generator in Rattle Foundation #293 with flags and conditional control flow.
import Mixed.Flags

/-! A source-level semantics for the 15 A64 Crosscheck templates. A call runs
the suffix as a separate function. Its caller adds Y on return, without
changing the flags. Branches skip exactly one operation when taken. -/
namespace Mixed
open A64

inductive Op where
  | add | sub | xor | fold | scale | mix | call
  | adds | subs | ands | cmp | eq | lt | cs | cbz
  deriving DecidableEq, Repr

/-- X0 and flags to pass to the suffix, and the number of instructions
attributable to this operation, including any work after the suffix returns. -/
def update (op : Op) (x y : Word) (f : Flags) : Word × Flags × Nat :=
  match op with
  | .add => (x + y, f, 1)
  | .sub => (x - y, f, 1)
  | .xor => (x ^^^ y, f, 1)
  | .fold => (x ^^^ (x <<< 13), f, 1)
  | .scale => (x + (x <<< 2), f, 1)
  | .mix => (x - (y <<< 7), f, 1)
  | .call => (x, f, 6)
  | .adds => (x + y, plusFlags x y, 1)
  | .subs => (x - y, minusFlags x y, 1)
  | .ands => (x &&& y, andFlags x y, 1)
  | .cmp => (x, minusFlags x y, 1)
  | .eq => if f.z then (x, f, 1) else (x + 1, f, 2)
  | .lt => if f.n != f.v then (x, f, 1) else (x - 1, f, 2)
  | .cs => if f.c then (x, f, 1) else (x ^^^ y, f, 2)
  | .cbz => if x == 0 then (x, f, 1) else (x + y, f, 2)

/-- Final X0, NZCV and dynamic step count including the final RET. -/
def eval (ops : List Op) (x y : Word) (f : Flags) : Word × Flags × Nat :=
  match ops with
  | [] => (x, f, 1)
  | op :: tail =>
    let u := update op x y f
    let result := eval tail u.1 y u.2.1
    ((if op = .call then result.1 + y else result.1), result.2.1, result.2.2 + u.2.2)

def lower : Op → List Instr
  | .add => [.addReg 0 0 1 0]
  | .sub => [.subReg 0 0 1 0]
  | .xor => [.eorReg 0 0 1 0]
  | .fold => [.eorReg 0 0 0 13]
  | .scale => [.addReg 0 0 0 2]
  | .mix => [.subReg 0 0 1 7]
  | .call => [.stp 29 30 31 3 126, .addImm 29 31 0, .bl 4,
              .addReg 0 0 1 0, .ldp 29 30 31 1 2, .ret 30]
  | .adds => [.addsReg 0 0 1 0]
  | .subs => [.subsReg 0 0 1 0]
  | .ands => [.andsReg 0 0 1 0]
  | .cmp => [.subsReg 31 0 1 0]
  | .eq => [.bCond 0 2, .addImm 0 0 1]
  | .lt => [.bCond 11 2, .subImm 0 0 1]
  | .cs => [.bCond 2 2, .eorReg 0 0 1 0]
  | .cbz => [.cbz 0 2, .addReg 0 0 1 0]

def emit (ops : List Op) : List (BitVec 32) :=
  (ops.flatMap lower ++ [Instr.ret 30]).map encode

def stackBytes (ops : List Op) : Nat := 16 * ops.count .call

theorem layout (op : Op) (ops : List Op) :
    emit (op :: ops) = (lower op).map encode ++ emit ops := by
  simp [emit]

/-- The reader's static fuel suffices even when every branch falls through. -/
theorem budget (ops : List Op) (x y : Word) (f : Flags) :
    0 < (eval ops x y f).2.2 ∧ (eval ops x y f).2.2 ≤ (emit ops).length := by
  induction ops generalizing x f with
  | nil => simp [eval, emit]
  | cons op ops ih =>
    have bound : (update op x y f).2.2 ≤ (lower op).length := by
      cases op <;> simp [update, lower] <;> split <;> simp
    have tail := ih (update op x y f).1 (update op x y f).2.1
    rw [layout, List.length_append, List.length_map]
    simp only [eval]
    omega

end Mixed
