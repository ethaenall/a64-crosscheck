-- SPDX-License-Identifier: Apache-2.0
import Mixed.Source
import Mixed.Basic
import Mixed.Correct
import A64Test.Calls

/-! The seven operations of Foundation #293 embed unchanged into the extended
generator. Every original program still executes each emitted word once. -/

namespace Mixed
open A64 A64Test

def convert : Functions.Op → Op
  | .add => .add
  | .sub => .sub
  | .xor => .xor
  | .fold => .fold
  | .scale => .scale
  | .mix => .mix
  | .call => .call

theorem emit_convert (ops : List Functions.Op) :
    emit (ops.map convert) = Functions.emit ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, layout, ih]
    have same : lower (convert op) = Functions.lower op := by cases op <;> rfl
    simp [same, Functions.emit]

theorem stackBytes_convert (ops : List Functions.Op) :
    stackBytes (ops.map convert) = Functions.stackBytes ops := by
  suffices (ops.map convert).count .call = ops.count .call by
    simp only [stackBytes, Functions.stackBytes, this]
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    cases op <;> rfl

theorem eval_convert (ops : List Functions.Op) (x y : Word) (f : Flags) :
    eval (ops.map convert) x y f = (Functions.eval ops x y, f, (Functions.emit ops).length) := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih =>
    have layout' : Functions.emit (op :: ops) =
        (Functions.lower op).map encode ++ Functions.emit ops := by simp [Functions.emit]
    have same : update (convert op) x y f =
        (Functions.applyOp x y op, f, (Functions.lower op).length) := by cases op <;> rfl
    have calls : convert op = .call ↔ op = .call := by cases op <;> decide
    simp only [List.map_cons, eval, same, ih, Functions.eval, calls, layout',
      List.length_append, List.length_map, Nat.add_comm]

/-- Original programs keep their machine image, frame bounds, result and
flags. Their dynamic instruction count equals the entire image length. -/
theorem conservative (ops : List Functions.Op) (x y : Word) (f : Flags) :
    emit (ops.map convert) = Functions.emit ops ∧
    stackBytes (ops.map convert) = Functions.stackBytes ops ∧
    eval (ops.map convert) x y f = (Functions.eval ops x y, f, (Functions.emit ops).length) :=
  ⟨emit_convert ops, stackBytes_convert ops, eval_convert ops x y f⟩

/-- The hypotheses on loaded code and stack space agree in both versions of
the generator. No alignment or extra address-range premise is introduced. -/
theorem legacy_pre (ops : List Functions.Op) (s : State) :
    (loaded s.code s.pc (emit (ops.map convert)) ∧ stackBytes (ops.map convert) ≤ s.sp.toNat) ↔
    (Functions.loaded s.code s.pc (Functions.emit ops) ∧
      Functions.stackBytes ops ≤ s.sp.toNat) := by
  have same (words : List (BitVec 32)) (pc : Word) :
      loaded s.code pc words ↔ Functions.loaded s.code pc words := by
    induction words generalizing pc with
    | nil => simp [loaded, Functions.loaded]
    | cons w ws ih => simp only [loaded, Functions.loaded, ih]
  rw [emit_convert, stackBytes_convert, same]

/-- For every initial and final machine state the new postcondition on the
embedded program is equivalent to the original whole-function contract. -/
theorem legacy_post (ops : List Functions.Op) (s t : State) :
    (let result := eval (ops.map convert) (s.regs 0) (s.regs 1) s.flags
     run result.2.2 s = some t ∧
       Returns s t result.1 result.2.1 (stackBytes (ops.map convert))) ↔
    (Functions.run (Functions.emit ops).length s = some t ∧
      Functions.Returns s t (Functions.eval ops (s.regs 0) (s.regs 1))
        (Functions.stackBytes ops)) := by
  have same (n : Nat) (u : State) : run n u = Functions.run n u := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih => rw [run, Functions.run, funext ih]
  simp only [eval_convert, stackBytes_convert, same]
  apply and_congr_right
  intro _
  constructor <;> intro h <;> exact ⟨h.value, h.other, h.pc, h.sp, h.flags, h.code, h.mem⟩

/-- Recover the full theorem of #293 from the new theorem, with exactly
the original hypotheses. All Foundation addresses are in range. -/
theorem legacy_correct (ops : List Functions.Op) (s : State)
    (image : Functions.loaded s.code s.pc (Functions.emit ops))
    (space : Functions.stackBytes ops ≤ s.sp.toNat) :
    ∃ t, Functions.run (Functions.emit ops).length s = some t ∧
      Functions.Returns s t (Functions.eval ops (s.regs 0) (s.regs 1))
        (Functions.stackBytes ops) := by
  have pre := (legacy_pre ops s).mpr ⟨image, space⟩
  have addresses : Addresses s (emit (ops.map convert)).length :=
    ⟨s.sp.isLt, (s.regs 30).isLt, True.intro, fun _ _ => BitVec.isLt _⟩
  obtain ⟨t, h, post⟩ := correct _ _ pre.1 pre.2 addresses
  exact ⟨t, (legacy_post ops s t).mp ⟨h.runs, post⟩⟩

end Mixed
