-- SPDX-License-Identifier: Apache-2.0
import Mixed.Source

/-! The Python reference processes symbols from left to right and performs
the additions from pending calls together at the end. The recursive source
semantics instead does one addition as each frame returns. -/
namespace Mixed
open A64

def tick (y : Word) (state : Word × Flags × Nat) (op : Op) : Word × Flags × Nat :=
  let u := update op state.1 y state.2.1
  (u.1, u.2.1, state.2.2 + u.2.2)

private theorem fold_steps (ops : List Op) (x y : Word) (f : Flags) (n : Nat) :
    let r := ops.foldl (tick y) (x, f, n)
    let e := eval ops x y f
    (r.1 + BitVec.ofNat 64 (ops.count .call) * y, r.2.1, r.2.2 + 1) =
      (e.1, e.2.1, n + e.2.2) := by
  induction ops generalizing x f n with
  | nil => simp [eval]
  | cons op ops ih =>
    have h := ih (update op x y f).1 (update op x y f).2.1 (n + (update op x y f).2.2)
    simp only [Prod.mk.injEq] at h
    simp only [List.foldl_cons, tick, eval, Prod.mk.injEq, List.count_cons]
    refine ⟨?_, h.2.1, ?_⟩
    · by_cases c : op = .call
      · simp only [c, beq_self_eq_true, if_true, BitVec.ofNat_add, BitVec.add_mul,
          show BitVec.ofNat 64 1 * y = y from BitVec.one_mul y, ← BitVec.add_assoc]
        exact congrArg (· + y) (c ▸ h.1)
      · simp [c, h.1]
    · rw [h.2.2]; omega

/-- All intermediate values are words, so the bulk unwind wraps modulo
2^64, like the final mask in the reference evaluator. -/
theorem eval_iterative (ops : List Op) (x y : Word) (f : Flags) :
    let r := ops.foldl (tick y) (x, f, 0)
    eval ops x y f =
      (r.1 + BitVec.ofNat 64 (ops.count .call) * y, r.2.1, r.2.2 + 1) := by
  simpa only [Nat.zero_add] using (fold_steps ops x y f 0).symm

end Mixed
