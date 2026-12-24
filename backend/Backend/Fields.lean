-- SPDX-License-Identifier: Apache-2.0
import Init

namespace Backend

-- Extensionality needs only 32 output positions, regardless of input widths.
theorem fields {x y : BitVec 32}
    (h : let p := fun i => x.getLsbD i = y.getLsbD i
         p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 ∧
         p 8 ∧ p 9 ∧ p 10 ∧ p 11 ∧ p 12 ∧ p 13 ∧ p 14 ∧ p 15 ∧
         p 16 ∧ p 17 ∧ p 18 ∧ p 19 ∧ p 20 ∧ p 21 ∧ p 22 ∧ p 23 ∧
         p 24 ∧ p 25 ∧ p 26 ∧ p 27 ∧ p 28 ∧ p 29 ∧ p 30 ∧ p 31) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  dsimp only at h
  iterate 31
    rcases h with ⟨h0, h⟩
    rcases i with _|i
    · exact fun _ => h0
  rcases i with _|i
  · exact fun _ => h
  omega

macro "checkFields" : tactic =>
  `(tactic| (
    apply Backend.fields
    repeat' apply And.intro
    all_goals simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
    all_goals simp
  ))

end Backend
