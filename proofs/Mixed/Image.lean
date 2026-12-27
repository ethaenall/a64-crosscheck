-- SPDX-License-Identifier: Apache-2.0
import Mixed.Correct
import Mixed.Templates

/-! The exact image and the stopping rule used by the cross-check reader. -/
namespace Mixed
open A64

/-- Caller-visible behavior of running a concrete array. The first visit
to LR is on the last step, RET X30, within the length of the image. -/
theorem image_correct (ops : List Op) (s : State) (words : Array (BitVec 32))
    (matchWords : words.toList = ops.flatMap Mixed.words ++ [0xD65F03C0])
    (code : s.code = imageAt s.pc.toNat words)
    (aligned : s.pc.toNat % 4 = 0)
    (fits : s.pc.toNat + 4 * words.size ≤ limit)
    (stack : s.sp.toNat < limit) (space : stackBytes ops ≤ s.sp.toNat)
    (link : (s.regs 30).toNat < limit)
    (outside : s.code (s.regs 30).toNat = none)
    (stackAlignment : StackOK s.sp) :
    let r := eval ops (s.regs 0) (s.regs 1) s.flags
    r.2.2 ≤ words.size ∧
    (∀ j, j < r.2.2 → ∀ u, run j s = some u → u.pc ≠ s.regs 30) ∧
    ∃ t, Finishes r.2.2 s t ∧ Returns s t r.1 r.2.1 (stackBytes ops) := by
  rw [← emit_words] at matchWords
  have bound : limit ≤ 2^64 := by decide
  have size : (emit ops).length = words.size := by rw [← matchWords, Array.length_toList]
  have image : loaded s.code s.pc (emit ops) := by
    have h := loadedImage s.pc.toNat words aligned (by omega)
    rw [BitVec.ofNat_toNat, matchWords, ← code] at h
    exact h
  have safe : Addresses s (emit ops).length := by
    refine ⟨stack, link, stackAlignment, ?_⟩
    intro i hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4*i < 2^64 by omega)]
    omega
  obtain ⟨t, h, post⟩ := correct ops s image space safe
  exact ⟨by rw [← size]; exact (budget ops _ _ _).2, noEarlyReturn h.runs outside, t, h, post⟩

end Mixed
