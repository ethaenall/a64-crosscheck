-- SPDX-License-Identifier: Apache-2.0
import Indirect

namespace Indirect.Boundary
open A64

-- The first hardware input, with the smallest SP allowed by the proofs.
-- Subtract in Word so the map can also place instructions across address zero.
private def sample (pc : Word) (words : List (BitVec 32)) : State :=
  { pc, sp := 16
    regs := fun i => if i = 0 then 3 else if i = 1 then 7 else 0
    flags := { n := true, v := true }
    code := fun a =>
      let offset := (BitVec.ofNat 64 a - pc).toNat
      if a < 2^64 ∧ offset % 4 = 0 then words[offset / 4]? else none
    mem := fun _ => none }

-- A concrete pair satisfies every hypothesis of the distinction theorem.
theorem ordinary :
    ∃ t u, run 9 (sample 0x1000 blr30) = some t ∧ run 7 (sample 0x1000 skip) = some u ∧
      t.regs 0 ≠ u.regs 0 := by
  let s := sample 0x1000 blr30
  let c := (sample 0x1000 skip).code
  have real : loaded s.code s.pc blr30 := by repeat first | decide | constructor
  have test : loaded c s.pc skip := by repeat first | decide | constructor
  obtain ⟨t, u, ht, hu, diff, _⟩ := distinguishes_skip s c real test (by decide) (by decide) (by decide)
  exact ⟨t, u, ht, hu, diff⟩

-- At PC = 2^64 - 16 the callee adds zero. Both programs return X0 = 10.
-- The frame and both images are valid in the model, but the image wraps.
theorem wrapped :
    ∃ t u, run 9 (sample (-16) blr30) = some t ∧ run 7 (sample (-16) skip) = some u ∧
      t.regs 0 = 10 ∧ u.regs 0 = 10 ∧ t.regs = u.regs ∧ t.pc = u.pc ∧ t.sp = u.sp ∧
      t.flags = u.flags ∧ t.vregs = u.vregs ∧ t.mem = u.mem := by
  let s := sample (-16) blr30
  let c := sample (-16) skip
  have real : loaded s.code s.pc blr30 := by repeat first | decide | constructor
  have test : loaded c.code c.pc skip := by repeat first | decide | constructor
  obtain ⟨t, ht, a⟩ := blr30_correct s real (by decide) (by decide)
  obtain ⟨u, hu, b⟩ := skip_correct c test (by decide) (by decide)
  have x : t.regs 0 = 10 := a.x0.trans (by decide)
  have y : u.regs 0 = 10 := b.x0.trans (by decide)
  refine ⟨t, u, ht, hu, x, y, ?_, a.pc.trans b.pc.symm, a.sp.trans b.sp.symm,
    a.flags.trans b.flags.symm, a.vectors.trans b.vectors.symm, a.saved.trans b.saved.symm⟩
  funext i
  by_cases h : i = 0
  · subst i; exact x.trans y.symm
  by_cases k : i = 16
  · subst i; exact a.x16.trans b.x16.symm
  exact (a.other i h k).trans (b.other i h k).symm

end Indirect.Boundary
