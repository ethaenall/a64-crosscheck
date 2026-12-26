-- SPDX-License-Identifier: Apache-2.0
-- Extends the whole-function proof in Rattle Foundation #293.
import Mixed.Frame
import Mixed.Prefix
import Mixed.Stop

/-! A correctness theorem for arbitrary finite programs. Code addresses
are counted in words, stack space in bytes, elapsed steps in instructions.
A branch can advance the PC by two words in just one step. -/
namespace Mixed
open A64

/-- In Open Rattle require untagged stack and return addresses, including
internal return sites. In Foundation every 64-bit address satisfies this. -/
structure Addresses (s : State) (words : Nat) : Prop where
  sp : s.sp.toNat < limit
  lr : (s.regs 30).toNat < limit
  aligned : StackOK s.sp
  code : ∀ i, i < words → (s.pc + BitVec.ofNat 64 (4*i)).toNat < limit

private theorem shift {s : State} {k n : Nat} (a : Addresses s (k+n))
    (i : Nat) (hi : i < n) :
    (s.pc + BitVec.ofNat 64 (4*k) + BitVec.ofNat 64 (4*i)).toNat < limit := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  exact a.code (k+i) (by omega)

/-- Execution ends in RET X30, with the claimed dynamic length. -/
structure Finishes (n : Nat) (s t : State) : Prop where
  runs : run n s = some t
  positive : 0 < n
  last : ∃ u, run (n-1) s = some u ∧ u.code u.pc.toNat = some 0xD65F03C0

private theorem join {s u t : State} {k n : Nat} (a : run k s = some u)
    (b : Finishes n u t) : Finishes (n+k) s t := by
  have pos := b.positive
  refine ⟨?_, by omega, ?_⟩
  · rw [Nat.add_comm, appendRun, a]; exact b.runs
  · obtain ⟨v, hv, word⟩ := b.last
    refine ⟨v, ?_, word⟩
    rw [show n+k-1 = k+(n-1) by omega, appendRun, a]
    exact hv

private theorem epilogue (s t : State) (back : t.pc = s.pc + 12)
    (same : t.code = s.code) (lo : t.sp.toNat < limit)
    (link : (leave t).pc.toNat < limit) (aligned : StackOK t.sp)
    (h3 : s.code (s.pc + 12).toNat = some (encode (.addReg 0 0 1 0)))
    (h4 : s.code (s.pc + 16).toNat = some (encode (.ldp 29 30 31 1 2)))
    (h5 : s.code (s.pc + 20).toNat = some (encode (.ret 30))) :
    Finishes 3 t (leave t) := by
  let u := exec (exec t (.addReg 0 0 1 0)) (.ldp 29 30 31 1 2)
  have first : run 2 t = some u := by
    rw [fetch (i := .addReg 0 0 1 0) (word := by rw [same, back]; exact h3) (by decide)]
    rw [fetch (i := .ldp 29 30 31 1 2) (word := by
      change t.code (t.pc + 4).toNat = _
      rw [same, back, BitVec.add_assoc]; exact h4) (by decide)]
    rfl
  have last : u.code u.pc.toNat = some (encode (.ret 30)) := by
    change t.code (t.pc + 4 + 4).toNat = _
    rw [same, back, BitVec.add_assoc, BitVec.add_assoc]; exact h5
  refine ⟨?_, by decide, u, first, last⟩
  rw [appendRun 2 1, first]
  change run 1 u = _
  rw [fetch last (by decide)]
  exact congrArg some (pop t lo link aligned)

/-- Every finite program computes its source result and flags at exactly
the source step count. All other registers and memory outside the reserved
frames survive. There is no fixed bound on call depth. -/
theorem correct (ops : List Op) (s : State)
    (image : loaded s.code s.pc (emit ops)) (space : stackBytes ops ≤ s.sp.toNat)
    (addr : Addresses s (emit ops).length) :
    let r := eval ops (s.regs 0) (s.regs 1) s.flags
    ∃ t, Finishes r.2.2 s t ∧ Returns s t r.1 r.2.1 (stackBytes ops) := by
  induction ops generalizing s with
  | nil =>
    change loaded _ _ [encode (.ret 30)] at image
    refine ⟨{s with pc := s.regs 30}, ⟨?_, by simp [eval], s, rfl, image.1⟩,
      rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    change run 1 s = _
    rw [fetch image.1 (by decide), ret s addr.lr]; rfl
  | cons op ops ih =>
    by_cases call : op = .call
    · subst op
      have size : stackBytes (.call :: ops) = stackBytes ops + 16 := by
        simp [stackBytes, Nat.mul_add]
      rw [size] at space ⊢
      rw [layout, List.length_append, List.length_map] at addr
      change Addresses s (6 + (emit ops).length) at addr
      rw [layout] at image
      simp only [lower, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        loaded] at image
      obtain ⟨h0, h1, h2, h3, h4, h5, rest⟩ := image
      simp only [BitVec.add_assoc] at h2 h3 h4 h5 rest
      have first : run 3 s = some (enter s) := by
        rw [fetch h0 (by decide)]
        rw [fetch (i := .addImm 29 31 0) (word := by exact h1) (by decide)]
        rw [fetch (i := .bl 4) (word := by
          change s.code (s.pc + 4 + 4).toNat = _
          rw [BitVec.add_assoc]; exact h2) (by decide), push s addr.sp (by omega) addr.aligned]
        rfl
      have used : (enter s).sp.toNat + 16 = s.sp.toNat := by
        change (s.sp - 16).toNat + 16 = _
        simp only [BitVec.toNat_sub, show (16 : Word).toNat = 16 from rfl]; omega
      have next : Addresses (enter s) (emit ops).length :=
        ⟨by have := addr.sp; omega, addr.code 3 (by omega),
          stackOK_enter s addr.aligned (by omega), shift (s:=s) (k:=6) (n:=(emit ops).length) addr⟩
      obtain ⟨t, ht, result⟩ := ih (enter s) rest (by omega) next
      have done := frame s t _ _ _ space result
      have last := epilogue s t result.pc result.code (by rw [result.sp]; exact next.sp)
        (by rw [done.pc]; exact addr.lr) (by rw [result.sp]; exact next.aligned) h3 h4 h5
      have post := join ht.runs last
      rw [Nat.add_comm] at post
      have whole := join first post
      exact ⟨leave t, whole, done⟩
    · have size : stackBytes (op :: ops) = stackBytes ops := by simp [stackBytes, call]
      rw [size] at space ⊢
      rw [layout, List.length_append, List.length_map] at addr
      obtain ⟨front, rest⟩ := prefix_correct s op ops call image
      have next : Addresses (advance s op) (emit ops).length :=
        ⟨addr.sp, addr.lr, addr.aligned, shift (s:=s) (k:=(lower op).length) (n:=(emit ops).length) addr⟩
      obtain ⟨t, ht, result⟩ := ih (advance s op) rest space next
      simp only [eval, if_neg call]
      refine ⟨t, join front ht, result.value, ?_, result.pc, result.sp, result.flags,
        result.code, result.mem⟩
      intro j hj
      rw [result.other j hj]
      simp [advance, hj]

end Mixed
