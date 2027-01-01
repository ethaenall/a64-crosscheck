-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Justin Leitgeb's Darwin.Write.Wide in rattle-foundation/rattle
-- (3cf54f976). Here both the measured suffix and the reference are parameters.
import Darwin.Write.Wide

/-! The first PC is the return from ___error, 72 bytes into the 340-byte stub.
The model fetches instructions from code and reads the table from data memory.
Both must match the same measured bytes. Extraction and reference selection
remain external checks. -/

open A64 Darwin.Call Darwin.Write
namespace A64Crosscheck.Wide

set_option maxRecDepth 4096

private def byteAt (bs : List (BitVec 8)) (i : Nat) := (bs[i]?.getD 0).toNat

/-- Check every instruction and every little-endian table entry. The length
checks exclude incomplete trailing words and missing or extra reference rows. -/
def Matches (bs : List (BitVec 8)) (ref : List Nat) : Prop :=
  bs.length = 268 ∧ ref.length = 108 ∧
  (pack ((bs.drop 20).take 216)).length = 54 ∧
  pack bs = [0xb9400000] ++ Wide.guardWords ++ Wide.addressWords ++
    pack ((bs.drop 20).take 216) ++ Wide.lookupWords ++
    [0x91100000] ++ [negateWord] ++ returnWords ∧
  ∀ i : Fin 108, ref[i.val]? = some
    (256 * byteAt bs (20 + i.val + i.val + 1) + byteAt bs (20 + i.val + i.val))

variable {bs : List (BitVec 8)} {ref : List Nat}

private theorem instructions {w : State} (checked : Matches bs ref)
    (fetch : loaded w.code w.pc (pack bs)) : Wide.Tail w := by
  obtain ⟨_, _, len, layout, _⟩ := checked
  rw [layout] at fetch
  obtain ⟨a, leave⟩ := split_loaded fetch
  obtain ⟨a, neg⟩ := split_loaded a
  obtain ⟨a, offset⟩ := split_loaded a
  obtain ⟨a, lookup⟩ := split_loaded a
  obtain ⟨a, _⟩ := split_loaded a
  obtain ⟨a, addr⟩ := split_loaded a
  obtain ⟨cell, guard⟩ := split_loaded a
  simp only [List.length_append, len] at lookup offset neg leave
  exact ⟨cell.1, guard, addr, lookup, offset.1, neg.1, leave⟩

def result (ref : List Nat) (e : Nat) : Word :=
  if 107 < e then BitVec.ofNat 64 e + 1024 else BitVec.ofNat 64 (ref[e]?.getD 0)

private theorem table_result {w : State} (checked : Matches bs ref)
    (room : w.pc.toNat + 268 ≤ 2^64)
    (mem : ∀ i : Nat, 20 ≤ i → i < 236 → w.mem (w.pc.toNat + i) = bs[i]?)
    (e : Nat) : Wide.translated w e = result ref e := by
  unfold Wide.translated result
  split
  · rfl
  · have small : e < 108 := by omega
    let a := w.pc + 20 + BitVec.ofNat 64 e + BitVec.ofNat 64 e
    have byte (k : Nat) (hk : k < 2) :
        (readByte w (a + BitVec.ofNat 64 k)).toNat = byteAt bs (20 + e + e + k) := by
      have pos : (a + BitVec.ofNat 64 k).toNat = w.pc.toNat + (20 + e + e + k) := by
        simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat, show (20 : Word).toNat = 20 by rfl]
        omega
      unfold readByte byteAt
      rw [pos, mem _ (by omega) (by omega)]
      cases bs[20+e+e+k]? <;> rfl
    change load w 1 a = _
    simp only [load, show List.range (1 <<< (1 : Fin 4).val) = [0,1] by decide, List.foldr]
    rw [byte 0 (by decide), byte 1 (by decide)]
    obtain ⟨_, _, _, _, table⟩ := checked
    rw [show ref[e]? = _ from table ⟨e, small⟩]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Option.getD_some]

/-- For nonnegative errno values below 2^31 the result of subtracting 107
fits in a signed 64-bit word. C reports that no borrow was needed. -/
def comparisonFlags (e : Nat) : Flags :=
  { n := decide (e < 107), z := decide (e = 107), c := decide (107 ≤ e), v := false }

private theorem fields {f g : Flags} (n : f.n = g.n) (z : f.z = g.z)
    (c : f.c = g.c) (v : f.v = g.v) : f = g := by
  cases f; cases g; simp_all

private theorem subtract (x : Word) :
    x + (~~~107#64) + 1#64 = x - 107#64 := by
  rw [BitVec.add_assoc, ← BitVec.neg_eq_not_add, ← BitVec.sub_eq_add_neg]

private theorem cmp_n (x : Word) (small : x.toNat < 2^31) :
    (x - 107#64).msb = decide (x.toNat < 107) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toNat_sub,
    show (107#64).toNat = 107 by rfl]
  omega

private theorem cmp_z (x : Word) :
    (x - 107#64 == 0) = decide (x.toNat = 107) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  exact BitVec.toNat_inj.symm

private theorem comparison (x : Word) (small : x.toNat < 2^31) :
    addFlags x (~~~107#64) 1 = comparisonFlags x.toNat := by
  refine fields ?_ ?_ ?_ ?_
  · exact (congrArg BitVec.msb (subtract x)).trans (cmp_n x small)
  · exact (congrArg (fun a : Word => a == 0) (subtract x)).trans (cmp_z x)
  · apply Bool.eq_iff_iff.mpr
    simp only [addFlags, comparisonFlags, decide_eq_true_eq,
      show (~~~107#64).toNat = 2^64 - 108 by decide]
    omega
  · have sign : x.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
    simp only [addFlags, comparisonFlags, sign, show (~~~107#64).msb = true by decide]
    rfl

-- A pure result check cannot distinguish B.HI from B.HS at 107 when the
-- table entry and 107 + 1024 both give 1131. Track the path and X9 as well.
private theorem guard_observations {w u : State} (text : Wide.Tail w) (path : run 3 w = some u) :
    u.regs 9 = w.regs 9 ∧ u.flags = addFlags (u.regs 0) (~~~107#64) 1 := by
  obtain ⟨cmp, branch, _⟩ := text.guard
  let x := exec w (.ldrPart 2 0 0 0)
  let y := exec x (.subsImm 31 0 107)
  rw [advance 2 text.cell (i := .ldrPart 2 0 0 0) (by decide) rfl,
      advance (s := x) 1 cmp (i := .subsImm 31 0 107) (by decide) rfl,
      advance (s := y) 0 branch (i := .bCond 8 61) (by decide) rfl, run] at path
  cases Option.some.inj path
  rw [exec]
  split <;> exact ⟨rfl, rfl⟩

private theorem finish_observations {u y : State} (neg : u.code u.pc.toNat = some negateWord)
    (leave : loaded u.code (u.pc + 4) returnWords) (align : u.sp.toNat % 16 = 0)
    (path : run 3 u = some y) : y.regs 9 = u.regs 9 ∧ y.flags = u.flags := by
  obtain ⟨pop, ret, _⟩ := leave
  let v := exec u (.subReg 0 31 0 0)
  let z := exec v (.ldp 29 30 31 1 2)
  have ok : spFault v (.ldp 29 30 31 1 2) = false := by
    change spFault u (.ldp 29 30 31 1 2) = false
    simp [spFault, baseOf, align]
  rw [advance 2 neg (i := .subReg 0 31 0 0) (by decide) rfl,
      advance (s := v) 1 pop (i := .ldp 29 30 31 1 2) (by decide) ok,
      advance (s := z) 0 ret (i := .ret 30) (by decide) rfl, run] at path
  cases Option.some.inj path
  exact ⟨rfl, rfl⟩

private theorem address_flags {g a : State} (text : loaded g.code g.pc Wide.addressWords)
    (path : run 2 g = some a) : a.flags = g.flags := by
  obtain ⟨adr, jump, _⟩ := text
  rw [advance 1 adr (i := .adr 9 8) (by decide) rfl,
      advance (s := exec g (.adr 9 8)) 0 jump (i := .b 55) (by decide) rfl, run] at path
  cases Option.some.inj path
  rfl

private theorem lookup_observations {u z : State} (text : loaded u.code u.pc Wide.lookupWords)
    (path : run 4 u = some z) :
    z.regs 9 = u.regs 9 + u.regs 0 + u.regs 0 ∧ z.flags = u.flags := by
  obtain ⟨first, second, load, jump, _⟩ := text
  let a := exec u (.addReg 9 9 0 0)
  let b := exec a (.addReg 9 9 0 0)
  let c := exec b (.ldrPart 1 0 9 0)
  have add : decode 0x8b000129#32 = some (.addReg 9 9 0 0) := by decide
  rw [advance 3 first add rfl, advance (s := a) 2 second add rfl,
      advance (s := b) 1 load (i := .ldrPart 1 0 9 0) (by decide) rfl,
      advance (s := c) 0 jump (i := .b 2) (by decide) rfl, run] at path
  cases Option.some.inj path
  refine ⟨?_, rfl⟩
  change u.regs 9 + (u.regs 0 <<< (0 : Nat)) + (u.regs 0 <<< (0 : Nat)) = _
  simp

/-- X9 is left untouched on the fallback path. In range it points at the
two-byte entry selected by the ADD, ADD, LDRH sequence. -/
def returnedX9 (w : State) (e : Nat) : Word :=
  if 107 < e then w.regs 9 else w.pc + 20 + BitVec.ofNat 64 e + BitVec.ofNat 64 e

private theorem route {w y : State} {e : Nat} {addr : Word}
    (text : Wide.Tail w) (ptr : w.regs 0 = addr) (cell : readU32 w addr = BitVec.ofNat 32 e)
    (fit : addr.toNat + 4 ≤ 2^64) (small : e < 2^31) (align : w.sp.toNat % 16 = 0)
    (path : run (if 107 < e then 7 else 12) w = some y) :
    (∃ g, run 3 w = some g ∧ g.pc = w.pc + (if 107 < e then 252 else 12)) ∧
    y.regs 9 = returnedX9 w e ∧ y.flags = comparisonFlags e := by
  obtain ⟨x, rx, xv, xp, _, xs, xc⟩ := fetch_error text.cell ptr cell fit small
  have guard : loaded x.code x.pc Wide.guardWords := by rw [xc, xp]; exact text.guard
  obtain ⟨g, rg, gp, gv, _, gs, gc⟩ := Wide.range_guard guard
  rw [xv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), xp] at gp
  have start : run 3 w = some g := run_join rx rg
  have pc : g.pc = w.pc + (if 107 < e then 252 else 12) := by
    rw [gp]
    split <;> rw [BitVec.add_assoc] <;> rfl
  refine ⟨⟨g, start, pc⟩, ?_⟩
  obtain ⟨saved, flags⟩ := guard_observations text start
  have actual : (BitVec.ofNat 64 e).toNat = e := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [gv, xv, comparison _ (by rw [actual]; exact small), actual] at flags
  have last {z : State} (zp : z.pc = w.pc + 256) (zs : z.sp = w.sp) (zc : z.code = w.code)
      (endRun : run 3 z = some y) : y.regs 9 = z.regs 9 ∧ y.flags = z.flags := by
    apply finish_observations _ _ _ endRun
    · rw [zc, zp]; exact text.negative
    · rw [zc, zp, BitVec.add_assoc]; exact text.leave
    · rw [zs]; exact align
  unfold returnedX9
  by_cases hi : 107 < e
  · rw [if_pos hi] at path pc ⊢
    have off : g.code g.pc.toNat = some 0x91100000#32 := by
      rw [gc, xc, pc]; exact text.offset
    let z := exec g (.addImm 0 0 1024)
    have rz : run 4 w = some z :=
      (follow start 1).trans (advance 0 off (i := .addImm 0 0 1024) (by decide) rfl)
    have zp : z.pc = w.pc + 256 := by
      change g.pc + 4 = _
      rw [pc, BitVec.add_assoc]; rfl
    obtain ⟨x9, f⟩ := last zp (gs.trans xs) (gc.trans xc) ((follow rz 3).symm.trans path)
    exact ⟨x9.trans saved, f.trans flags⟩
  · rw [if_neg hi] at path pc ⊢
    have adr : loaded g.code g.pc Wide.addressWords := by rw [gc, xc, pc]; exact text.address
    obtain ⟨a, ra, ap, base, av, _, asp, ac⟩ := Wide.table_addr adr
    have lookup : loaded a.code a.pc Wide.lookupWords := by
      rw [ac, gc, xc, ap, pc, BitVec.add_assoc]; exact text.lookup
    obtain ⟨z, rz, zp, _, _, zs, zc⟩ := Wide.table_lookup lookup
    have before : run 9 w = some z := run_join (run_join start ra) rz
    have endRun : run 3 z = some y := (follow before 3).symm.trans path
    have zpc : z.pc = w.pc + 256 := by
      rw [zp, ap, pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    obtain ⟨x9, f⟩ :=
      last zpc (zs.trans (asp.trans (gs.trans xs))) (zc.trans (ac.trans (gc.trans xc))) endRun
    obtain ⟨indexed, same⟩ := lookup_observations lookup rz
    refine ⟨?_, f.trans (same.trans ((address_flags adr ra).trans flags))⟩
    rw [x9, indexed, base, av, gv, xv, pc, BitVec.add_assoc w.pc 12 8]
    rfl

/-- The measured suffix starts with the errno pointer in X0. The caller
specifies the model reads for the saved registers and 32-bit errno.
The model reads unmapped bytes as zero. This establishes no OS access rights.
We establish the PC after the guard, the specified run length, and
the final registers and NZCV below. Both external calls are out of scope. -/
def Returns (bytes : List (BitVec 8)) (reference : List Nat) : Prop :=
  ∀ {w s : State} {e : Nat} {addr : Word},
    loaded w.code w.pc (pack bytes) → w.pc.toNat + 268 ≤ 2^64 →
    (∀ i : Nat, 20 ≤ i → i < 236 → w.mem (w.pc.toNat + i) = bytes[i]?) →
    w.regs 0 = addr → readU32 w addr = BitVec.ofNat 32 e →
    addr.toNat + 4 ≤ 2^64 → e < 2^31 →
    w.sp.toNat % 16 = 0 → w.sp = s.sp - 16 →
    readMem w w.sp = s.regs 29 → readMem w (w.sp+8) = s.regs 30 →
    (∃ g, run 3 w = some g ∧ g.pc = w.pc + (if 107 < e then 252 else 12)) ∧
    ∃ y, run (if 107 < e then 7 else 12) w = some y ∧ y.pc = s.regs 30 ∧
      y.sp = s.sp ∧ y.regs 29 = s.regs 29 ∧ y.regs 30 = s.regs 30 ∧
      y.regs 0 = -result reference e ∧ y.regs 9 = returnedX9 w e ∧ y.flags = comparisonFlags e

theorem verified_return (bytes : List (BitVec 8)) (reference : List Nat)
    (checked : Matches bytes reference) : Returns bytes reference := by
  intro w s e addr fetch room mem ptr cell fit small align sp fp lr
  have text := instructions checked fetch
  obtain ⟨y, path, pc, stack, frame, link, value⟩ :=
    Wide.finish_error text ptr cell fit small align sp fp lr
  rw [table_result checked room mem] at value
  rw [show (if 107 < e then 5 else 10) + 2 = (if 107 < e then 7 else 12) by split <;> rfl] at path
  obtain ⟨guard, x9, flags⟩ := route text ptr cell fit small align path
  exact ⟨guard, y, path, pc, stack, frame, link, value, x9, flags⟩

end A64Crosscheck.Wide
