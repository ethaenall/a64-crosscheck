-- SPDX-License-Identifier: Apache-2.0
import Backend.Branches
import Mixed.Basic

/-! Local branch patching in CodeBuf.resolve_labels. A Patch is the data
*after* successful label lookup, with indices measured in instruction words.
The finite array update below models resolved branch patches only. ADR,
lookup failures and branch relaxation are outside this model. -/
namespace Backend.Labels
open A64 Backend.Bridge Backend.Branches

inductive Kind where
  | b
  | cond (c : BitVec 4)
  | cbz (rt : BitVec 32)
  | cbnz (rt : BitVec 32)
  | test (nonzero : Bool)
  | flags (bits : BitVec 32)

structure Patch where
  site : Nat
  target : Nat
  kind : Kind

/-- Locations in the code buffer, expressed as 64-bit byte addresses. -/
def address (base i : Nat) : Word := BitVec.ofNat 64 (base + 4*i)

def delta (site target : Nat) : Word :=
  BitVec.ofNat 64 target - BitVec.ofNat 64 site

def encodeKind (k : Kind) (d : Word) : BitVec 32 :=
  match k with
  | .b => Generated.b_rel d
  | .cond c => Generated.b_cond c d
  | .cbz rt => Generated.cbz rt d
  | .cbnz rt => Generated.cbnz rt d
  | .test true => Generated.cbnz 0 d
  | .test false => Generated.cbz 0 d
  | .flags bits => Generated.b_cond 0 d ||| bits

def encoded (p : Patch) : BitVec 32 := encodeKind p.kind (delta p.site p.target)

/-- The condition number in a Flags patch occupies bits 3:0. -/
def conditionOK : Kind → Prop
  | .cond c => c.toNat < 14
  | .flags bits => bits.toNat < 14
  | _ => True

def span : Kind → Int
  | .b => 2^25
  | _ => 2^18

structure Valid (p : Patch) : Prop where
  site : p.site < 2^63
  target : p.target < 2^63
  condition : conditionOK p.kind
  distance : -(span p.kind) ≤ (p.target : Int) - p.site ∧
              (p.target : Int) - p.site < span p.kind

def taken (s : State) : Kind → Bool
  | .b => true
  | .cond c => condHolds s.flags c.toFin
  | .cbz rt => readReg s (reg rt) == 0
  | .cbnz rt => readReg s (reg rt) != 0
  | .test true => s.regs 0 != 0
  | .test false => s.regs 0 == 0
  | .flags bits => condHolds s.flags (bits.setWidth 4).toFin

theorem signed_delta (site target : Nat) (hs : site < 2^63) (ht : target < 2^63) :
    (delta site target).toInt = (target : Int) - site := by
  unfold delta BitVec.toInt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  split <;> omega

theorem flags_word (bits : BitVec 32) (d : Word) (valid : bits.toNat < 14) :
    Generated.b_cond 0 d ||| bits = Generated.b_cond (bits.setWidth 4) d := by
  have h : (bits.setWidth 4).setWidth 32 = bits := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  rw [Generated.b_cond, Generated.b_cond, Generated.code, Generated.code, h,
    show (0 : BitVec 4).setWidth 32 = 0#32 from rfl, BitVec.or_zero]

private theorem jump (base site target : Nat) :
    address base site + delta site target * 4 = address base target := by
  rw [address, address, Nat.mul_comm 4 site, Nat.mul_comm 4 target,
      BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_mul,
      BitVec.add_assoc, BitVec.ofNat_eq_ofNat (n := 64) (i := 4),
      ← BitVec.add_mul, BitVec.add_comm _ (delta site target), delta, BitVec.sub_add_cancel]

private theorem fall (base site : Nat) :
    address base site + 4 = address base (site + 1) := by
  rw [address, address, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add (base + 4*site)]
  rfl

private theorem step_kind (s : State) (k : Kind) (d : Word)
    (ok : conditionOK k) (range : -(span k) ≤ d.toInt ∧ d.toInt < span k)
    (word : s.code s.pc.toNat = some (encodeKind k d)) :
    step s = some { s with pc := if taken s k then s.pc + d*4 else s.pc + 4 } := by
  cases k with
  | b => exact step_b_rel s d range word
  | cond c => exact step_b_cond s c d range word
  | cbz rt => simpa only [taken, beq_iff_eq] using step_cbz s rt d range word
  | cbnz rt => simpa only [taken, bne_iff_ne] using step_cbnz s rt d range word
  | test nonzero =>
    cases nonzero
    · simpa only [taken, show readReg s (reg 0) = s.regs 0 from rfl, beq_iff_eq] using step_cbz s 0 d range word
    · simpa only [taken, show readReg s (reg 0) = s.regs 0 from rfl, bne_iff_ne] using step_cbnz s 0 d range word
  | flags bits =>
    rw [encodeKind, flags_word bits d ok] at word
    exact step_b_cond s (bits.setWidth 4) d range word

/-- Forward, backward and self branches all use the address of the patched
instruction as their origin. Only the PC changes. -/
theorem step_correct (s : State) (p : Patch) (base : Nat) (valid : Valid p)
    (pc : s.pc = address base p.site) (word : s.code s.pc.toNat = some (encoded p)) :
    step s = some { s with pc := if taken s p.kind then address base p.target
                                else address base (p.site + 1) } := by
  have fit : -(span p.kind) ≤ (delta p.site p.target).toInt ∧
      (delta p.site p.target).toInt < span p.kind := by
    rw [signed_delta _ _ valid.site valid.target]
    exact valid.distance
  rw [step_kind s p.kind _ valid.condition fit word, pc, jump, fall]

/-- Resolve the bound patch records in buffer order. Out-of-bounds sites
are ignored by the same guarded update as the compiler's get_mut. -/
def resolve : List Patch → Array (BitVec 32) → Array (BitVec 32)
  | [], buffer => buffer
  | p :: ps, buffer => resolve ps (buffer.setIfInBounds p.site (encoded p))

theorem size_resolve (ps : List Patch) (buffer : Array (BitVec 32)) :
    (resolve ps buffer).size = buffer.size := by
  induction ps generalizing buffer with
  | nil => rfl
  | cons p ps ih => rw [resolve, ih, Array.size_setIfInBounds]

theorem untouched (ps : List Patch) (buffer : Array (BitVec 32)) (i : Nat)
    (free : i ∉ ps.map Patch.site) :
    (resolve ps buffer)[i]? = buffer[i]? := by
  induction ps generalizing buffer with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at free
    rw [resolve, ih _ free.2, Array.getElem?_setIfInBounds_ne (Ne.symm free.1)]

theorem patched (ps : List Patch) (buffer : Array (BitVec 32)) (p : Patch)
    (distinct : (ps.map Patch.site).Nodup) (mem : p ∈ ps) (inside : p.site < buffer.size) :
    (resolve ps buffer)[p.site]? = some (encoded p) := by
  induction ps generalizing buffer with
  | nil => contradiction
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.mem_cons] at mem
    rw [resolve]
    rcases mem with eq | rest
    · subst q
      rw [untouched qs _ _ distinct.1, Array.getElem?_setIfInBounds_self, if_pos inside]
    · exact ih _ distinct.2 rest (by rw [Array.size_setIfInBounds]; exact inside)

/-- Fetch the actual word from a resolved array and execute it at a selected
in-bounds branch site. No assumptions about contents at unrelated sites. -/
theorem resolve_correct (ps : List Patch) (buffer : Array (BitVec 32)) (p : Patch)
    (distinct : (ps.map Patch.site).Nodup) (mem : p ∈ ps) (inside : p.site < buffer.size)
    (valid : Valid p) (base : Nat) (aligned : base % 4 = 0)
    (fits : base + 4 * buffer.size ≤ 2^64) (s : State)
    (code : s.code = Mixed.imageAt base (resolve ps buffer)) (pc : s.pc = address base p.site) :
    step s = some { s with pc := if taken s p.kind then address base p.target
                                else address base (p.site + 1) } := by
  apply step_correct s p base valid pc
  have atPC : s.pc.toNat = base + 4 * p.site := by
    rw [pc, address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have alignedPC : (base + 4 * p.site) % 4 = 0 := by omega
  rw [code, atPC, Mixed.imageAt]
  simpa [alignedPC] using patched ps buffer p distinct mem inside

end Backend.Labels
