-- SPDX-License-Identifier: Apache-2.0
import Backend.Access
import Backend.Carry
import Backend.Logical
import Backend.Page
import Backend.Permute
import Backend.Product
import Backend.System
import Backend.Vector
import Mixed.Templates

namespace Backend.Machine
open A64

structure CPU where
  bank : Vector.Bank
  token : Atomic.Token := none

def initial (s : State) : CPU := ⟨⟨s, fun _ => 0⟩, none⟩

def replace (u : CPU) (s : State) (token : Atomic.Token) : CPU :=
  ⟨{u.bank with core := s}, token⟩

def status (s : State) : Option State :=
  -- Only the two fixed NZCV transfers used by the hardware harness.
  match s.code s.pc.toNat with
  | some w =>
    if w == 0xd53b4209 then
      some (writeReg (nextPc s) 9 (BitVec.ofNat 64 (Mixed.pack s.flags <<< 28)))
    else if w == 0xd51b4203 then
      some {nextPc s with flags := Mixed.unpack ((s.regs 3).toNat >>> 28)}
    else none
  | none => none

-- The probe has no intervening store between LDAXR and CLREX. For
-- unrelated core operations conservatively allow loss of exclusivity.
def step (u : CPU) : Option CPU :=
  let s := u.bank.core
  match Access.step s with
  | some t => some (replace u t none)
  | none =>
    let scalar := Product.step s <|> Permute.step s <|> Logical.step s <|> Carry.step s <|>
      Page.step s <|> status s
    match scalar with
    | some t => some (replace u t u.token)
    | none =>
      let pair := Atomic.step s u.token <|> ((System.step s u.token) >>= Prod.snd)
      match pair with
      | some (t, token) => some (replace u t token)
      | none => (Vector.step u.bank).map (fun bank => {u with bank})

def run : Nat → CPU → Option CPU
  | 0, u => some u
  | n+1, u => step u >>= run n

theorem retains (s t : State) (n : Nat) (h : Access.run n s = some t) :
    run n (initial s) = some (initial t) := by
  induction n generalizing s with
  | zero =>
    simp [Access.run] at h
    subst t; rfl
  | succ n ih =>
    rw [Access.run] at h
    cases e : Access.step s with
    | none => simp [e] at h
    | some v =>
      have hs : step (initial s) = some (initial v) := by
        simp only [step,initial,e]; rfl
      rw [run,hs]
      exact ih v (by simpa [e] using h)

end Backend.Machine
