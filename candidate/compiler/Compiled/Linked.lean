-- SPDX-License-Identifier: Apache-2.0
import Compiled.Caller
import Compiled.Distance

namespace Compiled
open A64

/-- Take the actual state reached by BL, including the caller's stack stores.
Only the two argument registers vary. -/
def atCall := (Mixed.run 10 callerStart).getD callerStart

def withArgs (x y : Word) : State :=
  { atCall with regs := fun i => if i = 0 then x else if i = 1 then y else atCall.regs i }

theorem call_loaded : Loaded atCall := by
  unfold Loaded
  decide +kernel

/-- A concrete instance discharging the load, room, and address hypotheses
for all 2^128 argument pairs. Covers the complete callee up to the PC in main
just after BL. The rest of main is proved for its actual arguments only. -/
theorem linked_correct (x y : Word) :
    ∃ t, Mixed.Finishes (if x.toNat < y.toNat then 22 else 21) (withArgs x y) t ∧
       Returns (withArgs x y) t ∧
       t.pc = mainPC + 44 ∧ (t.regs 0).toNat = (x.toNat - y.toNat) + (y.toNat - x.toNat) := by
  have lo : atCall.sp.toNat < Mixed.limit := by decide +kernel
  have link : (atCall.regs 30).toNat < Mixed.limit := by decide +kernel
  have room : (atCall.regs 28).toNat + 192 ≤ atCall.sp.toNat := by decide +kernel
  have pc : atCall.regs 30 = mainPC + 44 := by decide +kernel
  obtain ⟨t, done, post⟩ := distance_correct (withArgs x y) call_loaded lo link (by change atCall.sp.toNat < 2^63; decide +kernel) room
  exact ⟨t, done, post, post.pc.trans pc, post.value⟩

end Compiled
