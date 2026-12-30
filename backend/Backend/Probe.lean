-- SPDX-License-Identifier: Apache-2.0
import Backend.Machine
import Mixed.Templates

/-! Execute the checked Mach-O probe body between its NZCV setup and
readback instructions. Use synthetic code, stack and output addresses. -/
namespace Backend.Probe
open A64

private def numbers (input : IO.FS.Stream) : IO (List Nat) := do
  let line ← input.getLine
  unless line.endsWith "\n" && line.utf8ByteSize ≤ 16384 do
    throw (IO.userError "invalid probe record")
  let some ns := ((line.dropSuffix "\n").toString.splitOn " ").mapM String.toNat?
    | throw (IO.userError "expected decimal numbers")
  return ns

/-- Defaulting an unwritten result to zero would hide a lost store.
Read one Open word or all eight Foundation bytes, least significant first. -/
private def storedWord {n : Nat} (mem : Nat → Option (BitVec n)) (addr : Nat) : Option Nat := do
  guard (n == 8 || n == 64)
  let mut value := 0
  for j in [:64 / n] do
    let cell ← mem (addr + j)
    value := value + (cell.toNat <<< (j * n))
  return value

/-- Read each output at the store that produces it. Looking up every slot
through the final chain of functional updates costs quadratic time. -/
private def observe (s t : State) (xs : List (Nat × Option Nat)) :=
  match s.code s.pc.toNat >>= decode with
  | some (.str _ base slot) =>
    if base = 2 ∧ slot < 4095 then
      (slot, storedWord t.mem (0x400000 + 8*slot)) :: xs
    else xs
  | some (.stp _ _ base mode delta) =>
    -- Only the atomic output pairs use X12 with post-index +16.
    -- Recover each actual slot from the address before writeback.
    let addr := (s.regs base).toNat
    if base = 12 ∧ mode = 1 ∧ delta = 2 ∧ 0x400000 ≤ addr ∧ addr % 8 = 0 then
      let slot := (addr - 0x400000) / 8
      (slot, storedWord t.mem addr) :: (slot + 1, storedWord t.mem (addr + 8)) :: xs
    else xs
  | _ => xs

def recorded : Nat → Machine.CPU → Option (Machine.CPU × List (Nat × Option Nat))
  | 0, s => some (s, [])
  | n+1, s => Machine.step s >>= fun t =>
    (recorded n t).map fun (u, xs) => (u, observe s.bank.core t.bank.core xs)

theorem recorded_run (n : Nat) (s : Machine.CPU) :
    (recorded n s).map Prod.fst = Machine.run n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [recorded, Machine.run]
    cases Machine.step s with
    | none => rfl
    | some t =>
      simp only [Option.bind_eq_bind, Option.bind_some, ← ih]
      cases recorded n t <;> rfl

def check : IO Unit := do
  let input ← IO.getStdin
  let [count, width, steps] ← numbers input | throw (IO.userError "expected case count, width and steps")
  let words ← numbers input
  unless 0 < count && count ≤ 4096 && 0 < width && width < 4095 &&
      0 < steps && steps ≤ words.length && 1 < words.length && words.length ≤ 1024 && words.all (· < 2^32) do
    throw (IO.userError "invalid probe dimensions")
  let image := (words.map (BitVec.ofNat 32)).toArray
  let base := 0x200000
  let output : Word := 0x400000
  for i in [:count] do
    let [x, y, f] ← numbers input | throw (IO.userError "expected operands and NZCV")
    unless x < 2^64 && y < 2^64 && f < 16 do throw (IO.userError "operand out of range")
    let s : State := {
      pc := BitVec.ofNat 64 base
      regs := fun r => if r = 0 then BitVec.ofNat 64 x else if r = 1 then BitVec.ofNat 64 y
        else if r = 2 then output else if r = 3 then BitVec.ofNat 64 (f <<< 28)
        else if r = 30 then 0x100000 else BitVec.ofNat 64 (r.val + 100)
      flags := Mixed.unpack f
      code := Mixed.imageAt base image
      sp := 0x800000
      mem := fun _ => none }
    let some (cpu, writes) := recorded steps (Machine.initial s)
      | throw (IO.userError s!"probe stopped early at case {i}")
    let t := cpu.bank.core
    unless t.pc.toNat == base + 4 * image.size && t.sp == s.sp && t.flags == s.flags &&
        (List.range 12).all (fun j => t.regs (Fin.ofNat 32 (19+j)) == s.regs (Fin.ofNat 32 (19+j))) &&
        storedWord t.mem (output.toNat + 32760) == some y do
      throw (IO.userError s!"wrong final state at case {i}")
    let slots := writes.toArray
    unless slots.size == width do throw (IO.userError s!"wrong store count at case {i}")
    let results ← (List.range width).mapM fun j => do
      let some (slot, some value) := slots[j]?
        | throw (IO.userError s!"missing store at case {i}, result {j}")
      unless slot == j do
        throw (IO.userError s!"missing store at case {i}, result {j}")
      -- Rotate a final-memory check across all positions, including zero.
      if j == i % width && storedWord t.mem (output.toNat + 8*j) != some value then
        throw (IO.userError s!"overwritten result at case {i}, result {j}")
      pure (toString value)
    IO.println (String.intercalate " " results)
  unless (← input.getLine).isEmpty do throw (IO.userError "trailing input")

end Backend.Probe
