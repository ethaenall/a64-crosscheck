-- SPDX-License-Identifier: Apache-2.0
import Mixed.Source

/-! Literal encodings and register packing used at the boundary of the driver. -/
namespace Mixed
open A64

def symbol : Char → Option Op
  | 'a' => some .add
  | 's' => some .sub
  | 'x' => some .xor
  | 'f' => some .fold
  | 't' => some .scale
  | 'm' => some .mix
  | 'c' => some .call
  | 'p' => some .adds
  | 'q' => some .subs
  | 'k' => some .ands
  | 'v' => some .cmp
  | 'e' => some .eq
  | 'l' => some .lt
  | 'b' => some .cs
  | 'z' => some .cbz
  | _ => none

/-- Literal instructions in the processor templates, independent of A64.encode. -/
def words : Op → List (BitVec 32)
  | .add   => [0x8B010000]
  | .sub   => [0xCB010000]
  | .xor   => [0xCA010000]
  | .fold  => [0xCA003400]
  | .scale => [0x8B000800]
  | .mix   => [0xCB011C00]
  | .call  => [0xA9BF7BFD, 0x910003FD, 0x94000004, 0x8B010000, 0xA8C17BFD, 0xD65F03C0]
  | .adds  => [0xAB010000]
  | .subs  => [0xEB010000]
  | .ands  => [0xEA010000]
  | .cmp   => [0xEB01001F]
  | .eq    => [0x54000040, 0x91000400]
  | .lt    => [0x5400004B, 0xD1000400]
  | .cs    => [0x54000042, 0xCA010000]
  | .cbz   => [0xB4000040, 0x8B010000]

theorem emit_words (ops : List Op) : emit ops = ops.flatMap words ++ [0xD65F03C0] := by
  have each (op : Op) : (lower op).map encode = words op := by cases op <;> decide
  induction ops with
  | nil => decide
  | cons op ops ih =>
    rw [layout, each, ih, List.flatMap_cons, List.append_assoc]

def unpack (n : Nat) : Flags :=
  ⟨n.testBit 3, n.testBit 2, n.testBit 1, n.testBit 0⟩

def pack (f : Flags) : Nat :=
  8 * f.n.toNat + 4 * f.z.toNat + 2 * f.c.toNat + f.v.toNat

theorem pack_unpack : ∀ f : Fin 16, pack (unpack f.val) = f.val := by decide

theorem unpack_pack (f : Flags) : unpack (pack f) = f := by
  rcases f with ⟨n, z, c, v⟩
  cases n <;> cases z <;> cases c <;> cases v <;> decide

end Mixed
