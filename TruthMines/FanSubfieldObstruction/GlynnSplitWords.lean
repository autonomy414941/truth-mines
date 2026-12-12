import Lean.Elab.Term

/-!
Eight 77-column rows fit in one input literal. The second component has
12-bit digits, enough to sum 210 products without carrying. The split
checker verifies the expanded digits against the original bit planes.
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.GlynnSplitWords
open Lean

macro "rowBlock% " n:num : term => do
  let bits := n.getNat
  let mut wide := 0
  for i in [:8] do
    for k in [:154] do
      let p := 308*i + k%77 + 154*(k/77)
      let digit := ((bits >>> p) % 2) + 2*((bits >>> (p+77)) % 2)
      wide := wide ||| (digit <<< (1848*i + 12*k))
  return ← `((($n : Nat), $(quote wide)))

def compact (blocks : Nat → Nat × Nat) (i : Nat) : Nat :=
  ((blocks (i/8)).1 >>> (308*(i%8))) % (2^308)

def wide (blocks : Nat → Nat × Nat) (i : Nat) : Nat :=
  ((blocks (i/8)).2 >>> (1848*(i%8))) % (2^1848)

theorem compact_lt (blocks : Nat → Nat × Nat) (i : Nat) :
    compact blocks i < 2 ^ 308 :=
  Nat.mod_lt _ (Nat.two_pow_pos 308)

theorem wide_lt (blocks : Nat → Nat × Nat) (i : Nat) :
    wide blocks i < 2 ^ 1848 :=
  Nat.mod_lt _ (Nat.two_pow_pos 1848)

theorem compact_testBit (blocks : Nat → Nat × Nat) (i k : Nat) (hk : k < 308) :
    (compact blocks i).testBit k = (blocks (i / 8)).1.testBit (308 * (i % 8) + k) := by
  simp only [compact, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
    Nat.testBit_shiftRight]

theorem wide_testBit (blocks : Nat → Nat × Nat) (i k : Nat) (hk : k < 1848) :
    (wide blocks i).testBit k = (blocks (i / 8)).2.testBit (1848 * (i % 8) + k) := by
  simp only [wide, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
    Nat.testBit_shiftRight]

end TruthMines.FanSubfieldObstruction.GlynnSplitWords
