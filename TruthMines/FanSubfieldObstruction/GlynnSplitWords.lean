import Lean.Elab.Term

/-!
Eight 77-column rows fit in one input literal. The second component has
12-bit digits, enough to sum 210 products without carrying. The split
checker verifies the expanded digits against the original bit planes.
-/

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

end TruthMines.FanSubfieldObstruction.GlynnSplitWords
