import TruthMines.FanSubfieldObstruction.GlynnPencilBasis
import TruthMines.FanSubfieldObstruction.GlynnOrbitRepresentatives
import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks

namespace TruthMines.FanSubfieldObstruction.GlynnSplitInputs

open GlynnBoundary GlynnPacked GlynnSplitWords GlynnOrbitTable

def cached (table : Nat → Nat × Nat) {n : Nat} (i : Fin n) : Row 77 :=
  unpackRow (compact table i.val)

/-- Two encodings of a reduced chart row, both tied to its normalized heights. -/
structure HeightCheck (n : Nat) (a : Nat → Nat × Nat) : Prop where
  mixed_eq : ∀ s : Fin 210, cached a s = chartMixed (decode n) s
  wide_eq : ∀ s : Fin 210, wide a s.val = GlynnFast.encode (cached a s)

theorem HeightCheck.read {n a} (h : HeightCheck n a) (s : Fin 210) (k : Fin 77) :
    GlynnPacked.read (cached a s) k = mixed (decode n) s k := by
  rw [h.mixed_eq, read_chartMixed]
  intro j
  simp [decode,glynnFrameLabel,j.isLt]

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs
