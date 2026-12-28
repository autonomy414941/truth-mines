module

public import TruthMines.Results.FanSubfieldObstruction.GlynnPencilBasis
public import TruthMines.Results.FanSubfieldObstruction.GlynnOrbitRepresentatives
public import TruthMines.Results.FanSubfieldObstruction.GlynnSplit.Checks

@[expose] public section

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

theorem HeightCheck.of_check {n : Nat} {a : Nat → Nat × Nat}
    (hm : checkMixedBlocks n pencilBasisWord a 27 = true)
    (hw : checkWideBlocks a 27 = true) :
    HeightCheck n a where
  mixed_eq := fun s =>
    mixed_eq_of_checkMixedBlocks n pencilBasisWord pencilBasisWord_shift a hm
      (fun j => decode n (tailLabel j))
      (fun j => by
        simp only [decode, tailLabel, digit, show ¬ 5 + j.val < 5 by omega, ↓reduceIte,
          Nat.add_sub_cancel_left, fin9ToF9_eq_f9OfNat]
        rfl) s
  wide_eq := wide_eq_of_checkWideBlocks a hw

end TruthMines.FanSubfieldObstruction.GlynnSplitInputs
