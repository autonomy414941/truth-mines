module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card

/-! # Exact order additive bases in finite cyclic groups -/

@[expose] public section

namespace TruthMines.FixedOrderBases

/-- All residues have a representation with exactly h summands, allowing repetitions. -/
def IsBasis {n : ℕ} (h : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∀ x : ZMod n, ∃ y : Fin h → ZMod n, (∀ i, y i ∈ A) ∧ ∑ i, y i = x

end TruthMines.FixedOrderBases
