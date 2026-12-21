module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card

/-! # Three-fold additive bases in finite cyclic groups -/

@[expose] public section

namespace TruthMines.CyclicTripleBasis

/-- Every residue is a sum of exactly three elements. Repetitions are permitted. -/
def IsTripleBasis {n : ℕ} (A : Finset (ZMod n)) : Prop :=
  ∀ x : ZMod n, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = x

end TruthMines.CyclicTripleBasis
