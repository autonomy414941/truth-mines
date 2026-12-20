module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card

/-! # Restricted additive bases and the direction problem -/

@[expose] public section

namespace TruthMines.PrescribedBases

/-- Every residue is a sum of exactly h pairwise distinct elements of A. -/
def Restricted {n : ℕ} (h : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∀ x : ZMod n, ∃ y : Fin h ↪ ZMod n, (∀ i, y i ∈ A) ∧ ∑ i, y i = x

/-- Every nonzero vector is parallel to a difference of two distinct points. -/
def AllDirections {p : ℕ} (S : Finset (ZMod p × ZMod p)) : Prop :=
  ∀ a b : ZMod p, (a, b) ≠ (0, 0) →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ a * (x.2 - y.2) = b * (x.1 - y.1)

end TruthMines.PrescribedBases
