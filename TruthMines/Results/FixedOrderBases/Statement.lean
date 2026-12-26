module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card

/-! # Exact order additive bases in finite cyclic groups -/

@[expose] public section

namespace TruthMines.Results.FixedOrderBases

/-- All residues have a representation with exactly h summands, allowing repetitions. -/
def IsBasis {n : ℕ} (h : ℕ) (A : Finset (ZMod n)) : Prop :=
  ∀ x : ZMod n, ∃ y : Fin h → ZMod n, (∀ i, y i ∈ A) ∧ ∑ i, y i = x

/-- At every sufficiently large size budget and every fixed order at least two,
there are cyclic additive bases attaining the counting constant asymptotically. -/
def Claim.sharp_fixed_order : Prop :=
  ∀ (h : ℕ), 2 ≤ h → ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ d ≥ N, ∃ n : ℕ, 0 < n ∧ (d : ℝ) ^ h ≤ ((h.factorial : ℝ) + ε) * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ IsBasis h A

end TruthMines.Results.FixedOrderBases
