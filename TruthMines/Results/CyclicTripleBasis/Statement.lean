module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card

/-! # Three-fold additive bases in finite cyclic groups -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

/-- Every residue is a sum of exactly three elements. Repetitions are permitted. -/
def IsTripleBasis {n : ℕ} (A : Finset (ZMod n)) : Prop :=
  ∀ x : ZMod n, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = x

/-- The counting constant for three-summand cyclic bases is attained
asymptotically at every sufficiently large size budget. -/
def Claim.sharp_triple_degree : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ N : ℕ, ∀ d ≥ N, ∃ n : ℕ, 0 < n ∧ (d : ℝ) ^ 3 ≤ (6 + ε) * n ∧
      ∃ A : Finset (ZMod n), A.card ≤ d ∧ IsTripleBasis A

/-- In particular, arbitrarily large cyclic groups admit three-fold
additive bases attaining the counting bound up to a factor tending to one. -/
def Claim.sharp_triple_basis : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (N : ℕ),
    ∃ n : ℕ, N < n ∧ ∃ A : Finset (ZMod n),
      IsTripleBasis A ∧ (A.card : ℝ) ^ 3 ≤ (6 + ε) * n

end TruthMines.Results.CyclicTripleBasis
