module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statements for five-term progression-free sets

A lower bound toward [Erdős problem 142](https://www.erdosproblems.com/142).
-/

@[expose] public section

open Filter Finset

namespace TruthMines.Results.FiveTermProgressions

/-- A binary loss coefficient below five at length five. -/
def Claim.five_term_lower : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
    (∀ a r : ℕ, (∀ i : ℕ, i < 5 → a + i * r ∈ A) → r = 0) ∧
    (N : ℝ) ≤ (A.card : ℝ) *
      (2 : ℝ) ^ ((9999 / 2000 : ℝ) * (Real.logb 2 N) ^ (1 / 3 : ℝ))

end TruthMines.Results.FiveTermProgressions
