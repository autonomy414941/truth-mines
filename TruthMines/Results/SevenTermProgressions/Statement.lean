module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statements for large sets of integers without seven-term progressions

Lower bound towards [Erdős problem 142](https://www.erdosproblems.com/142).
The logarithm in the exponent and the exponential both have base two.
-/

@[expose] public section

open Filter Finset

namespace TruthMines.Results.SevenTermProgressions

/-- For every sufficiently large `N` there are at least
`N / 2 ^ (3.813 * (log₂ N)^(1/3))` integers in `[1,N]` with no
nonconstant seven-term arithmetic progression. -/
def Claim.seven_term_lower : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
    (∀ a r : ℕ, (∀ i : ℕ, i < 7 → a + i * r ∈ A) → r = 0) ∧
    (N : ℝ) ≤ (A.card : ℝ) *
      (2 : ℝ) ^ ((3813 / 1000 : ℝ) * (Real.logb 2 N) ^ (1 / 3 : ℝ))

end TruthMines.Results.SevenTermProgressions
