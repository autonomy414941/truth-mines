module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Statements for Erdős problem 160 upper bounds -/

@[expose] public section

open Filter Real

namespace TruthMines.Results.ProgressionColors

/-- An upper bound for the minimum number of colors forcing three distinct
colors on every proper four-term arithmetic progression in `[1, N]`, with
log-palette exponent `32 / 43`. -/
def Claim.upper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ K : ℕ,
    (K : ℝ) ≤ exp (C * log (N : ℝ) ^ (32 / 43 : ℝ) * log (log (N : ℝ)) ^ 2) ∧
    ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3 * d ≤ N →
      3 ≤ ({f a, f (a + d), f (a + 2 * d), f (a + 3 * d)} : Finset (Fin K)).card

/-- An upper bound for the minimum number of colors forcing three distinct
colors on every proper four-term arithmetic progression in `[1, N]`, with
log-palette exponent `23 / 31` via the periodic quadratic construction. -/
def Claim.chord_upper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ K : ℕ,
    (K : ℝ) ≤ exp (C * log (N : ℝ) ^ (23 / 31 : ℝ) * log (log (N : ℝ)) ^ 3) ∧
    ∃ f : ℕ → Fin K, ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 3 * d ≤ N →
      3 ≤ ({f a, f (a + d), f (a + 2 * d), f (a + 3 * d)} : Finset (Fin K)).card

end TruthMines.Results.ProgressionColors
