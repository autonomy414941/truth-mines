module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Statements for a Two-Thirds Exponent in Green's Problem 25

Declares `sums`, `Claim.green25_quantitative`, and `Claim.green25_ball_coloring`.
-/

@[expose] public section

open Finset Filter Real

namespace TruthMines.Results.Green25

noncomputable section

/-- All sums of distinct same-colored integers from `1` through `N`. -/
def sums {α : Type} (N : ℕ) (c : ℕ → α) : Finset ℕ := by
  classical
  exact (Icc 1 (2 * N)).filter fun s =>
    ∃ x ∈ Icc 1 N, ∃ y ∈ Icc 1 N, x ≠ y ∧ c x = c y ∧ x + y = s

/-- Uniform quantitative bound. For each integer `A ≥ 1` we can force the
restricted sum union below `N / A`. The bound on `(log k)³` is stated without
fractional powers and holds even when `A` depends on `N`. -/
def Claim.green25_quantitative : Prop :=
  ∀ {N : ℕ}, 3 ≤ N → ∀ (A : ℕ),
    ∃ k : ℕ, (log (k : ℝ)) ^ 3 ≤
        512 ^ 3 * (log (N : ℝ)) ^ 2 * (1 + log (log (N : ℝ)) + log ((A : ℝ) + 1)) ∧
      ∃ c : ℕ → Fin k, A * (sums N c).card < N

/-- For every positive `ε` the number of colors needed to push the restricted
sum union below any fixed positive fraction of `N` is eventually at most
`exp ((log N) ^ (2 / 3 + ε))`. Take `A = 10` for Green's threshold. -/
def Claim.green25_ball_coloring : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (A : ℕ),
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, (k : ℝ) ≤ exp ((log (N : ℝ)) ^ (2 / 3 + ε)) ∧
      ∃ c : ℕ → Fin k, A * (sums N c).card < N

end
end TruthMines.Results.Green25
