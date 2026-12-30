module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Sequences
public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

/-! # Sampled approximations to all exponential orders -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Filter TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation
open TruthMines.Core.Combinatorics.Words (Sampling along)

variable {K E : Type} [Field K] [NumberField K] [Sampling] [NormedField E]

/-- Arbitrarily precise approximations with a varying outer index. -/
def approximates (σ : K →+* E) (z : E) (u : ℕ → ℕ → K) :=
  ∀ r : ℝ, ∀ᶠ j in atTop, ∀ᶠ n in along, ‖σ (u j n) - z‖ ≤ scale r n

/-- All precisions with one moderate sequence. -/
def allOrders (σ : K →+* E) (z : E) (a : ℕ → K) :=
  Moderate a ∧ ∀ r : ℝ, ∀ᶠ n in along, ‖σ (a n) - z‖ ≤ scale r n

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
