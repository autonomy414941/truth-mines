module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Spec
public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

/-!
# Rational germs and the exponential precision quotient

Connect rational sampling germs to
the shared Core exponential approximation spaces.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (atScale atScale_eq)

open Filter TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

variable [Sampling]

theorem sample_of_germ_eq_zero {x : ℕ → ℚ} (w : ℝ) (h : atScale x = 0) :
    sample w (complexify x) = 0 := by
  apply sample_eq_zero.mpr
  apply mem_growth
  filter_upwards [(atScale_eq (y := (0 : ℕ → ℚ))).mp (h.trans (map_zero _).symm)] with n hn
  simpa [hn] using (scale_pos (-w) n).le

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
