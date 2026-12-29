module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Basic
public import Mathlib.NumberTheory.Height.NumberField

/-! # Absolute height of reduced rational numbers -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open Real Module

/-- Over the rational field the normalization degree is one. -/
theorem height_rat_eq_log_max (q : ℚ) :
    height q = log (max q.num.natAbs q.den : ℕ) := by
  rw [height_eq, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

/-- Absolute logarithmic height bounds both parts of a reduced rational coordinate. -/
theorem height_rat_num_den_bounds (q : ℚ) :
    (q.num.natAbs : ℝ) ≤ exp (height q) ∧ (q.den : ℝ) ≤ exp (height q) := by
  rw [height_rat_eq_log_max, exp_log (by have := q.den_pos; positivity), Nat.cast_max]
  exact ⟨le_max_left .., le_max_right ..⟩

theorem height_rat_norm_le (q : ℚ) : ‖q‖ ≤ exp (height q) := by
  refine le_trans ?_ (height_rat_num_den_bounds q).1
  rw [← Rat.norm_cast_real, Rat.cast_def, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)

end TruthMines.Core.NumberTheory.Arith
