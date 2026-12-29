module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # An eventual bound for a polynomial factor times exponential decay -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Analysis

open Real Filter

theorem eventually_pow_add_one_mul_exp_neg_le (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^k * exp (-(n:ℝ)*a) ≤ b := by
  have hh : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha).comp hh).mul_const (exp a)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hb)] with n hn
  simp only [Function.comp_apply, rpow_natCast, mul_assoc, ← exp_add] at hn
  rw [show -(n:ℝ) * a = -a * ((n:ℝ)+1) + a by ring]
  exact le_of_lt hn

end TruthMines.Core.Analysis
