module

public import TruthMines.Results.SphericalSlicing.Response
import TruthMines.Core.Probability.GaussianProjection

/-!
# Second moment in a Gaussian strip
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

lemma normal_sq : (∫ t, t^2 ∂N) = 1 := by
  have H := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at H
  simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using H

private lemma scalar_damped {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    (∫ t, damp (r^2) (ρ*t) * (ρ*t)^2 ∂N) ≤ r^3/ρ := by
  let b := r / √(r^2+ρ^2)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 * (r^2 + ρ^2) = r^2 := by
    rw [show b = _ from rfl, div_pow, sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have H := integral_withDensity_eq_integral_toReal_smul (μ := N)
    (f := fun t => ENNReal.ofReal (damp (r^2) (ρ*t))) (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun t => (ρ*t)^2)
  rw [damp_law (sq_pos_of_pos hr) hb he, integral_smul_measure, ENNReal.toReal_ofReal hb.le,
    integral_map (by fun_prop) (by fun_prop)] at H
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (damp_pos _ _).le, mul_pow,
    integral_const_mul, normal_sq] at H
  have hl : b ≤ r/ρ := div_le_div_of_nonneg_left hr.le hρ
    ((Real.le_sqrt hρ.le (by positivity)).mpr (by nlinarith))
  simp only [mul_pow]
  rw [← H]
  calc
    _ = b^3 * ρ^2 := by ring
    _ ≤ (r/ρ)^3 * ρ^2 := by gcongr
    _ = _ := by field_simp

lemma strip_integrable {r : ℝ} (hr : 0 < r) (h : E) :
    Integrable (fun y => damp (r^2) ⟪y,h⟫ * ⟪y,h⟫^2) γ := by
  refine (int_sq.mul_const (‖h‖^2)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (damp_pos ..).le (sq_nonneg _))]
  refine (mul_le_of_le_one_left (sq_nonneg _) (damp_le_one (sq_pos_of_pos hr) _)).trans ?_
  rw [← mul_pow, ← sq_abs ⟪y,h⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _

lemma strip_bound {h : E} (hh : h ≠ 0) {r : ℝ} (hr : 0 < r) :
    (∫ y, damp (r^2) ⟪y,h⟫ * ⟪y,h⟫^2 ∂γ) ≤ r^3/‖h‖ := by
  have H := scalar_damped (norm_pos_iff.mpr hh) hr
  rw [← TruthMines.Core.Probability.GaussianProjection.map_inner_unit (NormedSpace.norm_normalize hh),
    integral_map (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop)] at H
  simp_rw [← real_inner_smul_left, NormedSpace.norm_smul_normalize, real_inner_comm _ h] at H
  exact H

end TruthMines.SphericalSlicing
