module

public import TruthMines.Results.SphericalSlicing.DampedMoment

/-!
# Reflection cancellation

Pairing the two sides of each equator gives two powers of the normal
coordinate, exactly compensating the inverse cube in the ridge.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


local notation "R" => fun h : E => Submodule.reflection (ℝ ∙ h)ᗮ

private lemma reflected (h y : E) :
    R h y = y - (2 * ⟪y,h⟫ / ‖h‖ ^ 2) • h := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub,
    real_inner_comm y h, mul_div_assoc]
  simp [mul_smul, two_smul]

private lemma reversed {h : E} (hh : h ≠ 0) (y : E) : ⟪R h y,h⟫ = -⟪y,h⟫ := by
  rw [reflected, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hh))]
  ring

private lemma separation {h : E} (hh : h ≠ 0) (y : E) :
    ‖y - R h y‖ = 2 * |⟪y,h⟫| / ‖h‖ := by
  have := norm_pos_iff.mpr hh
  rw [reflected, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity : 0 < ‖h‖^2)]
  field_simp

private lemma paired {f : E → ℝ} (hf : OddTest f) {h : E} (hh : h ≠ 0)
    {r : ℝ} (hr : 0 < r) (y : E) :
    ‖response f r h y + response f r h (R h y)‖ ≤
      (10 * cost r / ‖h‖) * (damp (r^2) ⟪y,h⟫ * ⟪y,h⟫^2) := by
  have hp := norm_pos_iff.mpr hh
  have hd := damp_pos (r^2) ⟪y,h⟫
  have hk := cost_pos hr
  have H := hf.lip y (R h y)
  rw [separation hh] at H
  have e : damp (r^2) (-⟪y,h⟫) = damp (r^2) ⟪y,h⟫ := by simp [damp]
  unfold response coat ridge
  rw [LinearIsometryEquiv.norm_map, reversed hh, e, Real.norm_eq_abs,
    show ∀ a b q d t s : ℝ, a/q*(d*t*s) + b/q*(d*t*(-s)) = d/q*(a-b)*t*s by
      intros; ring]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (r^2+‖y‖^2)/r^3/(1+‖y‖^2)), abs_of_pos hd]
  refine le_trans (b := cost r * (5 * (2 * |⟪y,h⟫| / ‖h‖)) * damp (r^2) ⟪y,h⟫ * |⟪y,h⟫|) ?_ ?_
  · gcongr
    exact factor_bound hr y
  · rw [← sq_abs ⟪y,h⟫]
    exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

lemma OddTest.coefficient_bound {f : E → ℝ} (hf : OddTest f) {h : E} (hh : h ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    |coefficient f r h| ≤ 5 * (1+r^2) * (‖h‖^2)⁻¹ := by
  have hi := hf.response_integrable hr h
  have hi' := hi
  rw [← stdGaussian_map (R h)] at hi'
  have hu := (R h).continuous.measurable
  have H := norm_integral_le_of_norm_le
    ((strip_integrable hr h).const_mul (10 * cost r / ‖h‖))
    (f := fun y => response f r h y + response f r h (R h y))
    (ae_of_all _ (paired hf hh hr))
  rw [integral_add (g := fun y => response f r h (R h y)) hi (hi'.comp_measurable hu), ← integral_map hu.aemeasurable hi'.aestronglyMeasurable,
    stdGaussian_map, ← two_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    integral_const_mul] at H
  have hk := cost_pos hr
  have hp := norm_pos_iff.mpr hh
  have H' := H.trans (mul_le_mul_of_nonneg_left (strip_bound hh hr) (by positivity))
  rw [cost, show 10 * ((1+r^2)/r^3) / ‖h‖ * (r^3/‖h‖) = 2*(5*(1+r^2)*(‖h‖^2)⁻¹) by
    field_simp; ring] at H'
  exact le_of_mul_le_mul_left H' (by norm_num : (0:ℝ) < 2)

end TruthMines.SphericalSlicing
