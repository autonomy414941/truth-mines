import TruthMines.BoussinesqPlaneBlowup.Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# Increments along segments and affine substitutions in the plane
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace TruthMines.BoussinesqPlaneBlowup

/-- Affine substitution `z = c + s x` in the plane. -/
theorem lintegral_affine {g : Plane → ℝ≥0∞} (hg : Measurable g) (c : Plane) {s : ℝ}
    (hs : 1 / 2 ≤ s) : ∫⁻ x, g (c + s • x) ≤ 4 * ∫⁻ z, g z := by
  have hs0 : s ≠ 0 := by positivity
  have h1 : ∫⁻ x, g (c + s • x) = ∫⁻ y, g (c + y) ∂(Measure.map (s • ·) volume) := by
    exact (lintegral_map (f := fun y => g (c + y)) (hg.comp (measurable_const_add c))
      (measurable_const_smul s)).symm
  rw [h1, Measure.map_addHaar_smul volume hs0, lintegral_smul_measure,
    lintegral_add_left_eq_self g c, smul_eq_mul]
  gcongr
  have h2 : |(s ^ Module.finrank ℝ Plane)⁻¹| ≤ 4 := by
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
    have : (1 / 4 : ℝ) ≤ s ^ 2 := by nlinarith
    calc (s ^ 2)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := by gcongr
      _ = 4 := by norm_num
  calc ENNReal.ofReal |(s ^ Module.finrank ℝ Plane)⁻¹| ≤ ENNReal.ofReal 4 :=
        ENNReal.ofReal_le_ofReal h2
    _ = 4 := by norm_num

/-- The squared increment along a segment is controlled by the gradient on the segment. -/
theorem sq_sub_le_lintegral {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (x y : Plane) :
    ENNReal.ofReal ((f x - f y) ^ 2) ≤ ENNReal.ofReal (‖x - y‖ ^ 2) *
      ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ f (y + s • (x - y))‖ ^ 2) := by
  set φ : ℝ → ℝ := fun s => fderiv ℝ f (y + s • (x - y)) (x - y) with hφ
  have hpath : Continuous fun s : ℝ => y + s • (x - y) := by fun_prop
  have hDc : Continuous fun s : ℝ => fderiv ℝ f (y + s • (x - y)) :=
    (hf.continuous_fderiv one_ne_zero).comp hpath
  have hφc : Continuous φ := hDc.clm_apply continuous_const
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (y + s • (x - y))) (φ s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1
  have hftc : f x - f y = ∫ s in (0 : ℝ)..1, φ s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (hφc.intervalIntegrable _ _)]
    simp
  have hN : Continuous fun s : ℝ => ‖fderiv ℝ f (y + s • (x - y))‖ := hDc.norm
  -- Cauchy–Schwarz in the parameter, via the variance inequality
  have hCS : (∫ s in (0 : ℝ)..1, φ s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, φ s ^ 2 := by
    set m := ∫ s in (0 : ℝ)..1, φ s with hm
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..1, (φ s - m) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
    have h1 : ∫ s in (0 : ℝ)..1, (φ s - m) ^ 2 = (∫ s in (0 : ℝ)..1, φ s ^ 2) - m ^ 2 := by
      have e : (fun s => (φ s - m) ^ 2) = fun s => φ s ^ 2 - (2 * m) * φ s + m ^ 2 := by
        ext s; ring
      have i1 : IntervalIntegrable (fun s => φ s ^ 2) volume 0 1 :=
        (hφc.pow 2).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => 2 * m * φ s) volume 0 1 :=
        (continuous_const.mul hφc).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 1 :=
        continuous_const.intervalIntegrable _ _
      rw [e, intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, ← hm]
      simp; ring
    linarith
  have hbd : ∫ s in (0 : ℝ)..1, φ s ^ 2 ≤
      ∫ s in (0 : ℝ)..1, ‖x - y‖ ^ 2 * ‖fderiv ℝ f (y + s • (x - y))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one ((hφc.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (hN.pow 2)).intervalIntegrable _ _) fun s _ => ?_
    have h1 := (fderiv ℝ f (y + s • (x - y))).le_opNorm (x - y)
    have h2 : φ s ^ 2 ≤ (‖fderiv ℝ f (y + s • (x - y))‖ * ‖x - y‖) ^ 2 := by
      rw [← sq_abs (φ s), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc φ s ^ 2 ≤ _ := h2
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at hbd
  have hfin : (f x - f y) ^ 2 ≤
      ‖x - y‖ ^ 2 * ∫ s in Icc (0 : ℝ) 1, ‖fderiv ℝ f (y + s • (x - y))‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hftc]
    exact hCS.trans hbd
  calc ENNReal.ofReal ((f x - f y) ^ 2) ≤ _ := ENNReal.ofReal_le_ofReal hfin
    _ = _ := by
      have hN2 : Continuous fun s : ℝ => ‖fderiv ℝ f (y + s • (x - y))‖ ^ 2 := hN.pow 2
      have hi : Integrable (fun s : ℝ => ‖fderiv ℝ f (y + s • (x - y))‖ ^ 2)
          (volume.restrict (Icc (0 : ℝ) 1)) := hN2.continuousOn.integrableOn_Icc
      rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun s => by positivity)]

end TruthMines.BoussinesqPlaneBlowup
