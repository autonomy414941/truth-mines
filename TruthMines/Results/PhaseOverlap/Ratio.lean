module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The ratio of two independent standard normals

Compute the law by resolving the joint Gaussian along lines through
the origin. This fixes the angular normalization of the sharp case.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

private lemma half_ray {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), x * exp (-b * x^2)) = b⁻¹ * (1/2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num)
    (by norm_num) hb
  rw [show -((1:ℝ)+1)/2 = -1 by norm_num, show ((1:ℝ)+1)/2 = 1 by norm_num,
    Real.rpow_neg_one, Gamma_one, mul_one] at h
  simpa only [Real.rpow_one, Real.rpow_two] using h

private lemma ray {b : ℝ} (hb : 0 < b) :
    (∫⁻ x : ℝ, ENNReal.ofReal (|x| * exp (-b * x^2))) = ENNReal.ofReal b⁻¹ := by
  have he : (∫ x : ℝ, |x| * exp (-b * x^2)) = b⁻¹ := by
    have h := integral_fun_norm_addHaar (volume : Measure ℝ) (fun x => x * exp (-b * x^2))
    simp only [Real.norm_eq_abs, sq_abs, Module.finrank_self, Real.volume_real_ball (by norm_num :
      (0 : ℝ) ≤ 1), Nat.sub_self, pow_zero, one_mul, smul_eq_mul, half_ray hb] at h
    rw [h]; ring
  exact (ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (he.trans_ne (inv_ne_zero hb.ne')))
    (ae_of_all _ fun _ => by positivity)).symm.trans (congrArg ENNReal.ofReal he)

local notation "φ" => gaussianPDF 0 1

private def slopeWeight (x t : ℝ) := ENNReal.ofReal |x| * (φ x * φ (x*t))

private lemma slopeWeight_measurable :
    Measurable (fun z : ℝ × ℝ => slopeWeight z.1 z.2) :=
  (show Measurable (fun z : ℝ × ℝ => ENNReal.ofReal |z.1|) by fun_prop).mul (((measurable_gaussianPDF _ _).comp measurable_fst).mul
    ((measurable_gaussianPDF _ _).comp (measurable_fst.mul measurable_snd)))

private lemma slope_integral (t : ℝ) : (∫⁻ x, slopeWeight x t) = cauchyPDF 0 1 t := by
  let b := (1+t^2)/2
  have hb : 0 < b := by unfold b; positivity
  have he (x : ℝ) : slopeWeight x t =
      ENNReal.ofReal ((2*π)⁻¹) * ENNReal.ofReal (|x| * exp (-b * x^2)) := by
    simp only [slopeWeight, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*π)⁻¹), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_mul_mul_comm (√(2*π))⁻¹, ← exp_add, ← mul_inv, ← sq, sq_sqrt (by positivity),
      show -x^2 / 2 + -(x*t)^2 / 2 = -b * x^2 by unfold b; ring, mul_left_comm]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ray hb,
    ← ENNReal.ofReal_mul (by positivity)]
  simp only [cauchyPDF_def, cauchyPDFReal_def', NNReal.coe_one, inv_one, mul_one, sub_zero, div_one]
  congr 1
  unfold b
  field_simp

private lemma along_line (x : ℝ) (hx : x ≠ 0) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y, φ x * φ y * f (y/x)) = ∫⁻ t, slopeWeight x t * f t := by
  have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun s => x * s) x univ t := by
    intro t _
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul x).hasDerivWithinAt (s := univ)
  have hi : Function.Injective (fun s => x * s) := fun _ _ he => mul_left_cancel₀ hx he
  have hr : Function.Surjective (fun s => x * s) := fun y => ⟨y/x, mul_div_cancel₀ y hx⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hi.injOn
    (fun y => φ x * φ y * f (y/x))
  rw [image_univ, hr.range_eq, setLIntegral_univ, setLIntegral_univ] at h
  simpa only [slopeWeight, mul_div_cancel_left₀ _ hx, ← mul_assoc] using h

local notation "N" => gaussianReal 0 1

theorem ratio_law : ((N).prod N).map (fun p => p.2 / p.1) = cauchyMeasure 0 1 := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hr : Measurable (fun p : ℝ × ℝ => p.2 / p.1) := by fun_prop
  have hpdf : Measurable (fun z : ℝ × ℝ => φ z.1 * φ z.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  have hfr : Measurable (fun z : ℝ × ℝ => f (z.2/z.1)) := hf.comp hr
  rw [lintegral_map hf hr, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    lintegral_withDensity_eq_lintegral_mul _ hpdf hfr,
    lintegral_prod _ (hpdf.mul hfr).aemeasurable]
  have he : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  refine Eq.trans (b := ∫⁻ x, ∫⁻ t, slopeWeight x t * f t)
    (lintegral_congr_ae (he.mono fun x hx => along_line x hx f)) ?_
  have hm : Measurable (Function.uncurry (fun x t => slopeWeight x t * f t)) :=
    slopeWeight_measurable.mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable, cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF _ _) hf]
  apply lintegral_congr
  intro t
  have ht : Measurable (fun x => slopeWeight x t) :=
    slopeWeight_measurable.comp measurable_prodMk_right
  rw [lintegral_mul_const _ ht, slope_integral]
  rfl

end TruthMines.PhaseOverlap
