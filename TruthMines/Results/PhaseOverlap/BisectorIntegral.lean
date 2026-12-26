module

public import TruthMines.Results.PhaseOverlap.Angular
public import TruthMines.Results.PhaseOverlap.Radial
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Gaussian average of the bisector expression
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

def quad (c : ℝ) (p : ℝ × ℝ) :=
  |c * (p.1^2+p.2^2) + (p.1^2-p.2^2)| / √(p.1^2+p.2^2)

lemma quad_nonnegative (c : ℝ) (p : ℝ × ℝ) : 0 ≤ quad c p := by
  unfold quad
  positivity

lemma quad_measurable (c : ℝ) : Measurable (quad c) := by unfold quad; fun_prop

private lemma polar_quad (c r t : ℝ) (hr : 0 < r) :
    quad c (r * cos t,r * sin t) = r * |c + cos (2 * t)| := by
  have he : (r * cos t)^2 + (r * sin t)^2 = r^2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have hs : c * r^2 + ((r*cos t)^2 - (r*sin t)^2) = r^2 * (c + cos (2*t)) := by
    rw [cos_two_mul']
    ring
  simp only [quad, he, hs, abs_mul, abs_of_nonneg (sq_nonneg r), sqrt_sq hr.le]
  field_simp

private lemma polar_pdf (r t : ℝ) :
    gaussianPDF 0 1 (r*cos t) * gaussianPDF 0 1 (r*sin t) =
      ENNReal.ofReal ((2*π)⁻¹ * exp (-(1/2) * r^2)) := by
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have he : -((r * cos t)^2) / 2 + -((r * sin t)^2) / 2 = -(1/2) * r^2 := by
    rw [mul_pow, mul_pow]
    nlinarith [congrArg (fun x : ℝ => r^2 * x) (cos_sq_add_sin_sq t)]
  rw [mul_mul_mul_comm, ← exp_add, he, ← mul_inv, ← sq, sq_sqrt (by positivity)]

private lemma radial_integral :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2 * exp (-(1/2) * r^2))) =
      ENNReal.ofReal (√(2*π) / 2) := by
  rw [← Frame.J_two, Frame.J, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (Frame.J_pos 2).ne')
    (ae_of_all _ fun _ => by positivity)]

local notation "N" => gaussianReal 0 1

theorem quad_integral {c : ℝ} (hl : -1 ≤ c) (hu : c ≤ 1) :
    (∫⁻ p, ENNReal.ofReal (quad c p) ∂(N).prod N) =
      ENNReal.ofReal ((2*π)⁻¹ * (√(2*π)/2 * (4 * angleFactor c))) := by
  let f (r : ℝ) := ENNReal.ofReal (r^2 * exp (-(1/2) * r^2))
  let g (t : ℝ) := ENNReal.ofReal |c + cos (2*t)|
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hpdf : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity
    (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), ← Measure.volume_eq_prod,
    lintegral_withDensity_eq_lintegral_mul _ hpdf (quad_measurable _).ennreal_ofReal,
    ← lintegral_comp_polarCoord_symm]
  refine Eq.trans (b := ∫⁻ p in polarCoord.target, ENNReal.ofReal (2*π)⁻¹ * (f p.1 * g p.2)) ?_ ?_
  · apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
    rintro ⟨r,t⟩ hp
    have hr : 0 < r := hp.1
    simp only [smul_eq_mul, Pi.mul_apply, polarCoord_symm_apply, polar_pdf,
      polar_quad _ _ _ hr, f, g]
    rw [← ENNReal.ofReal_mul (p := (2*π)⁻¹ * exp (-(1/2) * r^2)) (by positivity), ← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
  unfold f g
  rw [radial_integral, angular_integral hl hu,
    ENNReal.ofReal_mul (p := (2*π)⁻¹) (by positivity),
    ENNReal.ofReal_mul (p := √(2*π) / 2) (by positivity)]

end TruthMines.PhaseOverlap
