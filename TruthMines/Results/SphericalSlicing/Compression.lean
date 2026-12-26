module

public import TruthMines.Results.SphericalSlicing.Split

/-!
# Gaussian compression

Multiplication by a Gaussian in one coordinate compresses the law in that
coordinate. We keep the total mass because it sets the power of the scale.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def damp (a t : ℝ) := exp (- t ^ 2 / (2 * a))

@[fun_prop] lemma measurable_damp (a : ℝ) : Measurable (damp a) := by unfold damp; fun_prop

lemma damp_pos (a t : ℝ) : 0 < damp a t := exp_pos _

lemma damp_le_one {a : ℝ} (ha : 0 < a) (t : ℝ) : damp a t ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

def compress (v : E) (b : ℝ) (h : E) := h + ((b-1) * ⟪v,h⟫) • v

lemma compress_axis {v : E} (hv : ‖v‖ = 1) (b t : ℝ) (w : (ℝ ∙ v)ᗮ) :
    compress v b (t • v + (w : E)) = (b*t) • v + (w : E) := by
  rw [compress, axis_inner hv]
  module

lemma compress_symm (v : E) (b : ℝ) (x h : E) :
    ⟪x, compress v b h⟫ = ⟪compress v b x,h⟫ := by
  rw [compress, compress, inner_add_right, inner_add_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_comm x v]
  ring

lemma compress_norm {v : E} (hv : ‖v‖ = 1) (b : ℝ) (x : E) :
    ‖compress v b x‖ ^ 2 = ‖x‖ ^ 2 + (b^2 - 1) * ⟪v,x⟫ ^ 2 := by
  rw [compress, norm_add_sq_real, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm x v]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

@[fun_prop] lemma measurable_compress (v : E) (b : ℝ) : Measurable (compress v b) := by
  unfold compress
  fun_prop

lemma damp_law {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ^ 2 * (a + ρ ^ 2) = a) :
    (N).withDensity (fun t => ENNReal.ofReal (damp a (ρ*t))) =
      ENNReal.ofReal b • (N).map (fun t => b*t) := by
  let v : NNReal := ⟨b ^ 2, sq_nonneg _⟩
  have hv : v ≠ 0 := by
    have : 0 < (v : ℝ) := sq_pos_of_pos hb
    exact (show 0 < v by exact_mod_cast this).ne'
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  change _ = ENNReal.ofReal b • gaussianReal 0 v
  rw [gaussianReal_of_var_ne_zero _ hv, ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  congr 1
  funext t
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), ← ENNReal.ofReal_mul hb.le]
  congr 1
  have he : -t ^ 2 / (2 * 1) + -(ρ*t) ^ 2 / (2 * a) = -t ^ 2 / (2 * b ^ 2) := by
    field_simp
    linear_combination -t ^ 2 * h
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, damp, show (v : ℝ) = b ^ 2 from rfl]
  rw [mul_assoc, ← exp_add, he, Real.sqrt_mul (by positivity : 0 ≤ 2 * π) (b ^ 2),
    Real.sqrt_sq hb.le, mul_one]
  field_simp


theorem compressed_law {v : E} (hv : ‖v‖ = 1) {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b ^ 2 * (a + ρ ^ 2) = a) :
    (γ).withDensity (fun t => ENNReal.ofReal (damp a (ρ * ⟪v,t⟫))) =
      ENNReal.ofReal b • (γ).map (compress v b) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_smul_measure, smul_eq_mul, lintegral_map hf (by fun_prop),
    ← split_gaussian hv, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  simp only [Pi.mul_apply, axis_inner hv, compress_axis hv]
  let g (t : ℝ) := ∫⁻ w : (ℝ ∙ v)ᗮ, f (t • v + (w : E)) ∂stdGaussian _
  have mg : Measurable g := by unfold g; fun_prop
  have H := lintegral_withDensity_eq_lintegral_mul N
    (f := fun t => ENNReal.ofReal (damp a (ρ*t))) (by fun_prop) mg
  rw [damp_law ha hb h, lintegral_smul_measure, smul_eq_mul, lintegral_map mg (by fun_prop)] at H
  refine Eq.trans ?_ H.symm
  apply lintegral_congr
  intro t
  exact lintegral_const_mul _ (by fun_prop)

lemma integral_compress {v : E} (hv : ‖v‖ = 1) {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b ^ 2 * (a + ρ ^ 2) = a) {f : E → ℝ} (hf : Measurable f) :
    (∫ t, damp a (ρ * ⟪v,t⟫) * f t ∂γ) = b * ∫ t, f (compress v b t) ∂γ := by
  have H := integral_withDensity_eq_integral_toReal_smul (μ := γ)
    (f := fun t => ENNReal.ofReal (damp a (ρ * ⟪v,t⟫))) (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
  rw [compressed_law hv ha hb h, integral_smul_measure, integral_map
    (measurable_compress ..).aemeasurable hf.aestronglyMeasurable] at H
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (damp_pos _ _).le] using H.symm

end TruthMines.SphericalSlicing
