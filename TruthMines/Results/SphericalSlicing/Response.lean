module

public import TruthMines.Results.SphericalSlicing.Approximation
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Integrability and the single-scale representation
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def response (f : E → ℝ) (r : ℝ) (h y : E) := coat f y * ridge r h y

def cost (r : ℝ) := (1+r^2) / r^3

lemma cost_pos {r : ℝ} (hr : 0 < r) : 0 < cost r := by unfold cost; positivity

omit [InnerProductSpace ℝ E] in
lemma factor_bound {r : ℝ} (hr : 0 < r) (y : E) :
    (r^2 + ‖y‖^2) / r^3 / (1 + ‖y‖^2) ≤ cost r := by
  rw [cost]
  field_simp
  nlinarith [sq_nonneg (r*‖y‖)]

lemma OddTest.response_bound {f : E → ℝ} (hf : OddTest f) {r : ℝ} (hr : 0 < r) (h y : E) :
    ‖response f r h y‖ ≤ ‖h‖ * (cost r * ‖y‖^2) := by
  rw [Real.norm_eq_abs, response, coat, ridge, abs_mul, abs_div, abs_of_pos (by positivity :
    0 < 1+‖y‖^2), abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (r^2+‖y‖^2)/r^3),
    abs_of_pos (damp_pos ..)]
  calc
    _ = ((r^2+‖y‖^2)/r^3/(1+‖y‖^2)) * |f y| * |⟪y,h⟫| * damp (r^2) ⟪y,h⟫ := by ring
    _ ≤ cost r * ‖y‖ * (‖y‖ * ‖h‖) * 1 := by
      have := damp_pos (r^2) ⟪y,h⟫
      have hp := cost_pos hr
      gcongr
      · exact factor_bound hr y
      · exact hf.bound y
      · exact abs_real_inner_le_norm ..
      · exact damp_le_one (sq_pos_of_pos hr) _
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

def coefficient (f : E → ℝ) (r : ℝ) (h : E) := ∫ y, response f r h y ∂γ

lemma int_sq : Integrable (fun y : E => ‖y‖^2) γ :=
  (IsGaussian.memLp_id _ (↑(2:ℕ)) (by simp)).integrable_norm_pow (by decide)

namespace OddTest

variable {f : E → ℝ} (hf : OddTest f) {r : ℝ}
include hf

lemma measurable_response (r : ℝ) : Measurable (Function.uncurry (response f r)) := by
  have := hf.continuous.measurable
  unfold Function.uncurry response coat ridge
  fun_prop

lemma measurable_coefficient (r : ℝ) : Measurable (coefficient f r) :=
  measurable_integral (hf.measurable_response r)

lemma response_integrable (hr : 0 < r) (h : E) : Integrable (response f r h) γ :=
  ((int_sq.const_mul (cost r)).const_mul ‖h‖).mono'
    ((hf.measurable_response r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y => hf.response_bound hr h y)

lemma product_integrable (hr : 0 < r) :
    Integrable (Function.uncurry (response f r)) (Measure.prod γ γ) := by
  refine (IsGaussian.integrable_id.norm.mul_prod (int_sq.const_mul (cost r))).mono'
    (hf.measurable_response r).aestronglyMeasurable ?_
  exact ae_of_all _ fun p => hf.response_bound hr p.1 p.2

lemma coefficient_integrable (hr : 0 < r) : Integrable (coefficient f r) γ :=
  (hf.product_integrable hr).integral_prod_left

lemma single_scale (hr : 0 < r) {x : E} (hx : ‖x‖ = 1) :
    (∫ h, coefficient f r h * Real.sign ⟪x,h⟫ ∂γ) =
      ∫ y, coat f y * (moment * ⟪x,y⟫ / √(r^2 + ‖y - ⟪x,y⟫ • x‖^2)) ∂γ := by
  have hi := (hf.product_integrable hr).mul_bdd
    (g := fun p => Real.sign ⟪x,p.1⟫) (c := 1)
    (by apply Measurable.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun p => by simpa using sign_bound ⟪x,p.1⟫)
  have H := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  simp only [Function.uncurry_apply_pair, integral_mul_const] at H
  refine H.trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [response, mul_assoc (coat f _), integral_const_mul, ridge_identity hx hr]

end OddTest


def width (j : ℕ) (ε : ℝ) := ε * √((j:ℝ)+1)

lemma width_pos (j : ℕ) {ε : ℝ} (he : 0 < ε) : 0 < width j ε := by
  unfold width
  positivity

lemma OddTest.smooth_zero {f : E → ℝ} (hf : OddTest f) {ε : ℝ} (he : 0 < ε)
    (j : ℕ) {x : E} (hx : ‖x‖ = 1) :
    moment * smooth f ε 0 j x = ε * ∫ h, coefficient f (width j ε) h * Real.sign ⟪x,h⟫ ∂γ := by
  rw [hf.single_scale (width_pos j he) hx, smooth, ← integral_const_mul, ← integral_const_mul ε]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have H (s : ℝ) : √(width j ε ^ 2 + s^2) = ε * √((j:ℝ)+1+(s/ε)^2) := by
    rw [width, mul_pow, sq_sqrt (by positivity),
      show ε^2 * ((j:ℝ)+1) + s^2 = ε^2 * ((j:ℝ)+1+(s/ε)^2) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq he.le]
  dsimp only
  rw [integrand, profile_zero, H]
  field_simp

end TruthMines.SphericalSlicing
