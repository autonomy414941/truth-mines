module

public import TruthMines.Results.SphericalSlicing.Statement
public import TruthMines.Results.SphericalSlicing.Smooth
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Approximation on the sphere

The coefficient of the original odd test is independent of the evaluation
point. An additional factor of ε is gained in the uniform error.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma integral_error {A : Type*} [MeasurableSpace A] {μ : Measure A} {f g D : A → ℝ}
    (hi : Integrable f μ) (hj : Integrable g μ) (hd : Integrable D μ)
    (h : ∀ᵐ a ∂μ, |f a - g a| ≤ D a) :
    |(∫ a, f a ∂μ) - ∫ a, g a ∂μ| ≤ ∫ a, D a ∂μ := by
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hd (h.mono fun a ha => by simpa using ha)

private lemma point_error {f : E → ℝ} (hf : OddTest f) {x : E} (hx : ‖x‖ = 1)
    {n : ℕ} (ε c : ℝ) (J : Model n ≃ₗᵢ[ℝ] (ℝ ∙ x)ᗮ) (w : Model n) :
    |integrand f ε n 0 x (c • x + (↑(J w) : E)) -
      (axialWeight c * f x) * profile n 0 (‖w‖/ε)| ≤
        (7 * |c|) * (‖w‖ * profile n 0 (‖w‖/ε)) := by
  have hw : ‖(↑(J w) : E)‖ = ‖w‖ := J.norm_map _
  have h := hf.coat_lip (c • x + (↑(J w) : E)) (c • x)
  rw [add_sub_cancel_left, hw] at h
  rw [integrand, axis_inner hx, add_sub_cancel_left, hw, axialWeight, ← hf.coat_axis hx,
    ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (profile_pos ..)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg c))
    (profile_pos ..).le).trans (le_of_eq (by ring))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

lemma integrable_axial : Integrable axialWeight N := by
  refine (integrable_const 1).mono' (by apply Measurable.aestronglyMeasurable; unfold axialWeight; fun_prop) (ae_of_all _ fun c => ?_)
  rw [Real.norm_eq_abs, axialWeight, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith

lemma axial_pos : 0 < axial :=
  gauss_pos integrable_axial (by intro c hc; unfold axialWeight; positivity)

private lemma tail_integrable (n : ℕ) (ε : ℝ) :
    Integrable (fun w : Model n => ‖w‖ * profile n 0 (‖w‖/ε)) (stdGaussian _) := by
  refine IsGaussian.integrable_id.norm.mul_bdd (c := 1)
    (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (profile_pos ..)]
  exact profile_le_one ..

theorem OddTest.approximation {f : E → ℝ} (hf : OddTest f) {n : ℕ}
    (hd : Module.finrank ℝ E = n+1) (ε : ℝ) {x : E} (hx : ‖x‖ = 1) :
    |smooth f ε n 0 x - axial * mass n ε * f x| ≤ 7 * moment * tail n ε := by
  obtain ⟨J, hJ⟩ := model_split hd hx
  let G := Measure.prod N (stdGaussian (Model n))
  let T (p : ℝ × Model n) := p.1 • x + (↑(J p.2) : E)
  have ht : Measurable T := by unfold T; fun_prop
  have h1 := hf.integrable_integrand ε n 0 x
  rw [← hJ] at h1
  have h2 := (integrable_axial.mul_const (f x)).mul_prod (weight_integrable_gaussian n ε)
  have h3 := ((show Integrable (fun t : ℝ => |t|) N from IsGaussian.integrable_id.abs).const_mul 7
    ).mul_prod (tail_integrable n ε)
  have H := integral_error (h1.comp_measurable ht) h2 h3 (ae_of_all G fun p =>
    point_error hf hx ε p.1 J p.2)
  rw [show smooth f ε n 0 x = ∫ y, integrand f ε n 0 x y ∂γ by rfl, ← hJ,
    integral_map ht.aemeasurable h1.aestronglyMeasurable]
  rw [integral_prod_mul (fun t => axialWeight t * f x)
      (fun w : Model n => profile n 0 (‖w‖/ε)),
    integral_prod_mul (fun t : ℝ => 7 * |t|)
      (fun w : Model n => ‖w‖ * profile n 0 (‖w‖/ε)), integral_mul_const, integral_const_mul] at H
  rw [mul_right_comm axial]
  exact H

end TruthMines.SphericalSlicing
