module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Basic

/-! # Moving the inverse Mellin line using bounded strips

The Gaussian regulator removes any need to assume rapid decay inside the
vertical strip. Endpoint integrability suffices for its removal.
-/

@[expose] public section
noncomputable section
open Complex
open scoped Real

namespace TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

open ExtendedRiemannHypothesis.Rectangle MeasureTheory Filter Set
open scoped Topology

private theorem norm_stripKernel_split (ε c t x y : ℝ) :
    ‖stripKernel ε c t (xy x y)‖ =
      Real.exp (ε * (x - c) ^ 2 - t * x) * Real.exp (-ε * y ^ 2) := by
  rw [norm_stripKernel, ← Real.exp_add]
  congr 1
  ring

private theorem vertical_integrable (L : ℂ → ℂ) (hL : Continuous L) (hB : BoundedVerticalStrips L)
    {ε : ℝ} (hε : 0 < ε) (c t x : ℝ) :
    Integrable (fun y : ℝ => L (xy x y) * stripKernel ε c t (xy x y)) := by
  obtain ⟨C, hC⟩ := hB x x
  refine ((integrable_exp_neg_mul_sq hε).const_mul
    (C * Real.exp (ε * (x - c) ^ 2 - t * x))).mono' ?_ ?_
  · exact (hL.comp (by unfold xy; fun_prop) |>.mul
      (by unfold stripKernel xy; fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      rw [norm_mul, norm_stripKernel_split, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC _ (by simp)) (Real.exp_pos _).le) (Real.exp_pos _).le

private theorem norm_horizontal_bound (L : ℂ → ℂ) (hB : BoundedVerticalStrips L)
    (ε c t a b : ℝ) :
    ∃ K : ℝ, ∀ y : ℝ, ‖horizontalEdge (fun s => L s * stripKernel ε c t s) y a b‖ ≤
      K * Real.exp (-ε * y ^ 2) := by
  obtain ⟨C, hC⟩ := hB (min a b) (max a b)
  obtain ⟨D, hD⟩ := (isCompact_uIcc : IsCompact (uIcc a b)).exists_bound_of_continuousOn
    (f := fun x : ℝ => Real.exp (ε * (x-c)^2 - t*x)) (by fun_prop)
  refine ⟨(C * D * |b - a|) / ‖(2 * Real.pi * Complex.I : ℂ)‖, fun y => ?_⟩
  unfold horizontalEdge
  rw [norm_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [show C * D * |b - a| * Real.exp (-ε * y^2) =
    C * D * Real.exp (-ε*y^2) * |b-a| by ring]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
  have hCx : ‖L (xy x y)‖ ≤ C := hC _ (by simpa [uIcc] using hx')
  have hDx : Real.exp (ε * (x-c)^2 - t*x) ≤ D := by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hD x hx'
  rw [norm_mul, norm_stripKernel_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hCx hDx (Real.exp_pos _).le ((norm_nonneg _).trans hCx))
    (Real.exp_pos _).le

/-- A bounded entire function has equal Gaussian-regularized contour integrals
on any two vertical lines, for a fixed positive regularizing parameter. -/
theorem shift_gaussian (L : ℂ → ℂ) (hL : Differentiable ℂ L) (hB : BoundedVerticalStrips L)
    {ε : ℝ} (hε : 0 < ε) (c t a b : ℝ) :
    (∫ y : ℝ, L (xy b y) * stripKernel ε c t (xy b y)) =
    (∫ y : ℝ, L (xy a y) * stripKernel ε c t (xy a y)) := by
  let F (s : ℂ) := L s * stripKernel ε c t s
  obtain ⟨K, hK⟩ := norm_horizontal_bound L hB ε c t a b
  have hdec : Tendsto (fun H : ℝ => K * Real.exp (-ε * H^2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.mpr hε))).const_mul K
  have ht : Tendsto (fun H : ℝ => horizontalEdge F H a b) atTop (𝓝 0) :=
    squeeze_zero_norm (fun h => hK h) hdec
  have hb : Tendsto (fun H : ℝ => horizontalEdge F (-H) a b) atTop (𝓝 0) :=
    squeeze_zero_norm (fun h => by simpa only [neg_sq] using hK (-h)) hdec
  have hv (x : ℝ) : Tendsto (fun H : ℝ => verticalEdge F x (-H) H) atTop
      (𝓝 ((∫ y : ℝ, F (xy x y)) / (2 * Real.pi : ℂ))) :=
    (intervalIntegral_tendsto_integral (vertical_integrable L hL.continuous hB hε c t x)
      tendsto_neg_atTop_atBot tendsto_id).div_const _
  have hlim := (ht.sub hb).congr (fun h => (shift_finite L hL ε c t a b h).symm)
  have h := tendsto_nhds_unique ((hv b).sub (hv a)) hlim
  rw [sub_self, sub_eq_zero, div_left_inj' (by exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero))] at h
  exact h

private theorem gaussian_limit (L : ℂ → ℂ) (hc : Continuous L) (x t : ℝ)
    (hV : VerticalIntegrable L x) :
    Tendsto (fun n : ℕ => ∫ y : ℝ,
      L (xy x y) * stripKernel (1 / ((n : ℝ) + 1)) 0 t (xy x y)) atTop
      (𝓝 (∫ y : ℝ, L (xy x y) * Complex.exp (-(t : ℂ) * xy x y))) := by
  apply tendsto_integral_of_dominated_convergence
    (fun y : ℝ => ‖L (xy x y)‖ * Real.exp (x ^ 2 - t * x))
  · intro n
    exact (hc.comp (by unfold xy; fun_prop) |>.mul
      (by unfold stripKernel xy; fun_prop)).aestronglyMeasurable
  · exact hV.norm.mul_const _
  · intro n
    apply Eventually.of_forall
    intro y
    rw [norm_mul, norm_stripKernel, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [mul_nonneg hpos (sq_nonneg y), mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg x)]
  · apply Eventually.of_forall
    intro y
    have hlim : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hn := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [Function.comp_def, Complex.ofReal_zero] using ((Complex.continuous_ofReal.tendsto 0).comp hn)
    have he := ((hlim.mul_const ((xy x y - (0 : ℝ)) ^ 2)).sub_const ((t : ℂ) * xy x y)).cexp
    simpa [stripKernel, neg_mul] using he.const_mul (L (xy x y))

/-- Unregularized shift: for an entire function bounded on strips,
integrability on the two boundary lines suffices. -/
theorem shift_exp (L : ℂ → ℂ) (hL : Differentiable ℂ L) (hB : BoundedVerticalStrips L)
    (a b t : ℝ) (ha : VerticalIntegrable L a) (hb : VerticalIntegrable L b) :
    (∫ y : ℝ, L (xy b y) * Complex.exp (-(t : ℂ) * xy b y)) =
    (∫ y : ℝ, L (xy a y) * Complex.exp (-(t : ℂ) * xy a y)) := by
  apply tendsto_nhds_unique (gaussian_limit L hL.continuous b t hb)
  exact (gaussian_limit L hL.continuous a t ha).congr fun n =>
    (shift_gaussian L hL hB (by positivity : 0 < 1 / ((n : ℝ) + 1)) 0 t a b).symm

/-- The actual inverse Mellin transform, without any regularization or
extra decay hypothesis between the lines. -/
theorem mellinInv_line_shift (L : ℂ → ℂ) (hL : Differentiable ℂ L) (hB : BoundedVerticalStrips L)
    (a b : ℝ) (ha : VerticalIntegrable L a) (hb : VerticalIntegrable L b) {u : ℝ} (hu : 0 < u) :
    mellinInv b L u = mellinInv a L u := by
  have hline (x : ℝ) : (∫ y : ℝ, (u : ℂ) ^ (-(x + y * I : ℂ)) • L (x + y * I)) =
      ∫ y : ℝ, L (xy x y) * Complex.exp (-(Real.log u : ℂ) * xy x y) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      dsimp only
      rw [smul_eq_mul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
        ← Complex.ofReal_log hu.le]
      simp only [xy, neg_mul, mul_neg, mul_comm]
  unfold mellinInv
  rw [hline, hline, shift_exp L hL hB a b (Real.log u) ha hb]

end TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
