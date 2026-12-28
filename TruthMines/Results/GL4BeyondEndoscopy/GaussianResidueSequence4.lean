-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.HorizontalSequenceContour4
public import Mathlib.Analysis.Calculus.DSlope

/-! # Single-pole Gaussian contour shift on the genuine horizontal sequence -/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Complex
open scoped Classical Topology Interval

namespace TruthMines.Results.GL4BeyondEndoscopy

theorem integrable_gaussianMellin_vertical4 (x : ℝ) (hx : x≠0) :
    Integrable (fun t : ℝ=>gaussianMellinTilde (vertical4 x t)) := by
  have hI := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).const_mul
    (Real.exp (x^2)/|x|)
  have hC : Continuous (fun t : ℝ=>gaussianMellinTilde (vertical4 x t)) := by
    unfold gaussianMellinTilde
    apply Continuous.div
    · unfold vertical4; fun_prop
    · unfold vertical4; fun_prop
    · intro t h
      apply hx
      simpa [vertical4] using congrArg Complex.re h
  apply hI.mono' hC.aestronglyMeasurable
  filter_upwards with t
  have h := norm_gaussianMellinTilde_le (u:=vertical4 x t) (by simpa [vertical4] using hx)
  simpa [vertical4] using h

/-- Subtracting the canonical Gaussian simple pole produces an entire
dslope. The Cauchy argument then yields the exact residue along the
phase-avoiding sequence. -/
theorem gaussianMellin_shift_residue4 (F : ℂ→ℂ) (x : ℝ) (hx : 0<x)
    (hF : Differentiable ℂ F)
    (h₁ : Integrable (fun t : ℝ=>F (vertical4 x t)*gaussianMellinTilde (vertical4 x t)))
    (h₂ : Integrable (fun t : ℝ=>F (vertical4 (-x) t)*gaussianMellinTilde (vertical4 (-x) t)))
    (B : ℝ) (hB : 0≤B)
    (hbound : ∀ u : ℝ, u∈Icc (-x) x → ∀ n : ℕ, ∀ sgn : ℝ, sgn^2=1 →
      ‖F (vertical4 u (sgn*horizontalHeight4 n))*Complex.exp ((vertical4 u (sgn*horizontalHeight4 n))^2)‖≤
        B*Real.exp (-(1/2:ℝ)*(horizontalHeight4 n)^2)) :
    ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,F (vertical4 x t)*gaussianMellinTilde (vertical4 x t))=
      F 0+((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,F (vertical4 (-x) t)*gaussianMellinTilde (vertical4 (-x) t)) := by
  let H := fun z : ℂ=>dslope F 0 z*Complex.exp (z^2)
  have hH : Differentiable ℂ H := by
    have hD : Differentiable ℂ (dslope F 0) := by
      rw [←differentiableOn_univ,Complex.differentiableOn_dslope univ_mem]
      exact hF.differentiableOn
    exact hD.mul ((differentiable_id.pow 2).cexp)
  have hEq (z : ℂ) (hz : z≠0) :
      H z= F z*gaussianMellinTilde z-F 0*gaussianMellinTilde z := by
    dsimp [H,gaussianMellinTilde]
    have he := sub_smul_dslope F 0 z
    simp only [sub_zero,smul_eq_mul] at he
    have he' : dslope F 0 z=(F z-F 0)/z := (eq_div_iff hz).mpr (by rw [mul_comm]; exact he)
    rw [he']
    ring
  have hne (v : ℝ) (hv : v≠0) (t : ℝ) : vertical4 v t≠0 := by
    intro h
    exact hv (by simpa [vertical4] using congrArg Complex.re h)
  have hHA : Integrable (fun t : ℝ=>H (vertical4 x t)) := by
    simp_rw [hEq _ (hne x hx.ne' _)]
    exact h₁.sub ((integrable_gaussianMellin_vertical4 x hx.ne').const_mul (F 0))
  have hHB : Integrable (fun t : ℝ=>H (vertical4 (-x) t)) := by
    simp_rw [hEq _ (hne (-x) (neg_ne_zero.mpr hx.ne') _)]
    exact h₂.sub ((integrable_gaussianMellin_vertical4 (-x) (neg_ne_zero.mpr hx.ne')).const_mul (F 0))
  have hsBound (sgn : ℝ) (hsgn : sgn^2=1) :
      Tendsto (fun n : ℕ=>∫ u : ℝ in (-x)..x,H (vertical4 u (sgn*horizontalHeight4 n))) atTop (𝓝 0) := by
    have hsgnabs : |sgn|=1 := by nlinarith [sq_abs sgn,abs_nonneg sgn]
    let K := B+‖F 0‖*Real.exp (x^2)
    have hK : 0≤K := add_nonneg hB (by positivity)
    have ht : ∀ᶠ n : ℕ in atTop, 1≤horizontalHeight4 n :=
      horizontalHeight4_tendsto.eventually (Ici_mem_atTop 1)
    have hNorm (n : ℕ) (hn : 1≤horizontalHeight4 n) (u : ℝ) (hu : u∈uIcc (-x) x) :
        ‖H (vertical4 u (sgn*horizontalHeight4 n))‖≤
          K*Real.exp (-(1/2:ℝ)*(horizontalHeight4 n)^2) := by
      rw [uIcc_of_le (by linarith)] at hu
      let z := vertical4 u (sgn*horizontalHeight4 n)
      have him : z.im=sgn*horizontalHeight4 n := by simp [z,vertical4]
      have hre : z.re=u := by simp [z,vertical4]
      have hnorm : 1≤‖z‖ := by
        have h := Complex.abs_im_le_norm z
        rw [him,abs_mul,hsgnabs,one_mul,abs_of_nonneg (horizontalHeight4_pos n).le] at h
        exact hn.trans h
      have hz : z≠0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hnorm).ne'
      have hexp : ‖Complex.exp (z^2)‖≤Real.exp (x^2)*Real.exp (-(1/2:ℝ)*(horizontalHeight4 n)^2) := by
        rw [Complex.norm_exp,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [pow_two,Complex.mul_re,hre,him,←pow_two (sgn*horizontalHeight4 n),mul_pow,hsgn,one_mul]
        have hh : |u|≤x := abs_le.mpr hu
        nlinarith [sq_abs u,mul_nonneg (sub_nonneg.mpr hh) (by positivity : 0≤x+|u|),
          sq_nonneg (horizontalHeight4 n)]
      have he : H z=(F z*Complex.exp (z^2)-F 0*Complex.exp (z^2))/z := by
        rw [hEq z hz,gaussianMellinTilde]
        ring
      rw [he,norm_div]
      apply (div_le_self (norm_nonneg _) hnorm).trans
      apply (norm_sub_le _ _).trans
      rw [norm_mul (F 0)]
      exact (add_le_add (hbound u hu n sgn hsgn) (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))).trans_eq (by dsimp [K]; ring)
    have hdecay : Tendsto (fun n : ℕ=>
        K * |x-(-x)| * Real.exp (-(1/2:ℝ)*(horizontalHeight4 n)^2)) atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop (show (2:ℕ)≠0 by decide) : Tendsto (fun t : ℝ=>t^2) atTop atTop).comp horizontalHeight4_tendsto
      have he := Real.tendsto_exp_atBot.comp
        (hpow.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ)<0))
      simpa using he.const_mul (K * |x-(-x)|)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _=>norm_nonneg _) ?_ hdecay
    filter_upwards [ht] with n hn
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu=>hNorm n hn u (uIoc_subset_uIcc hu))).trans_eq (by ring)
  have hShift := vertical_shift_sequence4 H (-x) x (by linarith) hH.differentiableOn
    hHB hHA (by simpa using hsBound 1 (by norm_num)) (by simpa using hsBound (-1) (by norm_num))
  have hp (t : ℝ) := hEq (vertical4 x t) (hne x hx.ne' t)
  have hn (t : ℝ) := hEq (vertical4 (-x) t) (hne (-x) (neg_ne_zero.mpr hx.ne') t)
  simp_rw [hp,hn] at hShift
  rw [integral_sub h₂ ((integrable_gaussianMellin_vertical4 (-x) (neg_ne_zero.mpr hx.ne')).const_mul (F 0)),
    integral_sub h₁ ((integrable_gaussianMellin_vertical4 x hx.ne').const_mul (F 0)),
    integral_const_mul,integral_const_mul] at hShift
  have hPos := gaussianMellin_center4 x hx
  have hNeg := gaussianMellin_center_neg4 x hx
  linear_combination (((2*Real.pi:ℝ):ℂ)⁻¹)*(-hShift)+F 0*hPos-F 0*hNeg

end TruthMines.Results.GL4BeyondEndoscopy
