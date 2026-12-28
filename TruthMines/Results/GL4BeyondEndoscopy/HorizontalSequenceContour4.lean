-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticYunReflectionGrowth4
public import TruthMines.Results.GL4BeyondEndoscopy.GaussianMellinInversion4
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Exact Cauchy contour movement along phase-avoiding heights

Only a sequence of horizontal heights is required, with absolutely
integrable vertical boundary values. The genuine Hecke estimates are
thus sufficient even though their finite-difference denominators
vanish at other heights.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Complex
open scoped Classical Topology Interval

namespace TruthMines.Results.GL4BeyondEndoscopy

@[fun_prop]
theorem continuous_vertical4 (x : ℝ) : Continuous (vertical4 x) := by unfold vertical4; fun_prop

def horizontalHeight4 (n : ℕ) : ℝ := (2*(n:ℝ)+1)*Real.pi

theorem horizontalHeight4_pos (n : ℕ) : 0<horizontalHeight4 n := by
  unfold horizontalHeight4
  positivity

theorem horizontalHeight4_tendsto : Tendsto horizontalHeight4 atTop atTop := by
  unfold horizontalHeight4
  have h := tendsto_natCast_atTop_atTop (R:=ℝ)
  exact ((tendsto_atTop_add_const_right _ 1 (h.const_mul_atTop (by norm_num))).atTop_mul_const
    Real.pi_pos)

theorem horizontalHeight4_phase (x : ℝ) (n : ℕ) :
    quarticHorizontalPhase4 (vertical4 x (horizontalHeight4 n)) := by
  unfold quarticHorizontalPhase4
  have he : (vertical4 x (horizontalHeight4 n)).im=horizontalHeight4 n := by simp [vertical4]
  rw [he,horizontalHeight4]
  push_cast
  rw [show (2*(n:ℂ)+1)*(Real.pi:ℂ)*I=(n:ℂ)*(2*Real.pi*I)+Real.pi*I by push_cast; ring,
    Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,one_mul,Complex.exp_pi_mul_I]

theorem horizontalHeight4_phase_neg (x : ℝ) (n : ℕ) :
    quarticHorizontalPhase4 (vertical4 x (-horizontalHeight4 n)) := by
  have h := horizontalHeight4_phase x n
  unfold quarticHorizontalPhase4 at *
  simp only [vertical4,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,add_zero,zero_add] at *
  rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,h]
  norm_num

/-- A genuine holomorphic contour shift needs horizontal convergence only
at a sequence tending to infinity. -/
theorem vertical_shift_sequence4 (F : ℂ→ℂ) (x y : ℝ)
    (hxy : x≤y) (hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc x y})
    (hx : Integrable (fun t : ℝ=>F (vertical4 x t)))
    (hy : Integrable (fun t : ℝ=>F (vertical4 y t)))
    (hTop : Tendsto (fun n : ℕ=>∫ u : ℝ in x..y,F (vertical4 u (horizontalHeight4 n))) atTop (𝓝 0))
    (hBot : Tendsto (fun n : ℕ=>∫ u : ℝ in x..y,F (vertical4 u (-horizontalHeight4 n))) atTop (𝓝 0)) :
    (∫ t : ℝ,F (vertical4 x t))=∫ t : ℝ,F (vertical4 y t) := by
  have hX := intervalIntegral_tendsto_integral hx
    (tendsto_neg_atTop_atBot.comp horizontalHeight4_tendsto) horizontalHeight4_tendsto
  have hY := intervalIntegral_tendsto_integral hy
    (tendsto_neg_atTop_atBot.comp horizontalHeight4_tendsto) horizontalHeight4_tendsto
  have hRect (n : ℕ) :
      (∫ t : ℝ in (-horizontalHeight4 n)..(horizontalHeight4 n),F (vertical4 y t))-
      (∫ t : ℝ in (-horizontalHeight4 n)..(horizontalHeight4 n),F (vertical4 x t))=
      I⁻¹*((∫ u : ℝ in x..y,F (vertical4 u (horizontalHeight4 n)))-
        ∫ u : ℝ in x..y,F (vertical4 u (-horizontalHeight4 n))) := by
    let z₀ := vertical4 x (-horizontalHeight4 n)
    let z₁ := vertical4 y (horizontalHeight4 n)
    have hz₀r : z₀.re=x := by simp [z₀,vertical4]
    have hz₀i : z₀.im= -horizontalHeight4 n := by simp [z₀,vertical4]
    have hz₁r : z₁.re=y := by simp [z₁,vertical4]
    have hz₁i : z₁.im=horizontalHeight4 n := by simp [z₁,vertical4]
    have hDiff : DifferentiableOn ℂ F (uIcc z₀.re z₁.re ×ℂ uIcc z₀.im z₁.im) := by
      apply hF.mono
      intro z hz
      have hr := hz.1
      rwa [hz₀r,hz₁r,uIcc_of_le hxy] at hr
    have hC := integral_boundary_rect_eq_zero_of_differentiableOn F z₀ z₁ hDiff
    rw [hz₀r,hz₀i,hz₁r,hz₁i] at hC
    simp only [vertical4,smul_eq_mul,one_mul,neg_one_mul,mul_comm I] at hC ⊢
    have hlin : I*((∫ t : ℝ in (-horizontalHeight4 n)..(horizontalHeight4 n),
        F ((y:ℂ)+(t:ℂ)*I))-(∫ t : ℝ in (-horizontalHeight4 n)..(horizontalHeight4 n),
        F ((x:ℂ)+(t:ℂ)*I)))=
      (∫ u : ℝ in x..y,F ((u:ℂ)+(horizontalHeight4 n:ℂ)*I))-
      ∫ u : ℝ in x..y,F ((u:ℂ)+((-horizontalHeight4 n:ℝ):ℂ)*I) := by
      linear_combination hC
    rw [←hlin,inv_mul_cancel_left₀ I_ne_zero]
  have hR := (hTop.sub hBot).const_mul (I:ℂ)⁻¹
  have hr0 : Tendsto (fun n : ℕ=>
    (∫ t : ℝ in (-horizontalHeight4 n)..(horizontalHeight4 n),F (vertical4 y t))-
    (∫ t : ℝ in (-horizontalHeight4 n)..(horizontalHeight4 n),F (vertical4 x t))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using hR.congr (fun n=>(hRect n).symm)
  exact (sub_eq_zero.mp (tendsto_nhds_unique (hY.sub hX) hr0)).symm

/-- Gaussian Mellin descent at the center of a simple pole. Its two
boundary integrals differ by the exact complex residue factor 2π. -/
theorem gaussianMellin_center4 (x : ℝ) (hx : 0<x) :
    ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,gaussianMellinTilde (vertical4 x t))=1/2 := by
  have h := gaussianCutoffF_eq_mellinIntegral4 x 1 hx zero_lt_one
  rw [show (gaussianCutoffF 1:ℂ)=1/2 by
    unfold gaussianCutoffF
    rw [ite_eq_left zero_lt_one,Real.log_one,zero_div]
    rw [show (∫ w in Ioi (0:ℝ),Real.exp (-(w^2)))=Real.sqrt Real.pi/2 by
      simpa only [neg_one_mul,div_one] using integral_gaussian_Ioi (1:ℝ)]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
    ] at h
  simpa using h.symm

theorem gaussianMellin_neg4 (z : ℂ) : gaussianMellinTilde (-z)= -gaussianMellinTilde z := by
  simp [gaussianMellinTilde,div_neg]

theorem gaussianMellin_center_neg4 (x : ℝ) (hx : 0<x) :
    ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,gaussianMellinTilde (vertical4 (-x) t))= -(1/2) := by
  have hf (t : ℝ) : vertical4 (-x) t= -vertical4 x (-t) := by simp [vertical4]; ring
  simp_rw [hf,gaussianMellin_neg4,integral_neg]
  rw [integral_neg_eq_self (fun t : ℝ=>gaussianMellinTilde (vertical4 x t)) volume,mul_neg,
    gaussianMellin_center4 x hx]

end TruthMines.Results.GL4BeyondEndoscopy
