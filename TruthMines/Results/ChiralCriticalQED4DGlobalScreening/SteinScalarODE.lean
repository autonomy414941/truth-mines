/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Quantitative scalar Stein differential inequalities

Integrating-factor estimates for the characteristic and Laplace
functions, with the sharp factor used by the lattice argument.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

theorem steinCosine_ode_bound (a B : ℝ) (ha : 0≤a) (hB : 0≤B)
    (f f' : ℝ→ℝ) (hf : ∀ t,HasDerivAt f (f' t) t) (h0 : f 0=1)
    (herr : ∀ t∈Set.Icc (0:ℝ) 1,|f' t+a*t*f t|≤B) :
    |f 1-Real.exp (-(1/2:ℝ)*a)|≤B := by
  let E (t : ℝ) := Real.exp (a*(t^2-1)/2)
  let g (t : ℝ) := E t*f t
  let g' (t : ℝ) := E t*(f' t+a*t*f t)
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    have hE : HasDerivAt E (E t*(a*t)) t := by
      unfold E
      convert ((((hasDerivAt_id t).pow 2).sub_const 1).const_mul a |>.div_const 2).exp using 1 <;>
        simp; ring
    convert hE.mul (hf t) using 1
    unfold g'; ring
  have hG (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : ‖g' t‖≤B := by
    have hE : E t≤1 := Real.exp_le_one_iff.mpr (by
      have ht2 : t^2≤1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ht2)])
    unfold g'
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (herr t ht) (Real.exp_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_right hE hB)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) hG (convex_Icc (0:ℝ) 1)
    (show (0:ℝ)∈Set.Icc 0 1 by norm_num) (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
  unfold g E at h
  simp only [h0,one_pow,zero_pow (by decide : (2:ℕ)≠0),sub_self,zero_sub,mul_zero,zero_div,
    Real.exp_zero,one_mul,mul_one,sub_zero,norm_one,Real.norm_eq_abs] at h
  convert h using 2; ring

theorem steinLaplace_ode_bound (a Q B : ℝ) (ha : 0≤a) (haQ : a≤Q) (hB : 0≤B)
    (f f' : ℝ→ℝ) (hf : ∀ t,HasDerivAt f (f' t) t) (h0 : f 0=1)
    (herr : ∀ t∈Set.Icc (0:ℝ) 1,|f' t-a*t*f t|≤Real.exp (Q*t^2)*B) :
    Real.exp ((1/2:ℝ)*a)-Real.exp Q*B≤f 1 := by
  let E (t : ℝ) := Real.exp (a*(1-t^2)/2)
  let g (t : ℝ) := E t*f t
  let g' (t : ℝ) := E t*(f' t-a*t*f t)
  have hd (t : ℝ) : HasDerivAt g (g' t) t := by
    have hE : HasDerivAt E (E t*(-a*t)) t := by
      unfold E
      convert ((((hasDerivAt_id t).pow 2).const_sub 1).const_mul a |>.div_const 2).exp using 1 <;>
        simp; ring
    convert hE.mul (hf t) using 1
    unfold g'; ring
  have hG (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : ‖g' t‖≤Real.exp Q*B := by
    have ht2 : t^2≤1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hE : E t*Real.exp (Q*t^2)≤Real.exp Q := by
      unfold E
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (show 0≤Q-a/2 by linarith)]
    unfold g'
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (herr t ht) (Real.exp_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hE hB)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) hG (convex_Icc (0:ℝ) 1)
    (show (0:ℝ)∈Set.Icc 0 1 by norm_num) (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
  unfold g E at h
  simp only [h0,one_pow,zero_pow (by decide : (2:ℕ)≠0),sub_self,sub_zero,mul_zero,zero_div,
    Real.exp_zero,one_mul,mul_one,norm_one,Real.norm_eq_abs] at h
  have hb := (abs_le.mp h).1
  rw [show a/2=(1/2:ℝ)*a by ring] at hb
  linarith

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
