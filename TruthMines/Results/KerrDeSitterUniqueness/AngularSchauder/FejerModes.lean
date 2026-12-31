/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.FejerProbability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Exact Fejér cosine-mode expansion for the reflected periodic class -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped NNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Bott

/-- The Fourier coefficient of the order-N normalized Fejér kernel;
frequencies outside the finite band have coefficient zero. -/
def fejerMode (N : ℕ) (k : ℤ) : ℝ :=
  if k ∈ Finset.Icc (-(N:ℤ)) N then 1-(|k|:ℝ)/(N+1) else 0

theorem fejerKernel_real_modes (N : ℕ) (t : ℝ) :
    fejerKernel N t=∑ k∈Finset.Icc (-(N:ℤ)) N,fejerMode N k*Real.cos ((k:ℝ)*t) := by
  have h := congrArg Complex.re (fejerKernel_eq_sum N t)
  rw [Complex.ofReal_re,Complex.re_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (k:ℂ)*(t:ℂ)=((k:ℝ)*t:ℝ) by push_cast; rfl,
    show (1-((|k|:ℝ):ℂ)/(((N:ℝ)+1:ℝ):ℂ))=(fejerMode N k:ℂ) by unfold fejerMode; rw [ite_eq_left hk]; push_cast; rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]

private theorem sine_mode_odd_integral {g : ℝ→ℝ}
    (he : ∀ x,g (-x)=g x) (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi,Real.sin ((k:ℝ)*t)*g t=0 := by
  let h := fun t=>Real.sin ((k:ℝ)*t)*g t
  have hh : (fun t=>h (-t))=fun t=> -h t := by
    funext t
    simp [h,mul_neg,Real.sin_neg,he]
  have hi := intervalIntegral.integral_comp_neg h (a:= -Real.pi) (b:=Real.pi)
  rw [hh,intervalIntegral.integral_neg,neg_neg] at hi
  change ∫ t in (-Real.pi)..Real.pi,h t=0
  linarith

private theorem cosine_mode_shift {g : ℝ→ℝ} (hg : Continuous g)
    (hp : Function.Periodic g (2*Real.pi)) (he : ∀ x,g (-x)=g x) (k : ℤ) (x : ℝ) :
    (∫ t in (-Real.pi)..Real.pi,Real.cos ((k:ℝ)*t)*g (x-t)) =
      Real.cos ((k:ℝ)*x)*(∫ t in (-Real.pi)..Real.pi,Real.cos ((k:ℝ)*t)*g t) := by
  let h := fun t=>Real.cos ((k:ℝ)*(x-t))*g t
  have hperiod : Function.Periodic h (2*Real.pi) := by
    intro t
    dsimp [h]
    rw [hp t,show (k:ℝ)*(x-(t+2*Real.pi)) =
      (k:ℝ)*(x-t)+((-k:ℤ):ℝ)*(2*Real.pi) by push_cast; ring,Real.cos_add_int_mul_two_pi]
  have hcomp := intervalIntegral.integral_comp_sub_left h (a:= -Real.pi) (b:=Real.pi) x
  have hs : (fun t=>h (x-t))=fun t=>Real.cos ((k:ℝ)*t)*g (x-t) := by
    funext t
    simp [h]
  rw [hs,show x- -Real.pi=x+Real.pi by ring] at hcomp
  have hshift := hperiod.intervalIntegral_add_eq (x-Real.pi) (-Real.pi)
  rw [show x-Real.pi+2*Real.pi=x+Real.pi by ring,show -Real.pi+2*Real.pi=Real.pi by ring] at hshift
  rw [hcomp,hshift,show h=(fun t=>Real.cos ((k:ℝ)*x)*(Real.cos ((k:ℝ)*t)*g t)+
      Real.sin ((k:ℝ)*x)*(Real.sin ((k:ℝ)*t)*g t)) from by
        funext t
        dsimp [h]
        rw [mul_sub,Real.cos_sub]
        ring]
  have hci : IntervalIntegrable (fun t=>Real.cos ((k:ℝ)*x)*(Real.cos ((k:ℝ)*t)*g t)) volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hg)).intervalIntegrable _ _
  have hsi : IntervalIntegrable (fun t=>Real.sin ((k:ℝ)*x)*(Real.sin ((k:ℝ)*t)*g t)) volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hg)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hci hsi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,sine_mode_odd_integral he k,mul_zero,add_zero]

/-- Fejér convolution of a continuous, separately reflected periodic
one-variable function has a true finite cosine expansion. -/
theorem fejerAverage_cosine_modes (N : ℕ) {g : ℝ→ℝ} (hg : Continuous g)
    (hp : Function.Periodic g (2*Real.pi)) (he : ∀ x,g (-x)=g x) (x : ℝ) :
    (∫ t,g (x-t) ∂fejerProbability N) =
      ∑ k∈Finset.Icc (-(N:ℤ)) N,
        ((2*Real.pi)⁻¹*fejerMode N k*
          (∫ t in (-Real.pi)..Real.pi,Real.cos ((k:ℝ)*t)*g t))*Real.cos ((k:ℝ)*x) := by
  rw [integral_fejerProbability]
  simp only [smul_eq_mul]
  simp_rw [fejerKernel_real_modes,Finset.sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul,cosine_mode_shift hg hp he k x]
    ring
  · intro k hk
    exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (hg.comp (continuous_const.sub continuous_id)))).intervalIntegrable _ _

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
