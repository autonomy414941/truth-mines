/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAngularUnitCoupledBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftDensityGradientL5
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxialFlatKernelMasses
import Mathlib.Tactic

/-! # Ordinary flat meridional fifth and fourth derivative moments

The true Euclidean linear section has operator norm at most one.
It is required to map the actual planar integration domain into the
admitted lifted half ball, and to be a genuine right inverse of its
projection there. The bounded derivative of the remainder and the
flat L5 Newton-gradient majorant thus bound the actual derivative
of the original field along this section.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem angular_meridional_derivative_le {n:ℕ}(projection:Euclidean n→Euclidean 2)
    (s:Euclidean 2→L[ℝ]Euclidean n)(hs:‖s‖≤1)
    (w w₀:Euclidean n→ℝ)(hw:ContDiff ℝ ∞ w)(h₀:ContDiff ℝ ∞ w₀)
    (G:Euclidean 2→ℝ)(_hG0:∀z,0≤G z){L:ℝ}(_hL:0≤L)
    (z:Euclidean 2)(hsec:projection (s z)=z)
    (hRem:‖fderiv ℝ (w-w₀) (s z)‖≤L)
    (hNew:‖fderiv ℝ w₀ (s z)‖≤G (projection (s z))):
    ‖fderiv ℝ (w∘s) z‖≤L+G z:=by
  have hD:fderiv ℝ (w∘s) z=(fderiv ℝ w (s z)).comp s:=
    ((hw.differentiable (by simp) (s z)).hasFDerivAt.comp z s.hasFDerivAt).fderiv
  have hE:fderiv ℝ (w-w₀) (s z)=fderiv ℝ w (s z)-fderiv ℝ w₀ (s z):=
    ((hw.differentiable (by simp) _).hasFDerivAt.sub
      (h₀.differentiable (by simp) _).hasFDerivAt).fderiv
  rw [hsec] at hNew
  calc
    _≤‖fderiv ℝ w (s z)‖*‖s‖:=by rw [hD];exact ContinuousLinearMap.opNorm_comp_le _ _
    _≤‖fderiv ℝ w (s z)‖:=mul_le_of_le_one_right (norm_nonneg _) hs
    _=‖fderiv ℝ (w-w₀) (s z)+fderiv ℝ w₀ (s z)‖:=by rw [hE,sub_add_cancel]
    _≤‖fderiv ℝ (w-w₀) (s z)‖+‖fderiv ℝ w₀ (s z)‖:=norm_add_le _ _
    _≤L+G z:=add_le_add hRem hNew

private theorem fourth_le_one_add_fifth {x:ℝ}(hx:0≤x):x^4≤1+x^5:=by
  by_cases h:x≤1
  · have H:x^4≤1:=by simpa using pow_le_pow_left₀ hx h 4
    exact H.trans (le_add_of_nonneg_right (pow_nonneg hx _))
  · have h1:1≤x:=le_of_not_ge h
    have H:x^4≤x^5:=(le_mul_of_one_le_right (pow_nonneg hx 4) h1).trans_eq (by ring)
    linarith only [H]

/-- Exact values of the unweighted ordinary fifth and fourth moments.
The measure ceiling is an explicit bound on the planar set itself. -/
theorem angular_meridional_derivative_moments {n:ℕ}
    (projection:Euclidean n→Euclidean 2)
    (s:Euclidean 2→L[ℝ]Euclidean n)(hs:‖s‖≤1)
    (w w₀:Euclidean n→ℝ)(hw:ContDiff ℝ ∞ w)(h₀:ContDiff ℝ ∞ w₀)
    (G:Euclidean 2→ℝ)(hG:Measurable G)(hG0:∀x,0≤G x)
    {L N A:ℝ}(hL:0≤L)(hN:0≤N)(hA:0≤A)(hGN:flatPotentialMomentFive G≤ENNReal.ofReal N)
    (D:Set (Euclidean 2))(hD:MeasurableSet D)(hvol:volume D≤ENNReal.ofReal A)
    (c:Euclidean n)(hsec:∀z∈D,s z∈closedBall c (1/2) ∧ projection (s z)=z)
    (hRem:∀x∈closedBall c (1/2),‖fderiv ℝ (w-w₀) x‖≤L)
    (hNew:∀x∈closedBall c (1/2),‖fderiv ℝ w₀ x‖≤G (projection x)):
    let F:=fun z=>‖fderiv ℝ (w∘s) z‖
    let K:=32*(L^5*A+N)
    IntegrableOn (fun z=>F z^5) D ∧
      (∫ z in D,F z^5)≤K ∧
      IntegrableOn (fun z=>F z^4) D ∧
      (∫ z in D,F z^4)≤A+K:=by
  let F:=fun z=>‖fderiv ℝ (w∘s) z‖
  let K:=32*(L^5*A+N)
  have hK:0≤K:=by dsimp[K];positivity
  have hF:Measurable F:=((hw.comp s.contDiff).continuous_fderiv (by simp)).norm.measurable
  have hF0(z:Euclidean 2):0≤F z:=norm_nonneg _
  have hpoint(z:Euclidean 2)(hz:z∈D):F z≤L+G z:=
    angular_meridional_derivative_le projection s hs w w₀ hw h₀ G hG0 hL z (hsec z hz).2
      (hRem _ (hsec z hz).1) (hNew _ (hsec z hz).1)
  have h5(z:Euclidean 2)(hz:z∈D):ENNReal.ofReal (F z^5)≤
      (2:ℝ≥0∞)^5*((ENNReal.ofReal L)^5+(ENNReal.ofReal (G z))^5):=by
    rw [ENNReal.ofReal_pow (hF0 z)]
    refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hpoint z hz)) _).trans ?_
    rw [ENNReal.ofReal_add hL (hG0 z)]
    exact ennreal_add_pow_five_le _ _
  have hm5: (∫⁻ z in D,ENNReal.ofReal (F z^5))≤ENNReal.ofReal K:=by
    have H:(∫⁻ z in D,ENNReal.ofReal (F z^5))≤
        (2:ℝ≥0∞)^5*(∫⁻ z in D,(ENNReal.ofReal L)^5+(ENNReal.ofReal (G z))^5):=by
      have hm:Measurable (fun z:Euclidean 2=>(ENNReal.ofReal L)^5+(ENNReal.ofReal (G z))^5):=
        measurable_const.add (hG.ennreal_ofReal.pow_const 5)
      rw [←lintegral_const_mul _ hm]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hD] with z hz
      exact h5 z hz
    refine H.trans ?_
    rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ]
    have HG:(∫⁻ z in D,(ENNReal.ofReal (G z))^5)≤ENNReal.ofReal N:=by
      have H0:=setLIntegral_le_lintegral (μ:=(volume:Measure (Euclidean 2))) D (fun z=>(ENNReal.ofReal (G z))^5)
      unfold flatPotentialMomentFive at hGN
      simp only [ENNReal.rpow_ofNat] at hGN
      exact H0.trans hGN
    have H0: (ENNReal.ofReal L)^5*volume D+(∫⁻ z in D,(ENNReal.ofReal (G z))^5)≤
        ENNReal.ofReal (L^5*A+N):=by
      rw [ENNReal.ofReal_add (mul_nonneg (pow_nonneg hL _) hA) hN,
        ENNReal.ofReal_mul (pow_nonneg hL _),ENNReal.ofReal_pow hL]
      exact add_le_add (mul_le_mul_of_nonneg_left hvol bot_le) HG
    refine (mul_le_mul_of_nonneg_left H0 bot_le).trans_eq ?_
    rw [show (2:ℝ≥0∞)^5=ENNReal.ofReal 32 by norm_num,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤32)]
  have hm4:(∫⁻ z in D,ENNReal.ofReal (F z^4))≤ENNReal.ofReal (A+K):=by
    have HH:(∫⁻ z in D,ENNReal.ofReal (F z^4))≤
        ∫⁻ z in D,1+ENNReal.ofReal (F z^5):=by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (F z^4)≤1+ENNReal.ofReal (F z^5)
      rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (pow_nonneg (hF0 z) _)]
      exact ENNReal.ofReal_le_ofReal (fourth_le_one_add_fifth (hF0 z))
    refine HH.trans ?_
    rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,one_mul,
      ENNReal.ofReal_add hA hK]
    exact add_le_add hvol hm5
  exact ⟨(ordinary_kernel_mass_of_lintegral (hF.pow_const 5) (fun z=>pow_nonneg (hF0 z) _) hK hm5).1,
    (ordinary_kernel_mass_of_lintegral (hF.pow_const 5) (fun z=>pow_nonneg (hF0 z) _) hK hm5).2,
    (ordinary_kernel_mass_of_lintegral (hF.pow_const 4) (fun z=>pow_nonneg (hF0 z) _)
      (add_nonneg hA hK) hm4).1,
    (ordinary_kernel_mass_of_lintegral (hF.pow_const 4) (fun z=>pow_nonneg (hF0 z) _)
      (add_nonneg hA hK) hm4).2⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
