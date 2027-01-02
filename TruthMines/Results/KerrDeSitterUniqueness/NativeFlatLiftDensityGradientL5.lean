/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftDensityGradientPointwise
import Mathlib.Tactic

/-! # Unweighted meridional L5 logarithmic gradient

Integrate the actual inverse-kernel estimate against flat Lebesgue
measure on a section. The positive density, genuine projected PDE,
comparison range, and local L3/2 moment are retained explicitly.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem ennreal_add_pow_five_le (x y:ℝ≥0∞):
    (x+y)^5≤(2:ℝ≥0∞)^5*(x^5+y^5):=by
  by_cases h:x≤y
  · calc
      _≤(y+y)^5:=pow_le_pow_left' (add_le_add h le_rfl) _
      _=(2:ℝ≥0∞)^5*y^5:=by rw [←two_mul,mul_pow]
      _≤_:=by gcongr;exact le_add_left le_rfl
  · calc
      _≤(x+x)^5:=pow_le_pow_left' (add_le_add le_rfl (le_of_not_ge h)) _
      _=(2:ℝ≥0∞)^5*x^5:=by rw [←two_mul,mul_pow]
      _≤_:=by gcongr;exact le_add_right le_rfl

theorem flatLift_logDensity_gradient_L5 {p:ℕ}(hp:0<p)
    {C R H M L:ℝ}(hC:0≤C)(hR:0<R)(hH:1≤H)(_hM:0≤M)(_hL:0≤L)
    {projection:Euclidean (p+2)→Euclidean 2}
    (hker:HasFlatLiftKernelBounds projection p C):
    ∃N≥0,∀(V:Euclidean 2→ℝ),Measurable V→(∀z,0≤V z)→
      flatPotentialMomentThreeHalves V≤ENNReal.ofReal M→
      ∀(c:Euclidean (p+2))(u:Euclidean (p+2)→ℝ),
      ContDiff ℝ ∞ u→0<u c→
      (∀z∈closedBall c R,u c/H≤u z∧u z≤H*u c)→
      (∀z∈closedBall c R,Δ u z=-(V (projection z)*u z))→
      ∀(s:Euclidean 2→L[ℝ]Euclidean (p+2)),‖s‖≤1→
      ∀D:Set (Euclidean 2),MeasurableSet D→volume D≤ENNReal.ofReal L→
      (∀z∈D,s z∈closedBall c (R/2)∧projection (s z)=z)→
      let F:=fun z=>‖fderiv ℝ (fun y=>Real.log (u (s y))) z‖^5
      IntegrableOn F D ∧ (∫ z in D,F z)≤N:=by
  obtain ⟨A,hA,B,hB,hpoint⟩:=flatLift_logDensity_gradient_pointwise hp hC hR hH hker
  let r:=R/4
  have hr:0<r:=by dsimp[r];positivity
  let k:=fun y:Euclidean 2=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)
  have hk:Measurable k:=(radialPower_measurable measurableSet_Ioo (-1)).ennreal_ofReal
  let E:ℝ≥0∞:=(ENNReal.ofReal M)^(5/(3/2):ℝ)*
    (ENNReal.ofReal (euclideanSurfaceMass 2*(r^(2-15/8:ℝ)/(2-15/8))))^(5/(15/8):ℝ)
  have hE:E≠⊤:=by
    dsimp[E]
    finiteness
  let K:ℝ≥0∞:=(2:ℝ≥0∞)^5*(ENNReal.ofReal A^5*ENNReal.ofReal L+ENNReal.ofReal B^5*E)
  have hK:K≠⊤:=by dsimp[K];finiteness
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩
  intro V hVm hV0 hV c u hu huc hcmp hEq s hs D hD hvol hsection
  have hHp:0<H:=by linarith
  let f:=fun y:Euclidean 2=>ENNReal.ofReal (V y)
  have hf:Measurable f:=hVm.ennreal_ofReal
  let P:=positiveEuclideanConvolution f k
  have hPm:Measurable P:=positiveEuclideanConvolution_measurable hf hk
  have hP:(∫⁻ z,P z^5)≤E:=by
    have H0:=flatInverseKernel_young_threeHalves_to_five hr hf
    simp only [ENNReal.rpow_ofNat] at H0
    refine H0.trans ?_
    dsimp[E]
    gcongr
    exact hV
  let v:=u∘s
  have hv:ContDiff ℝ ∞ v:=hu.comp s.contDiff
  let g:=fun z:Euclidean 2=>‖fderiv ℝ v z‖/|v z|
  have hgm:Measurable g:=by
    have E:g=(fun z=>‖fderiv ℝ v z‖)/(fun z=>‖v z‖):=by
      funext z
      rw [Pi.div_apply,Real.norm_eq_abs]
    rw [E]
    exact (hv.continuous_fderiv (by simp)).norm.measurable.div hv.continuous.norm.measurable
  have hg0:∀z,0≤g z:=fun z=>div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hpos(z:Euclidean 2)(hz:z∈D):0<v z:=by
    have hzR:=closedBall_subset_closedBall (by linarith : R/2≤R) (hsection z hz).1
    exact (div_pos huc hHp).trans_le (hcmp (s z) hzR).1
  have hlog(z:Euclidean 2)(hz:z∈D):
      ‖fderiv ℝ (fun y=>Real.log (u (s y))) z‖=g z:=by
    have H0:=((hv.differentiable (by simp) z).hasFDerivAt.log (hpos z hz).ne').fderiv
    change ‖fderiv ℝ (fun y=>Real.log (v y)) z‖=g z
    rw [H0,norm_smul,Real.norm_eq_abs,abs_inv]
    exact (div_eq_inv_mul _ _).symm
  have hg(z:Euclidean 2)(hz:z∈D):
      ENNReal.ofReal (g z)≤ENNReal.ofReal A+ENNReal.ofReal B*P z:=by
    have hEqD:fderiv ℝ (fun y=>Real.log (u (s y))) z=
        (fderiv ℝ (fun y=>Real.log (u y)) (s z)).comp s:=by
      have H0:=((hu.differentiable (by simp) (s z)).hasFDerivAt.log (hpos z hz).ne')
      exact (H0.comp z s.hasFDerivAt).fderiv.trans (by rw [H0.fderiv])
    have hNorm:g z≤‖fderiv ℝ (fun y=>Real.log (u y)) (s z)‖:=by
      rw [←hlog z hz,hEqD]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hs)
    refine (ENNReal.ofReal_le_ofReal hNorm).trans ?_
    have H0:=hpoint V hVm hV0 c u hu huc hcmp hEq (s z) (hsection z hz).1
    rwa [(hsection z hz).2] at H0
  have h5(z:Euclidean 2)(hz:z∈D):ENNReal.ofReal (g z^5)≤
      (2:ℝ≥0∞)^5*(ENNReal.ofReal A^5+ENNReal.ofReal B^5*P z^5):=by
    rw [ENNReal.ofReal_pow (hg0 z)]
    refine (pow_le_pow_left' (hg z hz) _).trans ?_
    simpa only [mul_pow] using ennreal_add_pow_five_le (ENNReal.ofReal A) (ENNReal.ofReal B*P z)
  have hInt:(∫⁻ z in D,ENNReal.ofReal (g z^5))≤K:=by
    calc
      _≤∫⁻ z in D,(2:ℝ≥0∞)^5*(ENNReal.ofReal A^5+ENNReal.ofReal B^5*P z^5):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hD] with z hz
        exact h5 z hz
      _=(2:ℝ≥0∞)^5*(ENNReal.ofReal A^5*volume D+
            ENNReal.ofReal B^5*(∫⁻ z in D,P z^5)):=by
        rw [lintegral_const_mul' _ _ (by finiteness),lintegral_add_left measurable_const,
          lintegral_const,Measure.restrict_apply_univ,
          lintegral_const_mul' _ _ (by finiteness)]
      _≤K:=by
        dsimp[K]
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans hP
  have hgi:IntegrableOn (fun z=>g z^5) D:=
    ⟨(hgm.pow_const _).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (fun z=>pow_nonneg (hg0 z) _))).2 (hInt.trans_lt (lt_top_iff_ne_top.mpr hK))⟩
  have he:EqOn (fun z=>g z^5) (fun z=>‖fderiv ℝ (fun y=>Real.log (u (s y))) z‖^5) D:=by
    intro z hz
    change g z^5=‖fderiv ℝ (fun y=>Real.log (u (s y))) z‖^5
    rw [hlog z hz]
  refine ⟨hgi.congr_fun he hD,?_⟩
  rw [←setIntegral_congr_fun hD he]
  rw [←ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall
    (fun z=>pow_nonneg (hg0 z) _))] at hInt
  have H0:=ENNReal.toReal_mono hK hInt
  rwa [ENNReal.toReal_ofReal (integral_nonneg (fun z=>pow_nonneg (hg0 z) _))] at H0

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
