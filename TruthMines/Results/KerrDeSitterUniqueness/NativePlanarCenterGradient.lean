/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCoupledFlatKernelMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenGradientScale
public import TruthMines.Results.KerrDeSitterUniqueness.NativePlanarProductWeakPoisson
import all TruthMines.Results.KerrDeSitterUniqueness.NativePlanarProductWeakPoisson
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # The planar center gradient estimate by a constant-coordinate lift

The third coordinate is unused in the smooth field. Its integration in
the three-dimensional inverse-square kernel is the exact elementary
Cauchy integral π/r. This gives the unweighted inverse-distance kernel in
the true plane, not a stronger L4 assumption on the Poisson source.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem constantLift_partial {u:E₂→ℝ}(hu:ContDiff ℝ ∞ u)(i:Fin 2):
    partialDeriv i.castSucc (u∘radialProj)=partialDeriv i u∘radialProj:=by
  funext z
  have H:HasFDerivAt (u∘radialProj) ((fderiv ℝ u (radialProj z)).comp radialProj) z:=
    (hu.differentiable (by simp) _).hasFDerivAt.comp z radialProj.hasFDerivAt
  unfold partialDeriv
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (radialProj z) (radialProj (stdBasis i.castSucc))=
    fderiv ℝ u (radialProj z) (stdBasis i)
  congr 1
  ext j
  fin_cases i <;> fin_cases j <;> simp [radialProj,stdBasis]

private theorem constantLift_last {u:E₂→ℝ}(hu:ContDiff ℝ ∞ u):
    partialDeriv (2:Fin 3) (u∘radialProj)=0:=by
  funext z
  have H:HasFDerivAt (u∘radialProj) ((fderiv ℝ u (radialProj z)).comp radialProj) z:=
    (hu.differentiable (by simp) _).hasFDerivAt.comp z radialProj.hasFDerivAt
  unfold partialDeriv
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  have E:radialProj (stdBasis (2:Fin 3))=0:=by ext j;fin_cases j <;> simp [stdBasis,radialProj]
  rw [E,map_zero,Pi.zero_apply]

private theorem constantLift_laplacian {u:E₂→ℝ}(hu:ContDiff ℝ ∞ u):
    Δ (u∘radialProj)=(Δ u)∘radialProj:=by
  funext z
  rw [euclidean_laplacian_eq_sum (hu.comp radialProj.contDiff)]
  change _=Δ u (radialProj z)
  rw [euclidean_laplacian_eq_sum hu,Fin.sum_univ_three,Fin.sum_univ_two]
  rw [show (0:Fin 3)=(0:Fin 2).castSucc from rfl,show (1:Fin 3)=(1:Fin 2).castSucc from rfl,
    constantLift_partial hu 0,constantLift_partial hu 1,
    constantLift_partial (partialDeriv_smooth hu 0) 0,
    constantLift_partial (partialDeriv_smooth hu 1) 1,constantLift_last hu]
  simp [partialDeriv]

private theorem cauchy_kernel_integral {a:ℝ}(ha:0<a):
    Integrable (fun t:ℝ=>(a^2+t^2)⁻¹) ∧
      (∫t:ℝ,(a^2+t^2)⁻¹)=Real.pi/a:=by
  have E:(fun t:ℝ=>(a^2+t^2)⁻¹)=fun t:ℝ=>(a^2)⁻¹*(1+(a⁻¹*t)^2)⁻¹:=by
    funext t
    have h0:0<a^2+t^2:=by positivity
    have h1:0<1+(a⁻¹*t)^2:=by positivity
    field_simp
  rw [E]
  refine ⟨(integrable_inv_one_add_mul_sq (inv_ne_zero ha.ne')).const_mul _,?_⟩
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_inv,abs_of_pos ha]
  field_simp

private theorem inverse_kernel_constant_lift {f:E₂→ℝ}(hf:Continuous f){r:ℝ}(hr:0<r):
    (∫ z in ball (0:E₃) r,inverseGradientKernel (p:=1) 0 z*|f (radialProj z)|)≤
      Real.pi*(∫ x in ball (0:E₂) r,inverseGradientKernel (p:=0) 0 x*|f x|):=by
  have hI3:IntegrableOn (fun z:E₃=>inverseGradientKernel (p:=1) 0 z*|f (radialProj z)|) (ball 0 r):=by
    simpa [inverseGradientKernel,norm_sub_rev] using
      greenInvGradient_integrable (p:=1) hr (hf.comp radialProj.continuous).abs (0:E₃)
  have hI2:IntegrableOn (fun x:E₂=>inverseGradientKernel (p:=0) 0 x*|f x|) (ball 0 r):=by
    simpa [inverseGradientKernel,norm_sub_rev] using greenInvGradient_integrable (p:=0) hr hf.abs (0:E₂)
  let G:=fun p:E₂×ℝ=>(ball (0:E₂) r).indicator
    (fun x=>ENNReal.ofReal ((‖x‖^2+p.2^2)⁻¹*|f x|)) p.1
  have hG:Measurable G:=by
    have E:G=(ball (0:E₂) r×ˢ (univ:Set ℝ)).indicator
      (fun p:E₂×ℝ=>ENNReal.ofReal ((‖p.1‖^2+p.2^2)⁻¹*|f p.1|)):=by
      funext p;by_cases h:p.1∈ball (0:E₂) r <;> simp [G,h]
    rw [E]
    exact (by fun_prop : Measurable (fun p:E₂×ℝ=>ENNReal.ofReal ((‖p.1‖^2+p.2^2)⁻¹*|f p.1|))).indicator
      (measurableSet_ball.prod MeasurableSet.univ)
  have hP: ∀z:E₃,‖radialProj z‖≤‖z‖:=by
    intro z;nlinarith only [radialSplit3_norm_sq z,sq_nonneg (z 2),norm_nonneg (radialProj z),norm_nonneg z]
  have H:(∫⁻ z in ball (0:E₃) r,ENNReal.ofReal (inverseGradientKernel (p:=1) 0 z*|f (radialProj z)|))≤
      ∫⁻ z,G (radialSplit z):=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_mono
    intro z
    by_cases hz:z∈ball (0:E₃) r
    · rw [indicator_of_mem hz]
      have hp:radialProj z∈ball (0:E₂) r:=mem_ball_zero_iff.mpr ((hP z).trans_lt (mem_ball_zero_iff.mp hz))
      change _≤(ball (0:E₂) r).indicator _ (radialProj z)
      rw [indicator_of_mem hp]
      change ENNReal.ofReal (inverseGradientKernel (p:=1) 0 z*|f (radialProj z)|)≤
        ENNReal.ofReal ((‖radialProj z‖^2+z 2^2)⁻¹*|f (radialProj z)|)
      simp [inverseGradientKernel,radialSplit3_norm_sq z]
    · rw [indicator_of_notMem hz];exact bot_le
  rw [radialSplit_measurePreserving.lintegral_comp hG,lintegral_prod _ hG.aemeasurable] at H
  have H2:(∫⁻ x:E₂,∫⁻ t:ℝ,G (x,t))≤
      ∫⁻ x in ball (0:E₂) r,ENNReal.ofReal (Real.pi*(inverseGradientKernel (p:=0) 0 x*|f x|)):=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_mono_ae
    filter_upwards [(volume:Measure E₂).ae_ne 0] with x hx
    by_cases hxr:x∈ball (0:E₂) r
    · simp only [G,indicator_of_mem hxr]
      have hI:=cauchy_kernel_integral (norm_pos_iff.mpr hx)
      rw [←ofReal_integral_eq_lintegral_ofReal (hI.1.mul_const _) (Eventually.of_forall (fun _=>by positivity)),
        integral_mul_const,hI.2]
      simp [inverseGradientKernel,div_eq_mul_inv]
      ring_nf
      rfl
    · simp [G,hxr]
  have H3:=H.trans H2
  rw [←ofReal_integral_eq_lintegral_ofReal hI3 (Eventually.of_forall (fun x=>mul_nonneg (inverseGradientKernel_nonneg _ x) (abs_nonneg _))),
    ←ofReal_integral_eq_lintegral_ofReal (hI2.const_mul _) (Eventually.of_forall (fun x=>mul_nonneg Real.pi_pos.le (mul_nonneg (inverseGradientKernel_nonneg _ x) (abs_nonneg _)))),
    integral_const_mul] at H3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.pi_pos.le
    (integral_nonneg (fun x=>mul_nonneg (inverseGradientKernel_nonneg _ x) (abs_nonneg _))))).1 H3

theorem planar_global_center_gradient_estimate:
    ∃C≥0,∀(u:E₂→ℝ)(c:E₂)(r:ℝ),0<r→ContDiff ℝ ∞ u→∀M≥0,
      (∀x∈ball c r,|u x-u c|≤M)→
      ‖fderiv ℝ u c‖≤C*(M/r+∫ x in ball c r,inverseGradientKernel (p:=0) c x*|Δ u x|):=by
  obtain ⟨C,hC,h3⟩:=euclidean_local_center_gradient_estimate (n:=3) (by norm_num)
  refine ⟨C*(1+Real.pi),by positivity,?_⟩
  intro u c r hr hu M hM hb
  let w:=fun x:E₂=>u (x+c)
  have hw:ContDiff ℝ ∞ w:=hu.comp (contDiff_id.add contDiff_const)
  let v:=w∘radialProj
  have hv:ContDiff ℝ ∞ v:=hw.comp radialProj.contDiff
  have hProj(z:E₃):‖radialProj z‖≤‖z‖:=by
    nlinarith only [radialSplit3_norm_sq z,sq_nonneg (z 2),norm_nonneg (radialProj z),norm_nonneg z]
  have hbd:∀z∈ball (0:E₃) r,|v z-v 0|≤M:=by
    intro z hz
    change |u (radialProj z+c)-u (radialProj 0+c)|≤M
    rw [map_zero,zero_add]
    apply hb
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact (hProj z).trans_lt (mem_ball_zero_iff.mp hz)
  have H:=h3 v 0 r (r+1) hr (by linarith) hv.contDiffOn M hM hbd
  have HD:‖fderiv ℝ w 0‖≤‖fderiv ℝ v 0‖:=by
    have E:(fderiv ℝ v 0).comp planarIncl=fderiv ℝ w 0:=by
      have hvD: fderiv ℝ v 0=(fderiv ℝ w (radialProj 0)).comp radialProj:=
        ((hw.differentiable (by simp) _).hasFDerivAt.comp 0 radialProj.hasFDerivAt).fderiv
      ext x
      rw [hvD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,map_zero]
      have Hx:radialProj (planarIncl x)=x:=congrArg Prod.fst (split_join (x,0))
      rw [Hx]
    rw [←E]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) incl_opNorm)
  have HI:=inverse_kernel_constant_lift (euclidean_laplacian_smooth hw).continuous hr
  have E:(∫ x in ball (0:E₃) r,‖x-(0:E₃)‖^((1:ℝ)-(3:ℕ))*|Δ v x|)=
      ∫ x in ball (0:E₃) r,inverseGradientKernel (p:=1) 0 x*|Δ w (radialProj x)|:=by
    apply setIntegral_congr_fun measurableSet_ball;intro x hx
    change ‖x-(0:E₃)‖^((1:ℝ)-(3:ℕ))*|Δ v x|=_
    rw [show (1:ℝ)-(3:ℕ)=-(2:ℝ) by norm_num,Real.rpow_neg (norm_nonneg _),
      show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
    rw [show Δ v x=Δ w (radialProj x) from congrFun (constantLift_laplacian hw) x]
    simp [inverseGradientKernel]
  rw [E] at H
  have Hd: fderiv ℝ w 0=fderiv ℝ u c:=by
    unfold w;rw [fderiv_comp_add_right,zero_add]
  have EI:(∫ x in ball (0:E₂) r,inverseGradientKernel (p:=0) 0 x*|Δ w x|)=
      ∫ x in ball c r,inverseGradientKernel (p:=0) c x*|Δ u x|:=by
    rw [←euclidean_integral_ball_translate (fun x=>inverseGradientKernel (p:=0) c x*|Δ u x|) c r]
    apply setIntegral_congr_fun measurableSet_ball;intro x hx
    change inverseGradientKernel (p:=0) 0 x*|Δ w x|=inverseGradientKernel (p:=0) c (x+c)*|Δ u (x+c)|
    rw [show Δ w x=Δ u (x+c) from euclidean_laplacian_translate u c x]
    simp [inverseGradientKernel]
  rw [Hd] at HD
  rw [EI] at HI
  have hG:0≤∫ x in ball c r,inverseGradientKernel (p:=0) c x*|Δ u x|:=
    integral_nonneg (fun x=>mul_nonneg (inverseGradientKernel_nonneg _ x) (abs_nonneg _))
  refine HD.trans (H.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) HI) hC)) |>.trans ?_
  have E1:0≤M/r:=by positivity
  have HH:=mul_nonneg Real.pi_pos.le E1
  nlinarith only [mul_nonneg hC HH,mul_nonneg hC hG]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
