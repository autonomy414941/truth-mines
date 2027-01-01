/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonMass
public import TruthMines.Core.MeasureTheory.SphereMeasure.BallFlux
import Mathlib.Tactic

/-! The genuine four-dimensional Green mean identity. The sphere flux
is the existing Euclidean divergence theorem and the Newton kernel
arises by signed Fubini integration of the radial flux, not by an
assumed Green operator. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def surfaceMass4:ℝ:=(surfaceMeasure 4).real univ

theorem surfaceMass4_pos:0<surfaceMass4:=by
  unfold surfaceMass4
  rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ E₄=4 by simp,Nat.cast_ofNat]
  exact mul_pos (by norm_num) (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)

private def gradient4 (u:E₄→ℝ)(x:E₄):E₄:=
  WithLp.toLp 2 (fun i:Fin 4=>partialDeriv i u x)

private theorem gradient4_smooth {u:E₄→ℝ}(hu:ContDiff ℝ ∞ u):
    ContDiff ℝ ∞ (gradient4 u):=by
  unfold gradient4
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4=>ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i=>partialDeriv_smooth hu i)

theorem laplacian4_eq_sum {u:E₄→ℝ}(hu:ContDiff ℝ ∞ u)(z:E₄):
    Δ u z=∑ i:Fin 4,partialDeriv i (partialDeriv i u) z:=by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 4) ℝ)]
  have hd:DifferentiableAt ℝ (fderiv ℝ u) z:=((hu.fderiv_right (m:=∞) (by simp)).differentiable (by simp)) z
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
  unfold partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const (stdBasis i))]
  simp [ContinuousLinearMap.flip_apply]

theorem laplacian4_continuous {u:E₄→ℝ}(hu:ContDiff ℝ ∞ u):Continuous (Δ u):=by
  simp_rw [show Δ u=fun z=>∑ i:Fin 4,partialDeriv i (partialDeriv i u) z from funext (laplacian4_eq_sum hu)]
  exact continuous_finsetSum _ fun i _=>(partialDeriv_smooth (partialDeriv_smooth hu i) i).continuous

theorem sphereIntegral4_derivative {u:E₄→ℝ}(hu:ContDiff ℝ ∞ u){r:ℝ}(hr:0<r):
    HasDerivAt (sphereIntegral u) ((∫ x in ball (0:E₄) r,Δ u x)/r^3) r:=by
  have hg:=hasDerivAt_sphereIntegral (hu.of_le (by simp)) r
  have hf:=integral_ball_div_eq_flux (n:=4) (by decide) (gradient4_smooth hu) hr
  have he:coordDiv (gradient4 u)=Δ u:=by
    funext z
    rw [coordDiv_eq_sum_partial ((gradient4_smooth hu).differentiable (by simp) z),laplacian4_eq_sum hu]
    rfl
  change (∫ x in ball (0:E₄) r,coordDiv (gradient4 u) x)=_ at hf
  rw [he] at hf
  unfold sphereFlux at hf
  have E:(∫ w:UnitSphere 4,∑ i:Fin 4,gradient4 u (r•(w:E₄)) i*(w:E₄) i ∂surfaceMeasure 4)=
      ∫ w:UnitSphere 4,fderiv ℝ u (r•(w:E₄)) w ∂surfaceMeasure 4:=by
    apply integral_congr_ae
    filter_upwards with w
    rw [directional_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    change partialDeriv i u (r•(w:E₄))*(w:E₄) i=_
    ring
  rw [E] at hf
  convert hg using 1
  apply (div_eq_iff (pow_ne_zero _ hr.ne')).2
  simpa [mul_comm] using hf

theorem sphereIntegral4_zero (u:E₄→ℝ):
    sphereIntegral u 0=surfaceMass4*u 0:=by simp [sphereIntegral,surfaceMass4,smul_eq_mul,mul_comm]

theorem sphereIntegral4_sub_center_eq_radial {u:E₄→ℝ}(hu:ContDiff ℝ ∞ u){R:ℝ}(hR:0<R):
    sphereIntegral u R-surfaceMass4*u 0=
      ∫ r in Ioo (0:ℝ) R,(∫ x in ball (0:E₄) r,Δ u x)/r^3:=by
  let g:=fun r:ℝ=>∫ w:UnitSphere 4,fderiv ℝ u (r•(w:E₄)) w ∂surfaceMeasure 4
  have hg:Continuous g:=by
    unfold g
    rw [←continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ
    · exact (((hu.continuous_fderiv (by simp)).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
        (continuous_subtype_val.comp continuous_snd)).continuousOn
    · simp
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _=>hasDerivAt_sphereIntegral (hu.of_le (by simp)) r) (hg.intervalIntegrable 0 R)
  rw [sphereIntegral4_zero] at H
  rw [←H,intervalIntegral.integral_of_le hR.le,←setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact (hasDerivAt_sphereIntegral (hu.of_le (by simp)) r).unique (sphereIntegral4_derivative hu hr.1)

/-- The native four-dimensional Green kernel, set to zero only at the
Lebesgue-null center so that its representative is nonnegative on the ball. -/
def greenKernel4 (R:ℝ)(x:E₄):ℝ:=
  if x=0 then 0 else ((‖x‖^2)⁻¹-(R^2)⁻¹)/2

theorem greenKernel4_nonneg {R:ℝ}(hR:0<R){x:E₄}(hx:x∈ball 0 R):
    0≤greenKernel4 R x:=by
  by_cases h0:x=0
  · simp [greenKernel4,h0]
  rw [greenKernel4,ite_eq_right h0]
  have hp:0<‖x‖^2:=pow_pos (norm_pos_iff.mpr h0) _
  have hl:‖x‖^2≤R^2:=pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hx).le _
  exact div_nonneg (sub_nonneg.mpr ((inv_le_inv₀ (by positivity : 0<R^2) hp).2 hl)) (by norm_num)

theorem greenKernel4_le_inv (R:ℝ)(x:E₄):
    greenKernel4 R x≤((‖x‖^2)⁻¹)/2:=by
  by_cases hx:x=0
  · simp [greenKernel4,hx]
  rw [greenKernel4,ite_eq_right hx]
  exact div_le_div_of_nonneg_right (sub_le_self _ (inv_nonneg.mpr (sq_nonneg _))) (by norm_num)

private theorem invSq_integrable4 {R:ℝ}(hR:0<R):
    IntegrableOn (fun x:E₄=>(‖x‖^2)⁻¹) (ball 0 R):=by
  have H:IntegrableOn (fun x:E₄=>‖x‖^(-2:ℝ)) (ball (0:E₄) R):=by
    rw [integrableOn_fun_norm_addHaar (volume:Measure E₄) (f:=fun t:ℝ=>t^(-2:ℝ))]
    simp only [show Module.finrank ℝ E₄=4 by simp,Nat.reduceSubDiff,smul_eq_mul]
    have hi:IntegrableOn (fun t:ℝ=>t^(1:ℝ)) (Ioo 0 R):=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by norm_num)
    apply hi.congr_fun _ measurableSet_Ioo
    intro t ht
    change t^(1:ℝ)=t^3*t^(-2:ℝ)
    rw [←Real.rpow_natCast,←Real.rpow_add ht.1]
    norm_num
  have E(x:E₄):‖x‖^(-2:ℝ)=(‖x‖^2)⁻¹:=by
    rw [Real.rpow_neg (norm_nonneg _)]
    norm_num
  simpa only [E] using H

theorem continuous_mul_greenKernel4_integrable {R:ℝ}(hR:0<R){f:E₄→ℝ}(hf:Continuous f):
    IntegrableOn (fun x=>f x*greenKernel4 R x) (ball 0 R):=by
  obtain ⟨M,hM⟩:=(isCompact_closedBall (0:E₄) R).exists_bound_of_continuousOn hf.continuousOn
  apply ((invSq_integrable4 hR).const_mul (max M 0/2)).mono'
  · exact (hf.measurable.mul (by unfold greenKernel4; exact measurable_const.ite (measurableSet_singleton _) (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (greenKernel4_nonneg hR hx)]
    have hB:|f x|≤max M 0:=by simpa only [Real.norm_eq_abs] using
      (hM x (ball_subset_closedBall hx)).trans (le_max_left M 0)
    calc _≤max M 0*greenKernel4 R x:=mul_le_mul_of_nonneg_right hB (greenKernel4_nonneg hR hx)
      _≤max M 0*((‖x‖^2)⁻¹/2):=mul_le_mul_of_nonneg_left (greenKernel4_le_inv R x) (le_max_right _ _)
      _=_:=by ring

private theorem tail_inter4 {d R:ℝ}(hd:0<d):Ioi d∩Ioo 0 R=Ioo d R:=by
  ext t
  exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hd.trans h.1,h.2⟩⟩

private theorem tail_integrable4 {d R:ℝ}(hd:0<d)(_h:d<R)(c:ℝ):
    IntegrableOn (fun t:ℝ=>if d<t then c/t^3 else 0) (Ioo 0 R):=by
  rw [show (fun t:ℝ=>if d<t then c/t^3 else 0)=
    (Ioi d).indicator (fun t=>c*(t^3)⁻¹) by funext t; simp [indicator,div_eq_mul_inv]]
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioi,IntegrableOn,Measure.restrict_restrict measurableSet_Ioi,tail_inter4 hd]
  apply (ContinuousOn.integrableOn_compact (K:=Icc d R) isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
  exact continuousOn_const.mul ((continuousOn_id.pow 3).inv₀ fun t ht=>pow_ne_zero _ (hd.trans_le ht.1).ne')

private theorem integral_tail4 {d R:ℝ}(hd:0<d)(h:d<R)(c:ℝ):
    (∫ t in Ioo (0:ℝ) R,if d<t then c/t^3 else 0)=c*((d^2)⁻¹-(R^2)⁻¹)/2:=by
  rw [show (fun t:ℝ=>if d<t then c/t^3 else 0)=
    (Ioi d).indicator (fun t=>c*(t^3)⁻¹) by funext t; simp [indicator,div_eq_mul_inv],
    integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,tail_inter4 hd,
    integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le h.le]
  have E:(∫ t in d..R,(t^3)⁻¹)=((d^2)⁻¹-(R^2)⁻¹)/2:=by
    have hzero:(0:ℝ)∉ uIcc d R:=by rw [uIcc_of_le h.le];simp [not_le.mpr hd]
    have H:(∫ t in d..R,t^(-3:ℝ))=(R^(-2:ℝ)-d^(-2:ℝ))/(-2):=by
      simpa only [show (-3:ℝ)+1= -2 by norm_num] using
        (integral_rpow (a:=d) (b:=R) (r:=(-3:ℝ)) (Or.inr ⟨by norm_num,hzero⟩))
    have E1:EqOn (fun t:ℝ=>t^(-3:ℝ)) (fun t=>(t^3)⁻¹) (uIcc d R):=by
      intro t ht
      rw [uIcc_of_le h.le] at ht
      change t^(-3:ℝ)=(t^3)⁻¹
      rw [Real.rpow_neg (hd.trans_le ht.1).le]
      norm_num
    rw [intervalIntegral.integral_congr E1,Real.rpow_neg (hd.trans h).le,Real.rpow_neg hd.le] at H
    norm_num at H
    linarith only [H]
  rw [E]
  ring

/-- Signed radial integration followed by the genuine four-dimensional
Newton potential, with the center a true null set. -/
theorem radialMass4_eq_greenKernel {R:ℝ}(hR:0<R){f:E₄→ℝ}(hf:Continuous f):
    (∫ t in Ioo (0:ℝ) R,(∫ x in ball (0:E₄) t,f x)/t^3)=
      ∫ x in ball (0:E₄) R,f x*greenKernel4 R x:=by
  let F:=fun p:E₄×ℝ=>if ‖p.1‖<p.2 then f p.1/p.2^3 else 0
  let μ:= (volume:Measure E₄).restrict (ball 0 R)
  let ν:= (volume:Measure ℝ).restrict (Ioo 0 R)
  have Fm:Measurable F:=(hf.measurable.comp measurable_fst |>.div (measurable_snd.pow_const 3)).ite
    (measurableSet_lt (continuous_norm.comp continuous_fst).measurable measurable_snd) measurable_const
  have hx:∀ᵐ x ∂μ,x∈ball (0:E₄) R ∧ x≠0:=by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure E₄)) measurableSet_ball,
      ae_restrict_of_ae ((volume:Measure E₄).ae_ne 0)] with x h₁ h₂
    exact ⟨h₁,h₂⟩
  have hFi:Integrable F (μ.prod ν):=by
    rw [integrable_prod_iff Fm.aestronglyMeasurable]
    refine ⟨?_,?_⟩
    · filter_upwards [hx] with x hx'
      exact tail_integrable4 (norm_pos_iff.mpr hx'.2) (mem_ball_zero_iff.mp hx'.1) (f x)
    · have E:(fun x=>∫ t,‖F (x,t)‖ ∂ν)=ᵐ[μ] fun x=>|f x| *greenKernel4 R x:=by
        filter_upwards [hx] with x hx'
        change (∫ t in Ioo (0:ℝ) R,‖F (x,t)‖)=_
        rw [show (∫ t in Ioo (0:ℝ) R,‖F (x,t)‖)=
          ∫ t in Ioo (0:ℝ) R,if ‖x‖<t then |f x|/t^3 else 0 by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          by_cases hxt:‖x‖<t <;> simp [F,hxt,Real.norm_eq_abs,abs_of_pos ht.1]]
        rw [integral_tail4 (norm_pos_iff.mpr hx'.2) (mem_ball_zero_iff.mp hx'.1),greenKernel4,ite_eq_right hx'.2]
        ring
      exact (continuous_mul_greenKernel4_integrable hR hf.abs).congr E.symm
  calc
    _=∫ t,∫ x,F (x,t) ∂μ ∂ν:=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      change (∫ x in ball (0:E₄) t,f x)/t^3=∫ x in ball (0:E₄) R,F (x,t)
      rw [show (fun x=>F (x,t))=(ball (0:E₄) t).indicator (fun x=>f x/t^3) by
        funext x;simp [F,indicator],
        integral_indicator measurableSet_ball,Measure.restrict_restrict_of_subset (ball_subset_ball ht.2.le),
        integral_div]
    _=∫ x,∫ t,F (x,t) ∂ν ∂μ:=(integral_integral_swap hFi).symm
    _=_:=by
      apply integral_congr_ae
      filter_upwards [hx] with x hx'
      change (∫ t in Ioo (0:ℝ) R,if ‖x‖<t then f x/t^3 else 0)=_
      rw [integral_tail4 (norm_pos_iff.mpr hx'.2) (mem_ball_zero_iff.mp hx'.1),greenKernel4,ite_eq_right hx'.2]
      ring

theorem sphereIntegral4_sub_center_eq_green {u:E₄→ℝ}(hu:ContDiff ℝ ∞ u){R:ℝ}(hR:0<R):
    sphereIntegral u R-surfaceMass4*u 0=∫ x in ball (0:E₄) R,Δ u x*greenKernel4 R x:=by
  rw [sphereIntegral4_sub_center_eq_radial hu hR,radialMass4_eq_greenKernel hR (laplacian4_continuous hu)]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
