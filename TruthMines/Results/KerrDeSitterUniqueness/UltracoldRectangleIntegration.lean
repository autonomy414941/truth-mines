/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparisonFlux
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Exact rectangular integration with the reflected horizon
Neumann data. A strict positive interior defect cannot have
zero integral. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison

theorem slice_integral_cont {F:OrbitPlane→ℝ}(hF:Continuous F):
    Continuous (fun x=>∫ y in (0:ℝ)..π,F (x,y)):=by
  have E:Continuous (fun x=>∫ y in Icc (0:ℝ) π,F (x,y)):=
    continuous_parametric_integral_of_continuous (f:=fun x y=>F (x,y)) hF isCompact_Icc
  convert E using 1
  funext x
  rw [intervalIntegral.integral_of_le pi_pos.le,integral_Icc_eq_integral_Ioc]

theorem rectangle_swap {F:OrbitPlane→ℝ}(hF:Continuous F):
    (∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,F (x,y))=
      ∫ y in (0:ℝ)..π,∫ x in (0:ℝ)..π,F (x,y):=by
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le pi_pos.le]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem rectangle_nonnegative {F:OrbitPlane→ℝ}(hn:∀p∈closedOrbitRect2,0≤F p):
    0≤∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,F (x,y):=by
  apply intervalIntegral.integral_nonneg pi_pos.le
  intro x hx
  exact intervalIntegral.integral_nonneg pi_pos.le fun y hy=>hn (x,y) ⟨hx,hy⟩

theorem rectangle_positive {F:OrbitPlane→ℝ}(hF:Continuous F)
    (hn:∀p∈closedOrbitRect2,0≤F p)(p:OrbitPlane)(hp:p∈closedOrbitRect2)(hP:0<F p):
    0<∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,F (x,y):=by
  have H:0<∫ y in (0:ℝ)..π,F (p.1,y):=by
    apply intervalIntegral.integral_pos pi_pos
    · exact (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
    · exact fun y hy=>hn (p.1,y) ⟨hp.1,Ioc_subset_Icc_self hy⟩
    · exact ⟨p.2,hp.2,hP⟩
  apply intervalIntegral.integral_pos pi_pos
  · exact (slice_integral_cont hF).continuousOn
  · exact fun x hx=>intervalIntegral.integral_nonneg pi_pos.le
      (fun y hy=>hn (x,y) ⟨Ioc_subset_Icc_self hx,hy⟩)
  · exact ⟨p.1,hp.1,by simpa using H⟩

variable (S:Space)(C:RefClock)

theorem Kxx_x_integral (y:ℝ): (∫ x in (0:ℝ)..π,Kxx S (x,y))=0:=by
  have h:=orbD_smooth (srcReg_smooth S) 0
  have c:Continuous (fun x=>Kxx S (x,y)):=(orbD_smooth h 0).continuous.comp
    (continuous_id.prodMk continuous_const)
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le
    (h.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun x _=>sliceX_hasDeriv h x y) (c.intervalIntegrable 0 π)
  obtain ⟨L,R⟩:=srcReg_horizons S y
  change (∫ x in (0:ℝ)..π,Kxx S (x,y))=orbD 0 (srcReg S) (π,y)-orbD 0 (srcReg S) (0,y) at e
  rwa [R,L,sub_zero] at e

theorem weighted_Kxx_integral:
    (∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,S.μ⁻¹^2*W C y*Kxx S (x,y))=0:=by
  let F:OrbitPlane→ℝ:=fun p=>S.μ⁻¹^2*W C p.2*Kxx S p
  have k:Continuous (Kxx S):=(orbD_smooth (orbD_smooth (srcReg_smooth S) 0) 0).continuous
  have f:Continuous F:=((continuous_const.mul ((W_smooth C).continuous.comp continuous_snd)).mul k)
  change (∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,F (x,y))=0
  rw [rectangle_swap f]
  have e:∀y:ℝ,(∫ x in (0:ℝ)..π,F (x,y))=0:=by
    intro y
    change (∫ x in (0:ℝ)..π,S.μ⁻¹^2*W C y*Kxx S (x,y))=0
    rw [intervalIntegral.integral_const_mul,Kxx_x_integral S y,mul_zero]
  simp [e]

theorem integrated_comparison (T0:GlobalTwist S)(scale ε:ℝ)(hs:0<scale)(hε:ε^2=1)
    (hm:4*(ε*T0.J)=scale*sqrt t/S.Λ):
    (∫ x in (0:ℝ)..π,∫ y in (0:ℝ)..π,D S C (x,y))≤
      π*((deriv (W C) π-deriv (W C) 0)*log scale/2):=by
  let F:OrbitPlane→ℝ:=fun p=>S.μ⁻¹^2*W C p.2*Kxx S p
  have k:Continuous (Kxx S):=(orbD_smooth (orbD_smooth (srcReg_smooth S) 0) 0).continuous
  have fc:Continuous F:=((continuous_const.mul ((W_smooth C).continuous.comp continuous_snd)).mul k)
  have gc:=D_cont S C
  let G:OrbitPlane→ℝ:=fun p=>F p+D S C p
  have cG:Continuous G:=fc.add gc
  let M:ℝ:=(deriv (W C) π-deriv (W C) 0)*log scale/2
  have h:∀x∈Ioo 0 π,(∫ y in (0:ℝ)..π,G (x,y))≤M:=fun x hx=>slice_comparison S C T0 scale ε hs hε hm x hx
  have h' :∀x∈Icc 0 π,(∫ y in (0:ℝ)..π,G (x,y))≤M:=by
    intro x hx
    apply le_on_closure h (slice_integral_cont cG).continuousOn continuousOn_const
    rwa [closure_Ioo pi_pos.ne]
  have e:=intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le ((slice_integral_cont cG).intervalIntegrable 0 π)
    intervalIntegrable_const h'
  have inner (x:ℝ):(∫ y in (0:ℝ)..π,G (x,y))=
      (∫ y in (0:ℝ)..π,F (x,y))+(∫ y in (0:ℝ)..π,D S C (x,y)):=by
    unfold G
    exact intervalIntegral.integral_add
      ((fc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((gc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [inner] at e
  rw [intervalIntegral.integral_add ((slice_integral_cont fc).intervalIntegrable _ _)
    ((slice_integral_cont gc).intervalIntegrable _ _),weighted_Kxx_integral S C,zero_add,
    intervalIntegral.integral_const,sub_zero] at e
  exact e

theorem zero_defect (T0:GlobalTwist S)(scale ε:ℝ)(hs:1≤scale)(hε:ε^2=1)
    (hm:4*(ε*T0.J)=scale*sqrt t/S.Λ):
    ∀p∈Exterior,deltaA S C p=0:=by
  have hsp:0<scale:=zero_lt_one.trans_le hs
  have h:=integrated_comparison S C T0 scale ε hsp hε hm
  obtain ⟨L,R⟩:=W_rates_axes C
  rw [R,L] at h
  have M:(π*((-c C*(1+B)-c C*(1+B))*log scale/2))≤0:=by
    have d:0≤log scale:=log_nonneg hs
    have c0:=c_pos C
    have e:0≤1+B:=by positivity [B_nn]
    exact mul_nonpos_of_nonneg_of_nonpos pi_pos.le
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [mul_nonneg c0.le e]) d) (by norm_num))
  intro p hp
  by_contra hn
  have e:=rectangle_positive (D_cont S C) (D_nn S C) p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    (D_pos S C p hp hn)
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
