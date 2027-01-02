/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialHolderComplete
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedRadiusLinearMeridianL4
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOrdinaryAxisLambdaLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSmoothTwistEnergyLifts
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAngularCoupledSourceAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisAxialValueBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import Mathlib.Tactic

/-! # The actual ordinary-axis fourth gradient moments

The verified smooth ordinary-axis lambda equation, signed local
Hölder estimate, density-gradient fifth moment and the actual
potential/twist bounds supply the fixed-radius linear absorption.
The actual v profile then follows by the local identity lambda=log q-v.
No assertion about the corner sectors or the global gradient is made.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ENNReal ContDiff Topology Laplacian NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual ordinary-axis fields have a common flat fourth
gradient moment. The center is kept strictly away from the two
horizons by an explicit common margin of the prescribed cap. -/
theorem fixedSpin_axis_physical_regular_log_gradient_fourth_bound {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤margin/2∧R≤1/16∧∃K≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),4*margin≤c→c+4*margin≤S.μ*Real.pi→
      let q:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let v:=fun z:E₂=>axisPhysicalVLog S north c (z 0,z 1)
      let ell:=fun z=>Real.log (q z)-v z
      let D:=ball (0:E₂) R∩{z|0≤z 0}
      IntegrableOn (fun z=>‖fderiv ℝ ell z‖^4) D∧(∫ z in D,‖fderiv ℝ ell z‖^4)≤K∧
      IntegrableOn (fun z=>‖fderiv ℝ v z‖^4) D∧(∫ z in D,‖fderiv ℝ v z‖^4)≤K:=by
  obtain ⟨m,hm,hmcap,RH,hRH,HQ,HV,HH⟩:=fixedSpin_axis_physical_signed_log_holder (A:=A)
    hΛ hJ hδ hδπ hcap
  obtain ⟨Rg,hRg,hRgcap,Ng,hNg,Hg⟩:=fixedSpin_axis_physical_logDensity_L5_with_radius_cap (A:=A)
    hΛ hJ hδ hδπ hcap
  obtain ⟨Rp,hRp,hRpcap,Np,hNp,Hp⟩:=fixedSpin_axis_physical_density_harnack_with_radius_cap (A:=A)
    hΛ hJ hδ hδπ hcap
  obtain ⟨Tcap,hTcap,Ht⟩:=fixedSpin_actual_twist_cap (A:=A) hΛ hJ hδ hδπ
  let margin:=max m (max Rg Rp)
  have hmargin:0<margin:=hm.trans_le (le_max_left _ _)
  have hmarginCap:margin≤Rcap:=max_le hmcap (max_le hRgcap hRpcap)
  let cap:=min (RH/8) (min (Rg/8) (min (Rp/4) (margin/2)))
  have hcapp:0<cap:=by dsimp[cap];positivity
  have hcapH:cap≤RH/8:=min_le_left _ _
  have hcapg:cap≤Rg/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hcapp':cap≤Rp/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcapm:cap≤margin/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let O:ℝ:=((HQ+HV:ℝ≥0):ℝ)
  have hO:0≤O:=NNReal.coe_nonneg _
  obtain ⟨R,hR,hR16,K,hK,HAbs⟩:=ordinaryAxis_fixed_radius_linear_meridian_fourth_bound
    hNp hNg (show 0≤2*Tcap by positivity) hO hcapp
  have hRm:R≤margin/2:=hR.2.trans hcapm
  have hRHP:4*R≤RH:=by linarith [hR.2.trans hcapH,hRH]
  have hRgp:4*R≤Rg/2:=by linarith [hR.2.trans hcapg]
  have hRpp:4*R≤Rp:=by linarith [hR.2.trans hcapp']
  let Kout:=max K (16*(Real.pi+Ng+K))
  refine ⟨margin,hmargin,hmarginCap,R,hR.1,hRm,hR16,Kout,
    hK.trans (le_max_left _ _),?_⟩
  intro S T hS hT hAl hAr north c hc hc' qflat vflat ellflat D
  have h1:m≤margin:=le_max_left _ _
  have h2:Rg≤margin:=(le_max_left _ _).trans (le_max_right _ _)
  have h3:Rp≤margin:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hHQ,hHV,hHE⟩:=HH S T hS hT hAl hAr north c (by linarith) (by linarith)
  obtain ⟨hq0,hcmp,hGI,hGM⟩:=Hg S T hS hT hAl hAr north c (by linarith) (by linarith)
  obtain ⟨hdom,V,hVm,hV0,hVmo,hVe,hHr⟩:=Hp S T hS hT hAl hAr north c (by linarith) (by linarith)
  let q:=axisPhysicalDensityProfile S north c
  let v:=axisPhysicalVLog S north c
  let ell:=axisPhysicalLambdaLog S north c
  let Q:=axisPhysicalDensityPotential S north c
  let Tk:=twistEnergy S T∘axisPhysicalOrbit S north c
  let P:=radialSignedFlatProjection 0
  have hcenter:microscopicEuclidean (0,0)=0:=by ext i;fin_cases i <;> rfl
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have vs:=axisPhysicalVLog_smooth S north c
  have qfs:ContDiff ℝ ∞ qflat:=qs.comp euclideanPlane.contDiff
  have vfs:ContDiff ℝ ∞ vflat:=vs.comp euclideanPlane.contDiff
  let Dg:=physicalDensityHalfWindow 0 (Rg/2)
  have hDg:MeasurableSet Dg:=physicalDensityHalfWindow_measurable 0 _
  have hpos(z:E₂)(hz:z∈Dg):0<qflat z:=by
    have hz':z∈physicalDensityHalfWindow 0 Rg:=
      ⟨closedBall_subset_closedBall (by linarith) hz.1,hz.2⟩
    exact (div_pos hq0 (euclideanNewtonHarnackConstant_pos 2)).trans_le (hcmp z hz').1
  obtain ⟨G,hGm,hG0,hGe,hGmo⟩:=local_logGradient_momentFive qfs hDg hpos hNg hGI hGM
  let Dp:=physicalDensityHalfWindow 0 Rp
  let Vp:=Dp.indicator V
  have hDp:MeasurableSet Dp:=physicalDensityHalfWindow_measurable 0 _
  have hVp:Measurable Vp:=hVm.indicator hDp
  have hVp0:∀z,0≤Vp z:=fun z=>indicator_nonneg (fun y _=>hV0 y) z
  have hVpmo:flatPotentialMomentThreeHalves Vp≤ENNReal.ofReal Np:=by
    refine le_trans ?_ hVmo
    unfold flatPotentialMomentThreeHalves
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (Vp z)^(3/2:ℝ)≤ENNReal.ofReal (V z)^(3/2:ℝ)
    gcongr
    by_cases hz:z∈Dp
    · rw [show Vp z=V z from indicator_of_mem hz _]
    · rw [show Vp z=0 from indicator_of_notMem hz _];exact hV0 z
  have hVeq(z:E₂)(hz:z∈Dp):V z=Q (euclideanPlane z):=by
    have hbig:densityMeridianSection4 z∈ball (0:E₄) (4*Rp):=by
      rw [mem_ball_zero_iff,densityMeridianSection4_norm]
      have H:‖z‖≤Rp:=by simpa only [hcenter,mem_closedBall,dist_zero_right] using hz.1
      linarith
    have H:=hVe hbig
    change V (radialSignedFlatProjection 1 (densityMeridianSection4 z))=
      Q (radialPoint4 (densityMeridianSection4 z)) at H
    rw [densityMeridianSection4_projection z hz.2,densityMeridianSection4_radialPoint,
      abs_of_nonneg hz.2] at H
    exact H
  have hVbound:∃J≥0,∀z,Vp z≤J:=by
    have hQc:Continuous (fun z:E₂=>Q (euclideanPlane z)):=
      (axisPhysicalDensityPotential_smooth S north c).continuous.comp euclideanPlane.continuous
    obtain ⟨z₀,hz₀,hMax⟩:=(isCompact_closedBall (0:E₂) Rp).exists_isMaxOn
      ⟨0,mem_closedBall_self hRp.le⟩ hQc.continuousOn
    let J:=max 0 (Q (euclideanPlane z₀))
    refine ⟨J,le_max_left _ _,fun z=>?_⟩
    by_cases hz:z∈Dp
    · rw [show Vp z=V z from indicator_of_mem hz _,hVeq z hz]
      have H:z∈closedBall (0:E₂) Rp:=by simpa only [hcenter] using hz.1
      exact (hMax H).trans (le_max_right _ _)
    · rw [show Vp z=0 from indicator_of_notMem hz _];exact le_max_left _ _
  have hPx(x:E₃):euclideanPlane (P x)=radialPoint x:=by
    rw [show P x=radialSignedFlatProjection 0 x from rfl,radialSignedFlatProjection3_eq,microscopicEuclidean_plane]
  have hPnorm(x:E₃):‖P x‖=‖x‖:=radialSignedFlatProjection3_norm x
  have hPDg(x:E₃)(hx:x∈ball (0:E₃) (4*R)):P x∈Dg:=by
    refine ⟨?_,radialSignedFlatProjection3_nonneg x⟩
    rw [hcenter,mem_closedBall,dist_zero_right,hPnorm]
    exact (mem_ball_zero_iff.mp hx).le.trans hRgp
  have hPDp(x:E₃)(hx:x∈ball (0:E₃) (4*R)):P x∈Dp:=by
    refine ⟨?_,radialSignedFlatProjection3_nonneg x⟩
    rw [hcenter,mem_closedBall,dist_zero_right,hPnorm]
    exact (mem_ball_zero_iff.mp hx).le.trans hRpp
  have hPL(x:E₃)(hx:x∈ball (0:E₃) (4*R)):
      radialPoint x∈Icc (0:ℝ) (1/4:ℝ)×ˢIcc (-4*R) (4*R):=by
    have hn:‖P x‖<4*R:=by rw [hPnorm];exact mem_ball_zero_iff.mp hx
    rw [←hPx,euclideanPlane_apply]
    have h0:|P x 0|≤‖P x‖:=microscopic_coordinate_abs_le _ _
    have h1:|P x 1|≤‖P x‖:=microscopic_coordinate_abs_le _ _
    exact ⟨⟨radialSignedFlatProjection3_nonneg x,by linarith [le_abs_self (P x 0)]⟩,
      ⟨by linarith [(abs_le.mp h1).1],by linarith [(abs_le.mp h1).2]⟩⟩
  obtain ⟨μ₀,hμ₀,es,ee,hE,hLift⟩:=axisPhysicalLambda_lift3 S T north c
    (a:=-4*R) (b:=4*R) (by linarith [hR.1]) (by linarith) (by linarith)
  let e:=radialLogSubEnvelope μ₀ q v
  let u:=lift3 e
  let qL:=lift3 q
  let g:=fun x:E₃=> -(lift3 Q x)/2+2*lift3 Tk x
  have us:ContDiff ℝ ∞ u:=lift3_smooth es ee
  have qLs:ContDiff ℝ ∞ qL:=lift3_smooth qs qe
  have gs:ContDiff ℝ ∞ g:=((lift3_smooth (axisPhysicalDensityPotential_smooth S north c)
    (axisPhysicalDensityPotential_even S north c)).neg.div_const _).add
    (contDiff_const.mul (axisPhysicalTwistEnergy_lift3_smooth S T north c))
  have hqL(x:E₃):qL x=qflat (P x):=by
    change q (radialPoint x)=q (euclideanPlane (P x))
    rw [hPx]
  have hgdom:∀x∈ball (0:E₃) (4*R),|g x|≤Vp (P x)+2*Tcap:=by
    intro x hx
    have hp:=hPL x hx
    have hVx:Vp (P x)=Q (radialPoint x):=by
      rw [show Vp (P x)=V (P x) from indicator_of_mem (hPDp x hx) _,hVeq _ (hPDp x hx),hPx]
    have hQ:0≤Q (radialPoint x):=hVx ▸ hVp0 _
    have hTk0:0≤Tk (radialPoint x):=by
      change 0≤twistEnergy S T (axisPhysicalOrbit S north c (radialPoint x))
      rw [compactness_twist_energy];positivity
    have hCol:=axisPhysicalOrbit_mem_collar S north c (δ:=1/4) (by norm_num)
      (by linarith [Real.pi_gt_three]) hp.1.1 hp.1.2 (by linarith [hp.2.1]) (by linarith [hp.2.2])
    have hT:=Ht S T hS hT hAl hAr _ (relativeAxisCollar_closed north (by norm_num)
      (by linarith [Real.pi_gt_three]) hCol)
    change |-(Q (radialPoint x))/2+2*Tk (radialPoint x)|≤_
    rw [hVx]
    change Tk (radialPoint x)≤Tcap at hT
    have hTw:0≤2*Tk (radialPoint x):=by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_neg,abs_of_nonneg hQ,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg hTw]
    linarith only [hQ,hT]
  have hosc:∀x∈ball (0:E₃) (4*R),∀y∈ball (0:E₃) (4*R),|u x-u y|≤O:=by
    intro x hx y hy
    have hxE:u x=ellflat (P x):=by
      change e (radialPoint x)=ell (euclideanPlane (P x))
      rw [hPx]
      exact (hE _ (hPL x hx)).2.eq_of_nhds
    have hyE:u y=ellflat (P y):=by
      change e (radialPoint y)=ell (euclideanPlane (P y))
      rw [hPx]
      exact (hE _ (hPL y hy)).2.eq_of_nhds
    have hxH:P x∈closedBall (0:E₂) RH:=by
      rw [mem_closedBall,dist_zero_right,hPnorm]
      exact (mem_ball_zero_iff.mp hx).le.trans hRHP
    have hyH:P y∈closedBall (0:E₂) RH:=by
      rw [mem_closedBall,dist_zero_right,hPnorm]
      exact (mem_ball_zero_iff.mp hy).le.trans hRHP
    have E:=hHE.dist_le hxH hyH
    rw [Real.dist_eq,show ((3/5:ℝ≥0):ℝ)=3/5 by norm_num] at E
    have hd:dist (P x) (P y)≤1:=by
      have H:=dist_triangle (P x) 0 (P y)
      rw [dist_zero_right,dist_zero_left,hPnorm,hPnorm] at H
      linarith [mem_ball_zero_iff.mp hx,mem_ball_zero_iff.mp hy]
    rw [hxE,hyE]
    exact E.trans (by
      change O*dist (P x) (P y)^(3/5:ℝ)≤O
      exact mul_le_of_le_one_right hO (Real.rpow_le_one dist_nonneg hd (by norm_num)))
  have hPDE:∀x∈ball (0:E₃) (4*R),|Δ u x-g x|≤G (P x)*‖fderiv ℝ u x‖:=by
    intro x hx
    obtain ⟨hqPos,hEq,hEll,HP⟩:=hLift x (hPL x hx)
    have hEq':u=ᶠ[𝓝 x]lift3 ell:=hEq
    have hD:∀i:Fin 3,partialDeriv i (lift3 ell) x=partialDeriv i u x:=by
      intro i;unfold partialDeriv;rw [hEq'.fderiv_eq]
    change Δ (lift3 ell) x+
      (∑i:Fin 3,partialDeriv i qL x*partialDeriv i (lift3 ell) x)/qL x=g x at HP
    simp_rw [hD] at HP
    rw [←(InnerProductSpace.laplacian_congr_nhds hEq').eq_of_nhds] at HP
    have hP:Δ u x+angularEuclideanDot qL u x/qL x=g x:=HP
    have E:Δ u x-g x= -(angularEuclideanDot qL u x/qL x):=by linarith only [hP]
    rw [E,abs_neg]
    have hqpos:0<qL x:=hqPos
    have hGrad:‖angularLogDrift qL x‖=G (P x):=by
      rw [angularLogDrift_norm (qLs.differentiable (by simp) x) hqpos,
        euclidean_logGradient_norm qLs x hqpos,lift3_fderiv_norm qs qe,
        hqL,hGe (hPDg x hx)]
      change ‖fderiv ℝ qflat (P x)‖/qflat (P x)=
        ‖fderiv ℝ (fun y=>Real.log (qflat y)) (P x)‖
      exact (euclidean_logGradient_norm qfs _ (hpos _ (hPDg x hx))).symm
    exact (angular_log_drift_abs_le hqpos u).trans_eq (by rw [hGrad])
  obtain ⟨hIu,hMu⟩:=HAbs Vp G hVp hGm hVp0 hG0
    (by obtain ⟨J,hJ,hb⟩:=hVbound;exact ⟨J,hJ,fun z _=>hb z⟩)
    ((setLIntegral_le_lintegral _ _).trans hVpmo)
    ((setLIntegral_le_lintegral _ _).trans hGmo)
    u g us.contDiffOn gs.contDiffOn hosc hgdom hPDE
  have hD:MeasurableSet D:=measurableSet_ball.inter
    (isClosed_le continuous_const (EuclideanSpace.proj (0:Fin 2)).continuous).measurableSet
  have hEqFlat:u∘staticRegularSection3=e∘euclideanPlane:=by
    funext z
    change e (radialPoint (staticRegularSection3 z))=e (euclideanPlane z)
    rw [staticRegularSection3_radialPoint,euclideanPlane_apply]
    rcases le_total 0 (z 0) with H|H
    · rw [abs_of_nonneg H]
    · rw [abs_of_nonpos H]
      exact ee _ _
  have hEqDer:∀z∈D,fderiv ℝ (u∘staticRegularSection3) z=fderiv ℝ ellflat z:=by
    intro z hz
    have hz4:staticRegularSection3 z∈ball (0:E₃) (4*R):=by
      rw [mem_ball_zero_iff,staticRegularSection3_norm]
      exact (mem_ball_zero_iff.mp hz.1).trans_le (by linarith [hR.1])
    have hp:euclideanPlane z∈Icc (0:ℝ) (1/4:ℝ)×ˢIcc (-4*R) (4*R):=by
      have H:=hPL _ hz4
      rwa [staticRegularSection3_radialPoint,abs_of_nonneg hz.2,←euclideanPlane_apply] at H
    have H: e∘euclideanPlane=ᶠ[𝓝 z]ell∘euclideanPlane:=
      (hE _ hp).2.comp_tendsto euclideanPlane.continuous.continuousAt.tendsto
    rw [hEqFlat]
    exact H.fderiv_eq
  have hEL:EqOn (fun z=>‖fderiv ℝ (u∘staticRegularSection3) z‖^4)
      (fun z=>‖fderiv ℝ ellflat z‖^4) D:=by
    intro z hz
    change ‖fderiv ℝ (u∘staticRegularSection3) z‖^4=‖fderiv ℝ ellflat z‖^4
    rw [hEqDer z hz]
  have hIell:IntegrableOn (fun z=>‖fderiv ℝ ellflat z‖^4) D:=hIu.congr_fun hEL hD
  have hMell:(∫ z in D,‖fderiv ℝ ellflat z‖^4)≤K:=by
    rw [←setIntegral_congr_fun hD hEL]
    exact hMu
  have hDsub:D⊆Dg:=by
    intro z hz
    refine ⟨?_,hz.2⟩
    rw [hcenter]
    exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz.1)
  have hIlog:IntegrableOn (fun z=>‖fderiv ℝ (fun y=>Real.log (qflat y)) z‖^5) D:=hGI.mono_set hDsub
  have hMlog:(∫ z in D,‖fderiv ℝ (fun y=>Real.log (qflat y)) z‖^5)≤Ng:=
    (setIntegral_mono_set hGI (Eventually.of_forall (fun _=>pow_nonneg (norm_nonneg _) _))
      hDsub.eventuallySubset).trans hGM
  have hIv:IntegrableOn (fun z=>‖fderiv ℝ vflat z‖^4) D:=
    ((vfs.continuous_fderiv (by simp)).norm.pow 4).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E₂) R) |>.mono_set (inter_subset_left.trans ball_subset_closedBall)
  have hpoint:∀z∈D,‖fderiv ℝ vflat z‖^4≤16*(1+
      ‖fderiv ℝ (fun y=>Real.log (qflat y)) z‖^5+‖fderiv ℝ ellflat z‖^4):=by
    intro z hz
    let a:=‖fderiv ℝ (fun y=>Real.log (qflat y)) z‖
    let b:=‖fderiv ℝ ellflat z‖
    have ha:0≤a:=norm_nonneg _
    have hb:0≤b:=norm_nonneg _
    have E:fderiv ℝ ellflat z=fderiv ℝ (fun y=>Real.log (qflat y)) z-fderiv ℝ vflat z:=
      fderiv_sub ((qfs.differentiable (by simp) z).log (hpos z (hDsub hz)).ne')
        (vfs.differentiable (by simp) z)
    have hDnorm:‖fderiv ℝ vflat z‖≤a+b:=by
      dsimp[a,b]
      rw [E,add_comm,norm_sub_rev]
      exact norm_le_norm_sub_add _ _
    have H0:=pow_le_pow_left₀ (norm_nonneg _) hDnorm 4
    have H1:(a+b)^4≤16*(a^4+b^4):=by
      rcases le_total a b with H|H
      · have E:=pow_le_pow_left₀ (add_nonneg ha hb) (show a+b≤2*b by linarith) 4
        nlinarith only [E,pow_nonneg ha 4]
      · have E:=pow_le_pow_left₀ (add_nonneg ha hb) (show a+b≤2*a by linarith) 4
        nlinarith only [E,pow_nonneg hb 4]
    have H2:a^4≤1+a^5:=by
      by_cases H:a≤1
      · have E:=pow_le_pow_left₀ ha H 4;norm_num at E;linarith only [E,pow_nonneg ha 5]
      · have E:=mul_le_mul_of_nonneg_left (le_of_not_ge H) (pow_nonneg ha 4)
        rw [mul_one,←pow_succ] at E
        norm_num at E
        linarith
    change _≤16*(1+a^5+b^4)
    linarith only [H0,H1,H2]
  have hVol:volume.real D≤Real.pi:=by
    refine (measureReal_mono (show D⊆ball (0:E₂) R from inter_subset_left) measure_ball_lt_top.ne).trans ?_
    rw [plane_ball_real_volume 0 hR.1.le]
    have H:R^2≤1:=by nlinarith [hR.1,hR16]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H Real.pi_pos.le
  have hIconst:IntegrableOn (fun _:E₂=>(1:ℝ)) D:=
    integrableOn_const (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
  have hIR:IntegrableOn (fun z=>16*(1+‖fderiv ℝ (fun y=>Real.log (qflat y)) z‖^5+
    ‖fderiv ℝ ellflat z‖^4)) D:=((hIconst.add hIlog).add hIell).const_mul _
  have hMv:(∫ z in D,‖fderiv ℝ vflat z‖^4)≤16*(Real.pi+Ng+K):=by
    have H:=(integral_mono_ae hIv hIR (by
      filter_upwards [ae_restrict_mem hD] with z hz
      exact hpoint z hz))
    refine H.trans ?_
    have hIA:IntegrableOn (fun z=>1+‖fderiv ℝ (fun y=>Real.log (qflat y)) z‖^5) D:=
      hIconst.add hIlog
    rw [integral_const_mul,integral_add hIA hIell,
      integral_add hIconst hIlog,setIntegral_const,smul_eq_mul,mul_one]
    linarith only [hVol,hMlog,hMell]
  exact ⟨hIell,hMell.trans (le_max_left _ _),hIv,hMv.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
