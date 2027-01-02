/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticUniformRadialMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularRadialC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeScalarWeakSchauderThree
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularRadialC1
import Mathlib.Tactic

/-! # Uniform actual radial regular-field C¹ representatives

Use the genuine fixed radial cylinder weak equations, ordinary
uniform half-window energy and potential moments, and the
uniform Newton forcing and scalar weak Schauder results. All
radius and derivative/value constants are chosen before the
edge center and flag. The continuous representative agrees
with the original smooth regular field off the radial axis;
no value of the original totalized function on the axis is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.Campanato
open TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem static_regular_packed_gradSq (u:E₃→ℝ)(z:E₃):
    ‖weakGradientVector3 (fun i=>partialDeriv i u) z‖^2=gradSq u z:=by
  rw [EuclideanSpace.norm_sq_eq]
  unfold gradSq
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs,sq_abs]
  rfl

private theorem static_radial_axis_same_point {z z':E₃}
    (h₀:radialProj z=0)(h₁:radialProj z'=0)(h:radialPoint z=radialPoint z'):z=z':=by
  have H:=radialSplit3_norm_sq (z-z')
  have h2:=congrArg Prod.snd h
  change z 2=z' 2 at h2
  rw [map_sub,h₀,h₁,sub_self,norm_zero] at H
  have he:(z-z') 2=0:=by change z 2-z' 2=0;rw [h2,sub_self]
  rw [he] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z-z')]))

set_option maxHeartbeats 1300000 in
/-- Common quantitative radial C¹ regular-field representatives
on the true three-dimensional fixed cylinders. The weak inputs
are the actual fixed-radius radial equations. The ordinary
uniform moments are those of the original two-dimensional
half windows, transported by the verified radial estimates. -/
theorem cornerStatic_regular_radial_C1_rep_uniform_at_radius
    {r c C Λ Dstar N NQ:ℝ}(hr:0<r)(hrπ:r≤Real.pi/8)(hc:0<c)(hC:0≤C)
    (hN:0≤N)(hNQ:0≤NQ)(v p σ:E₂→ℝ)(H:ℝ≥0)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContinuousOn σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hMom:∀s:ℝ,∀upper:Bool,let K:=cornerRegularHalfWindow s upper
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧(∫z in K,(h z)^2)≤N∧
      IntegrableOn (fun z=>‖fderiv ℝ h z‖^2) K∧(∫z in K,‖fderiv ℝ h z‖^2)≤N)
    (hQmom:∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^(9/2:ℝ)) K∧
        (∫z in K,|cornerStaticPotential Λ Dstar σ z|^(9/2:ℝ))≤NQ)
    (hWeak:∀t0:ℝ,∀upper:Bool,
      let E:=staticEdgeOrbitChart t0 upper
      let h:=cornerStaticRegularField v p upper∘E
      let gp:=staticEdgeCoefficient v t0 upper
      let Qe:=cornerStaticPotential Λ Dstar σ∘E
      let Z:=radialOpenCylinder r (-r) r
      let u:=lift3 h
      let coeff:=lift3 gp
      let F3:=lift3 (fun w=>gp w*Qe w/2)
      let A:=Icc (-r) r×ˢIcc (-r) r
      (∀z∈Z,4*c/Real.pi≤coeff z∧coeff z≤2*C)∧
      HolderOnWith H (1/3:ℝ≥0) coeff Z∧IntegrableOn F3 Z∧
      HasH1GradOn Z u (fun i=>partialDeriv i u)∧
      (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn Z F3 u (fun i=>partialDeriv i u)∧
      MemLp F3 (ENNReal.ofReal (9/2:ℝ)) (volume.restrict Z)∧
      ContinuousOn gp A∧(∀w∈A,4*c/Real.pi≤gp w∧gp w≤2*C)):
    ∃ρ∈Ioo (0:ℝ) (r/2),∃W≥0,∃S≥0,∃K:ℝ≥0,∀t0:ℝ,∀upper:Bool,
      let h:=cornerStaticRegularField v p upper∘staticEdgeOrbitChart t0 upper
      let u:=lift3 h
      ∃w:E₃→ℝ,
        w=ᵐ[volume.restrict (closedBall (0:E₃) (2*ρ))]u ∧
        ContDiffOn ℝ 1 w (ball (0:E₃) (2*ρ)) ∧
        (∀i,partialDeriv i u=ᵐ[volume.restrict (ball (0:E₃) (2*ρ))]partialDeriv i w)∧
        HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ w) (closedBall (0:E₃) ρ) ∧
        (∀z∈closedBall (0:E₃) ρ,‖fderiv ℝ w z‖≤W∧|w z|≤S)∧
        EqOn w u (ball (0:E₃) (2*ρ)∩{z|radialProj z≠0})∧
        (∀z∈ball (0:E₃) (2*ρ),∀z'∈ball (0:E₃) (2*ρ),radialPoint z=radialPoint z'→w z=w z'):=by
  have hgPos:0<4*c/Real.pi:=by positivity
  have hcoeff(t0:ℝ)(upper:Bool):
      let g:=staticEdgeCoefficient v t0 upper
      let A:=Icc (-r) r×ˢIcc (-r) r
      ContinuousOn g A∧∀w∈A,0≤g w∧g w≤2*C:=by
    intro g A
    have J:=(hWeak t0 upper).2.2.2.2.2.2
    exact ⟨J.1,fun w hw=>⟨hgPos.le.trans (J.2 w hw).1,(J.2 w hw).2⟩⟩
  have henergy:=cornerStatic_radial_regular_uniform_energy v p hr hrπ hN hv hp hpos hMom
  have hforce:=cornerStatic_radial_uniform_force_bounds v σ
    (Λ:=Λ) (Dstar:=Dstar) hr hrπ hC hσ hcoeff
    (k:=9/2) (by norm_num) hNQ hQmom
  let Ebar:=2*Real.pi*r*N
  let Pbar:ℝ:=(2*Real.pi*r*C^(9/2:ℝ)*NQ)^(2/9:ℝ)
  have hEbar:0≤Ebar:=by dsimp [Ebar];positivity
  have hP0:0≤2*Real.pi*r*C^(9/2:ℝ)*NQ:=by positivity
  have hPbar:0≤Pbar:=Real.rpow_nonneg hP0 _
  have hR:0<r/2:=by positivity
  obtain ⟨L,Source⟩:=scalarSource_gradient3_uniform hR (0:E₃) hPbar
  have hα:0<(1/3:ℝ):=by norm_num
  have hα1:(1/3:ℝ)<1:=by norm_num
  have hlam:0<4*c/Real.pi:=hgPos
  have hM:0≤2*C:=by positivity
  obtain ⟨ρ0,hρ0,Main⟩:=scalar_divergence_C1_holder_local_three_uniform
    hR hα hα1 hlam hM (0:E₃) H L
  obtain ⟨W,hW,S,hS,K,Data⟩:=Main Ebar Ebar hEbar hEbar
  let ρ:=ρ0/2
  have hρ:0<ρ:=by dsimp [ρ];linarith [hρ0.1]
  have hρr:ρ<r/2:=by dsimp [ρ];linarith [hρ0.1,hρ0.2]
  have h2ρ:2*ρ=ρ0:=by dsimp [ρ];ring
  have hρρ0:ρ≤ρ0:=by dsimp [ρ];linarith [hρ0.1]
  refine ⟨ρ,⟨hρ,hρr⟩,W,hW,S,hS,K,?_⟩
  intro t0 upper h u
  let E:=staticEdgeOrbitChart t0 upper
  let gp:=staticEdgeCoefficient v t0 upper
  let Qe:=cornerStaticPotential Λ Dstar σ∘E
  let Z:=radialOpenCylinder r (-r) r
  let coeff:=lift3 gp
  let F3:=lift3 (fun w=>gp w*Qe w/2)
  let U:=ball (0:E₃) (r/2)
  have hUsub:U⊆Z:=staticEdge_ball_in_cylinder hr
  have hU:IsOpen U:=isOpen_ball
  obtain ⟨hb,hH,hFI,hH1,hweak,hF3,_,_⟩:=hWeak t0 upper
  have hFE:=hforce t0 upper
  have hFpow:(∫z in U,|F3 z|^(9/2:ℝ))≤2*Real.pi*r*C^(9/2:ℝ)*NQ:=
    (setIntegral_mono_set hFE.1 (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg _) _) hUsub.eventuallySubset).trans hFE.2.1
  have hFPN:(∫z in U,|F3 z|^(9/2:ℝ))^(2/9:ℝ)≤Pbar:=
    Real.rpow_le_rpow (integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _) hFpow (by norm_num)
  obtain ⟨Fpot,_,hN2,hNL,hNweak⟩:=Source F3 (hFI.mono_set hUsub)
    (hF3.mono_measure (Measure.restrict_mono hUsub le_rfl)) hFPN
  have hH' : HolderOnWith H ⟨1/3,hα.le⟩ coeff U:=by
    have J:=hH.mono hUsub
    have E0:(⟨1/3,hα.le⟩:ℝ≥0)=(1/3:ℝ≥0):=by ext;norm_num
    rw [E0];exact J
  have hL' : HolderOnWith L ⟨1/3,hα.le⟩
      (weakGradientVector3 (fun i=>partialDeriv i Fpot)) U:=by
    have J:=hNL.mono (ball_subset_closedBall : U⊆closedBall (0:E₃) (r/2))
    have E0:(⟨1/3,hα.le⟩:ℝ≥0)=(1/3:ℝ≥0):=by ext;norm_num
    rw [E0];exact J
  have haM:∀z∈U,|coeff z|≤2*C:=fun z hz=>by
    rw [abs_of_nonneg (hlam.le.trans (hb z (hUsub hz)).1)]
    exact (hb z (hUsub hz)).2
  have ha0:∀z∈U,4*c/Real.pi≤coeff z:=fun z hz=>(hb z (hUsub hz)).1
  have hameas:AEStronglyMeasurable coeff (volume.restrict U):=
    (hH'.continuousOn (show 0<(⟨1/3,hα.le⟩:ℝ≥0) from hα)).aestronglyMeasurable hU.measurableSet
  have hEq(φ:E₃→ℝ)(hφ:IsSmoothTestOn U φ):
      (∫z in U,∑i:Fin 3,coeff z*partialDeriv i u z*partialDeriv i φ z)=
      ∫z in U,∑i:Fin 3,partialDeriv i Fpot z*partialDeriv i φ z:=by
    have J:=(hweak.2 φ (hφ.mono hUsub)).2.2
    change (∫z in Z,(scalarConductivityOperator coeff).bilinearIntegrand u
      (fun i=>partialDeriv i u) φ (fun j=>partialDeriv j φ) z)=∫z in Z,F3 z*φ z at J
    simp_rw [scalarConductivity_bilinearIntegrand] at J
    rw [staticEdge_test_gradient_integral_global hUsub hφ (fun i z=>coeff z*partialDeriv i u z),
      (hφ.mono hUsub).integral_restrict_eq F3] at J
    rw [staticEdge_test_gradient_integral_global (Subset.refl U) hφ (fun i z=>coeff z*partialDeriv i u z),
      hNweak φ hφ,hφ.integral_restrict_eq F3]
    exact J
  have hEn:=henergy t0 upper
  have hUbar:(∫z in U,(u z)^2)≤Ebar:=
    (setIntegral_mono_set hEn.1 (Eventually.of_forall fun _=>sq_nonneg _) hUsub.eventuallySubset).trans hEn.2.1
  have hEbar':(∫z in U,‖weakGradientVector3 (fun i=>partialDeriv i u) z‖^2)≤Ebar:=by
    simp_rw [static_regular_packed_gradSq]
    exact (setIntegral_mono_set hEn.2.2.1 (Eventually.of_forall fun _=>gradSq_nonneg _ _) hUsub.eventuallySubset).trans hEn.2.2.2
  obtain ⟨w,hw,hwc,hDer,hwH,hBound⟩:=Data coeff u (fun i=>partialDeriv i u) (fun i=>partialDeriv i Fpot)
    hameas haM ha0 hH' hL' (hH1.mono hUsub) hN2 hEq hEbar' hUbar
  have hsm:ball (0:E₃) (2*ρ)⊆ball (0:E₃) (2*ρ0):=ball_subset_ball (by linarith)
  have hsmC:closedBall (0:E₃) (2*ρ)⊆closedBall (0:E₃) (2*ρ0):=closedBall_subset_closedBall (by linarith)
  have hsmC':closedBall (0:E₃) ρ⊆closedBall (0:E₃) ρ0:=closedBall_subset_closedBall hρρ0
  let Wset:=ball (0:E₃) (2*ρ)∩{z:E₃|radialProj z≠0}
  have hWset:IsOpen Wset:=isOpen_ball.inter (isClosed_singleton.preimage radialProj.continuous).isOpen_compl
  have hWsub:Wset⊆radialOpenCylinderOffAxis r (-r) r:=fun z hz=>
    ⟨hUsub (ball_subset_ball (by rw [h2ρ];exact hρ0.2.le) hz.1),hz.2⟩
  have hWa:w=ᵐ[volume.restrict Wset]u:=
    hw.filter_mono (ae_mono (Measure.restrict_mono (inter_subset_left.trans (ball_subset_closedBall.trans hsmC)) le_rfl))
  have huc:ContinuousOn u Wset:=
    (staticEdge_regular_smooth_off_axis hr hrπ v p t0 upper hv hp hpos).continuousOn.mono hWsub
  have heq:EqOn w u Wset:=Measure.eqOn_open_of_ae_eq hWa hWset
    (hwc.continuousOn.mono (inter_subset_left.trans hsm)) huc
  have hHw:HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ w) (closedBall (0:E₃) ρ):=by
    have E0:(⟨1/3,hα.le⟩:ℝ≥0)=(1/3:ℝ≥0):=by ext;norm_num
    rw [←E0]
    exact hwH.mono hsmC'
  refine ⟨w,hw.filter_mono (ae_mono (Measure.restrict_mono hsmC le_rfl)),
    hwc.mono hsm,fun i=>(hDer i).filter_mono (ae_mono (Measure.restrict_mono hsm le_rfl)),
    hHw,fun z hz=>hBound z (hsmC' hz),heq,?_⟩
  intro z hz z' hz' hpz
  by_cases hn:radialProj z=0
  · have J:=congrArg Prod.fst hpz
    change ‖radialProj z‖=‖radialProj z'‖ at J
    have hn':radialProj z'=0:=norm_eq_zero.mp (by rw [←J,hn,norm_zero])
    rw [static_radial_axis_same_point hn hn' hpz]
  · have hn':radialProj z'≠0:=by
      intro hzero
      have J:=congrArg Prod.fst hpz
      change ‖radialProj z‖=‖radialProj z'‖ at J
      rw [hzero,norm_zero] at J
      exact hn (norm_eq_zero.mp J)
    rw [heq ⟨hz,hn⟩,heq ⟨hz',hn'⟩]
    change h (radialPoint z)=h (radialPoint z')
    rw [hpz]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
