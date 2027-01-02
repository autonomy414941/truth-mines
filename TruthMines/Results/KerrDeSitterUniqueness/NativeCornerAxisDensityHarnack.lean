/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityHarnackWindow
import Mathlib.Tactic

/-! # Actual physical corner and open-axis density Harnack

The stage-zero unweighted potential moment is used on the genuine
local chart. The lifted PDE agrees pointwise with the truncated
potential on the entire admitted ball, including the radial axes.
Only the open-axis longitudinal margin is required; no upper modulus
or global original-field moment is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_corner_physical_density_harnack {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ right north:Bool,
      ball (0:Euclidean 6) (4*R)⊆cornerPhysicalDensityDomain6 S ∧
      ∃V:Euclidean 2→ℝ,Measurable V∧(∀x,0≤V x)∧
        flatPotentialMomentThreeHalves V≤ENNReal.ofReal N∧
        EqOn (V∘doubleRadialFlatProjection 1 1) (cornerPhysicalDensityPotential6 S right north)
          (ball 0 (4*R)) ∧
        ∀z∈closedBall (0:Euclidean 6) R,
          cornerPhysicalDensityLift6 S right north 0/euclideanNewtonHarnackConstant 4≤
            cornerPhysicalDensityLift6 S right north z∧
          cornerPhysicalDensityLift6 S right north z≤euclideanNewtonHarnackConstant 4*
            cornerPhysicalDensityLift6 S right north 0:=by
  obtain ⟨Rwin,hWin,_,M,hM,N,hN,Hwin⟩:=fixedSpin_unitWindow_axis_stage0_moments (A:=A) hΛ hJ hδ hδπ
  obtain ⟨ε,hε,Hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  obtain ⟨K,hK,HK⟩:=doubleRadialFlatProjection_kernel_bounds 1 1
  obtain ⟨Rsmall,hRsmall,Hsmall⟩:=flatLift_newton_smallness (p:=4) (by norm_num)
    hK.le hN (doubleRadialFlatProjection_measurable 1 1) HK
  let R:=min Rsmall (min (Rwin/4) (min (ε/8) (Real.pi/8)))
  have hR:0<R:=by dsimp[R];positivity
  have hRs:R≤Rsmall:=min_le_left _ _
  have hRw:4*R≤Rwin:=by
    have H: R≤Rwin/4:=(min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hRε:4*R<ε:=
    lt_of_le_of_lt (show 4*R≤ε/2 by
      have H:R≤ε/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith) (by linarith)
  have hRπ:4*R<Real.pi:=
    lt_of_le_of_lt (show 4*R≤Real.pi/2 by
      have H:R≤Real.pi/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith) (by linarith [Real.pi_pos])
  refine ⟨R,hR,N,hN,?_⟩
  intro S T hS hT hAl hAr right north
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hL:ε≤S.μ*Real.pi:=Hfloor S hS hspin
  let c:=if right then S.μ*Real.pi else 0
  have hc:c∈Icc 0 (S.μ*Real.pi):=by
    cases right
    · exact ⟨le_refl _, (mul_pos S.μ_pos Real.pi_pos).le⟩
    · exact ⟨(mul_pos S.μ_pos Real.pi_pos).le,le_refl _⟩
  let Q:=nativeUnitWindowPotential S north c
  let e:=horizonAffineEquiv 0 0 right
  let P:=e ⁻¹' closedInwardHalfDisk Rwin
  let V:=P.indicator (Q∘e)
  have Hmom:=Hwin S T hS hT hAl hAr north c hc
  obtain ⟨hVm,hV0,hVmo,hVE⟩:=stage0_reordered_potential_moment Q
    (nativeUnitWindowPotential_smooth S north c).continuous.measurable
    (fun z=>(nativeUnitWindowPotential_pos S north c z).le) Hmom.2.2.1 Hmom.2.2.2
    e (horizonAffine_preserving 0 0 right)
  have hcoords(z:Euclidean 6):
      (doubleRadialFlatProjection 1 1 z) 0=‖radialProj6Left z‖∧
      (doubleRadialFlatProjection 1 1 z) 1=‖radialProj6Right z‖:=by
    rw [doubleRadialFlatProjection6_eq]
    exact ⟨rfl,rfl⟩
  have hsub:ball (0:Euclidean 6) (4*R)⊆cornerPhysicalDensityDomain6 S:=by
    intro z hz
    have hzn:‖z‖<4*R:=mem_ball_zero_iff.mp hz
    have h0:‖radialProj6Left z‖≤‖z‖:=by
      rw [←(hcoords z).1,←doubleRadialFlatProjection6_norm z]
      exact (le_abs_self _).trans (microscopic_coordinate_abs_le (doubleRadialFlatProjection 1 1 z) 0)
    have h1:‖radialProj6Right z‖≤‖z‖:=by
      rw [←(hcoords z).2,←doubleRadialFlatProjection6_norm z]
      exact (le_abs_self _).trans (microscopic_coordinate_abs_le (doubleRadialFlatProjection 1 1 z) 1)
    exact ⟨h0.trans_lt (hzn.trans (hRε.trans_le hL)),h1.trans_lt (hzn.trans hRπ)⟩
  have heq:EqOn (V∘doubleRadialFlatProjection 1 1)
      (cornerPhysicalDensityPotential6 S right north) (ball 0 (4*R)):=by
    intro z hz
    let w:=doubleRadialFlatProjection 1 1 z
    have hw:‖w‖<Rwin:=by
      change ‖doubleRadialFlatProjection 1 1 z‖<Rwin
      rw [doubleRadialFlatProjection6_norm]
      exact (mem_ball_zero_iff.mp hz).trans_le hRw
    have hw1:0≤w 1:=by change 0≤(doubleRadialFlatProjection 1 1 z) 1;rw [(hcoords z).2];exact norm_nonneg _
    have hwP:w∈P:=horizontalReflect_mem_closedHalfDisk right (mem_ball_zero_iff.mpr hw) hw1
    change V w=_
    rw [show V w=Q (e w) from indicator_of_mem hwP _]
    change nativeUnitWindowPotential S north (if right then S.μ*Real.pi else 0) (horizonAffine 0 0 right w)=_
    rw [←stage0_corner_potential_eq S right north w]
    change cornerPhysicalDensityPotential S right north (euclideanPlane w)=
      cornerPhysicalDensityPotential S right north (radialPoint6 z)
    rw [show w=microscopicEuclidean (radialPoint6 z) from doubleRadialFlatProjection6_eq z,
      microscopicEuclidean_plane]
  refine ⟨hsub,V,hVm,hV0,hVmo,heq,?_⟩
  exact positive_euclidean_newton_harnack (p:=4) (by norm_num) hR 0
    (cornerPhysicalDensityLift6 S right north) (V∘doubleRadialFlatProjection 1 1)
    (cornerPhysicalDensityLift6_smooth S right north).contDiffOn
    (fun z hz=>⟨cornerPhysicalDensityLift6_pos S right north (hsub hz),hV0 _,
      by rw [heq hz];simpa only [neg_mul] using cornerPhysicalDensityLift6_equation S T right north (hsub hz)⟩)
    (fun z _ s hs hsR=>Hsmall V hVm hV0 hVmo z s hs (hsR.trans hRs))

theorem fixedSpin_axis_physical_density_harnack_with_radius_cap {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2) {Rcap:ℝ}(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      ball (0:E₄) (4*R)⊆axisPhysicalDensityDomain4 S c ∧
      ∃V:Euclidean 2→ℝ,Measurable V∧(∀x,0≤V x)∧
        flatPotentialMomentThreeHalves V≤ENNReal.ofReal N∧
        EqOn (V∘radialSignedFlatProjection 1) (axisPhysicalDensityPotential4 S north c)
          (ball 0 (4*R)) ∧
        ∀z∈closedBall (0:E₄) R,
          axisPhysicalDensityLift4 S north c 0/euclideanNewtonHarnackConstant 2≤
            axisPhysicalDensityLift4 S north c z∧
          axisPhysicalDensityLift4 S north c z≤euclideanNewtonHarnackConstant 2*
            axisPhysicalDensityLift4 S north c 0:=by
  obtain ⟨Rwin,hWin,_,M,hM,N,hN,Hwin⟩:=fixedSpin_unitWindow_axis_stage0_moments (A:=A) hΛ hJ hδ hδπ
  obtain ⟨K,hK,HK⟩:=radialSignedFlatProjection_kernel_bounds 1
  obtain ⟨Rsmall,hRsmall,Hsmall⟩:=flatLift_newton_smallness (p:=2) (by norm_num)
    hK.le hN (radialSignedFlatProjection_measurable 1) HK
  let R:=min Rsmall (min Rcap (min (Rwin/4) (Real.pi/8)))
  have hR:0<R:=by dsimp[R];positivity
  have hRs:R≤Rsmall:=min_le_left _ _
  have hRw:4*R≤Rwin:=by
    have H:R≤Rwin/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hRπ:4*R<Real.pi:=by
    have H:R≤Real.pi/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [Real.pi_pos]
  refine ⟨R,hR,(min_le_right _ _).trans (min_le_left _ _),N,hN,?_⟩
  intro S T hS hT hAl hAr north c hc hc'
  have hc0:c∈Icc 0 (S.μ*Real.pi):=⟨by linarith,by linarith⟩
  let Q:=nativeUnitWindowPotential S north c
  let e:=axisNormalSwapIso.toMeasurableEquiv
  let P:=e ⁻¹' closedInwardHalfDisk Rwin
  let V:=P.indicator (Q∘e)
  have Hmom:=Hwin S T hS hT hAl hAr north c hc0
  obtain ⟨hVm,hV0,hVmo,hVE⟩:=stage0_reordered_potential_moment Q
    (nativeUnitWindowPotential_smooth S north c).continuous.measurable
    (fun z=>(nativeUnitWindowPotential_pos S north c z).le) Hmom.2.2.1 Hmom.2.2.2
    e axisNormalSwapIso.measurePreserving
  have hcoords(z:E₄):(radialSignedFlatProjection 1 z) 0=‖radialProj4 z‖∧
      (radialSignedFlatProjection 1 z) 1=z 3:=by
    rw [radialSignedFlatProjection4_eq]
    exact ⟨rfl,rfl⟩
  have hsub:ball (0:E₄) (4*R)⊆axisPhysicalDensityDomain4 S c:=by
    intro z hz
    have hzn:‖z‖<4*R:=mem_ball_zero_iff.mp hz
    have h0:‖radialProj4 z‖≤‖z‖:=by
      rw [←(hcoords z).1,←radialSignedFlatProjection4_norm z]
      exact (le_abs_self _).trans (microscopic_coordinate_abs_le (radialSignedFlatProjection 1 z) 0)
    have h1:|z 3|≤‖z‖:=by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (3:Fin 4)
    have H:=abs_lt.mp (h1.trans_lt hzn)
    exact ⟨h0.trans_lt (hzn.trans hRπ),by linarith,by linarith⟩
  have heq:EqOn (V∘radialSignedFlatProjection 1) (axisPhysicalDensityPotential4 S north c)
      (ball 0 (4*R)):=by
    intro z hz
    let w:=radialSignedFlatProjection 1 z
    have hw:‖w‖<Rwin:=by
      change ‖radialSignedFlatProjection 1 z‖<Rwin
      rw [radialSignedFlatProjection4_norm]
      exact (mem_ball_zero_iff.mp hz).trans_le hRw
    have hw0:0≤w 0:=by change 0≤(radialSignedFlatProjection 1 z) 0;rw [(hcoords z).1];exact norm_nonneg _
    have hwP:w∈P:=axisNormalSwap_mem_closedHalfDisk (mem_ball_zero_iff.mpr hw) hw0
    change V w=_
    rw [show V w=Q (e w) from indicator_of_mem hwP _]
    change nativeUnitWindowPotential S north c (axisNormalSwapIso w)=_
    rw [←stage0_axis_normal_potential_eq S north c w]
    change nativeOpenAxisNormalPotential S north c w=
      nativeOpenAxisNormalPotential S north c (microscopicEuclidean (radialPoint4 z))
    rw [show w=microscopicEuclidean (radialPoint4 z) from radialSignedFlatProjection4_eq z]
  refine ⟨hsub,V,hVm,hV0,hVmo,heq,?_⟩
  exact positive_euclidean_newton_harnack (p:=2) (by norm_num) hR 0
    (axisPhysicalDensityLift4 S north c) (V∘radialSignedFlatProjection 1)
    (axisPhysicalDensityLift4_smooth S north c).contDiffOn
    (fun z hz=>⟨axisPhysicalDensityLift4_pos S north c (hsub hz),hV0 _,
      by rw [heq hz];simpa only [neg_mul] using axisPhysicalDensityLift4_equation S T north c z⟩)
    (fun z _ s hs hsR=>Hsmall V hVm hV0 hVmo z s hs (hsR.trans hRs))

theorem fixedSpin_axis_physical_density_harnack {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      ball (0:E₄) (4*R)⊆axisPhysicalDensityDomain4 S c ∧
      ∃V:Euclidean 2→ℝ,Measurable V∧(∀x,0≤V x)∧
        flatPotentialMomentThreeHalves V≤ENNReal.ofReal N∧
        EqOn (V∘radialSignedFlatProjection 1) (axisPhysicalDensityPotential4 S north c)
          (ball 0 (4*R)) ∧
        ∀z∈closedBall (0:E₄) R,
          axisPhysicalDensityLift4 S north c 0/euclideanNewtonHarnackConstant 2≤
            axisPhysicalDensityLift4 S north c z∧
          axisPhysicalDensityLift4 S north c z≤euclideanNewtonHarnackConstant 2*
            axisPhysicalDensityLift4 S north c 0:=by
  obtain ⟨R,hR,_,N,hN,H⟩:=fixedSpin_axis_physical_density_harnack_with_radius_cap
    (A:=A) hΛ hJ hδ hδπ (Rcap:=1) (by norm_num)
  exact ⟨R,hR,N,hN,H⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
