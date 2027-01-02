/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityMeridians
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAxisDensityHarnack
import Mathlib.Tactic

/-! # Actual unweighted logarithmic density gradients at physical edges

The radius and L5 bound precede every fixed-spin solution and chart.
The full chart comparison and the smaller closed meridional moment
are valid together, with the same center-normalization. This uses only
the previously verified local, truncated potential moments.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def physicalDensityHalfWindow (c R:ℝ):Set E₂:=
  closedBall (microscopicEuclidean (0,c)) R∩{z|0≤z 0}

def physicalDensityQuarterWindow (R:ℝ):Set E₂:=
  closedBall (0:E₂) R∩{z|0≤z 0∧0≤z 1}

theorem physicalDensityHalfWindow_measurable (c R:ℝ):MeasurableSet (physicalDensityHalfWindow c R):=
  measurableSet_closedBall.inter (isClosed_le continuous_const (EuclideanSpace.proj (0:Fin 2)).continuous).measurableSet

theorem physicalDensityQuarterWindow_measurable (R:ℝ):MeasurableSet (physicalDensityQuarterWindow R):=
  measurableSet_closedBall.inter ((isClosed_le continuous_const (EuclideanSpace.proj (0:Fin 2)).continuous).inter
    (isClosed_le continuous_const (EuclideanSpace.proj (1:Fin 2)).continuous)).measurableSet

private theorem flatWindow_volume_bound {R:ℝ}(hR:0<R)(c:E₂)(D:Set E₂)
    (hsub:D⊆closedBall c (R/2)):volume D≤ENNReal.ofReal (Real.pi*R^2):=by
  have hB:volume (ball c R)=ENNReal.ofReal (Real.pi*R^2):=by
    rw [←plane_ball_real_volume c hR.le]
    exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [←hB]
  exact measure_mono (hsub.trans (closedBall_subset_ball (by linarith)))

private theorem physicalDensityHalfWindow_section (c r:ℝ)(z:E₂)
    (hz:z∈physicalDensityHalfWindow c r):
    densityMeridianSection4 z∈closedBall (nativeOpenHorizonCenter4 c) r ∧
      radialSignedFlatProjection 1 (densityMeridianSection4 z)=z:=by
  refine ⟨?_,densityMeridianSection4_projection z hz.2⟩
  rw [←densityMeridianSection4_horizonCenter,mem_closedBall,densityMeridianSection4_distance]
  exact hz.1

private theorem physicalDensityQuarterWindow_section (r:ℝ)(z:E₂)
    (hz:z∈physicalDensityQuarterWindow r):
    densityMeridianSection6 z∈closedBall (0:Euclidean 6) r ∧
      doubleRadialFlatProjection 1 1 (densityMeridianSection6 z)=z:=by
  refine ⟨?_,densityMeridianSection6_projection z hz.2.1 hz.2.2⟩
  rw [←map_zero densityMeridianSection6,mem_closedBall,densityMeridianSection6_distance]
  exact hz.1

theorem fixedSpin_corner_physical_logDensity_L5 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ right north:Bool,
      let q:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let F:=fun z=>‖fderiv ℝ (fun y=>Real.log (q y)) z‖^5
      0<q 0∧
      (∀z∈physicalDensityQuarterWindow R,q 0/euclideanNewtonHarnackConstant 4≤q z∧
        q z≤euclideanNewtonHarnackConstant 4*q 0)∧
      IntegrableOn F (physicalDensityQuarterWindow (R/2))∧
        (∫ z in physicalDensityQuarterWindow (R/2),F z)≤N:=by
  obtain ⟨R,hR,M,hM,H⟩:=fixedSpin_corner_physical_density_harnack (A:=A) hΛ hJ hδ hδπ
  obtain ⟨K,hK,hker⟩:=doubleRadialFlatProjection_kernel_bounds 1 1
  obtain ⟨N,hN,HN⟩:=flatLift_logDensity_gradient_L5 (p:=4) (by norm_num)
    hK.le hR (show 1≤euclideanNewtonHarnackConstant 4 by norm_num [euclideanNewtonHarnackConstant])
    hM (show 0≤Real.pi*R^2 by positivity) hker
  refine ⟨R,hR,N,hN,?_⟩
  intro S T hS hT hAl hAr right north q F
  obtain ⟨hsub,V,hVm,hV0,hVmo,heq,hcmp⟩:=H S T hS hT hAl hAr right north
  let u:=cornerPhysicalDensityLift6 S right north
  have huc:0<u 0:=cornerPhysicalDensityLift6_pos S right north (hsub (mem_ball_self (by positivity)))
  have hP(z:Euclidean 6)(hz:z∈closedBall (0:Euclidean 6) R):
      Δ u z=-(V (doubleRadialFlatProjection 1 1 z)*u z):=by
    have hz':z∈ball (0:Euclidean 6) (4*R):=closedBall_subset_ball (by linarith) hz
    rw [show V (doubleRadialFlatProjection 1 1 z)=cornerPhysicalDensityPotential6 S right north z from heq hz']
    simpa only [u,neg_mul] using cornerPhysicalDensityLift6_equation S T right north (hsub hz')
  have hq(z:E₂):u (densityMeridianSection6 z)=q z:=cornerPhysicalDensityMeridian_eq S right north z
  have hq0:u 0=q 0:=by simpa only [map_zero] using hq 0
  refine ⟨hq0 ▸ huc,?_,?_⟩
  · intro z hz
    have hb:=hcmp (densityMeridianSection6 z) (physicalDensityQuarterWindow_section R z hz).1
    rwa [←hq0,←hq z]
  have HH:=HN V hVm hV0 hVmo 0 u (cornerPhysicalDensityLift6_smooth S right north) huc hcmp hP
    densityMeridianSection6 densityMeridianSection6_opNorm
    (physicalDensityQuarterWindow (R/2)) (physicalDensityQuarterWindow_measurable _)
    (flatWindow_volume_bound hR 0 _ inter_subset_left) (physicalDensityQuarterWindow_section (R/2))
  have E:(fun y:E₂=>Real.log (u (densityMeridianSection6 y)))=fun y=>Real.log (q y):=by
    funext y
    rw [hq y]
  rw [E] at HH
  exact HH

theorem fixedSpin_axis_physical_logDensity_L5_with_radius_cap {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2) {Rcap:ℝ}(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      let q:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let F:=fun z=>‖fderiv ℝ (fun y=>Real.log (q y)) z‖^5
      0<q 0∧
      (∀z∈physicalDensityHalfWindow 0 R,q 0/euclideanNewtonHarnackConstant 2≤q z∧
        q z≤euclideanNewtonHarnackConstant 2*q 0)∧
      IntegrableOn F (physicalDensityHalfWindow 0 (R/2))∧
        (∫ z in physicalDensityHalfWindow 0 (R/2),F z)≤N:=by
  obtain ⟨R,hR,hRcap,M,hM,H⟩:=fixedSpin_axis_physical_density_harnack_with_radius_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨K,hK,hker⟩:=radialSignedFlatProjection_kernel_bounds 1
  obtain ⟨N,hN,HN⟩:=flatLift_logDensity_gradient_L5 (p:=2) (by norm_num)
    hK.le hR (show 1≤euclideanNewtonHarnackConstant 2 by norm_num [euclideanNewtonHarnackConstant])
    hM (show 0≤Real.pi*R^2 by positivity) hker
  refine ⟨R,hR,hRcap,N,hN,?_⟩
  intro S T hS hT hAl hAr north c hc hc' q F
  obtain ⟨hsub,V,hVm,hV0,hVmo,heq,hcmp⟩:=H S T hS hT hAl hAr north c hc hc'
  let u:=axisPhysicalDensityLift4 S north c
  have huc:0<u 0:=axisPhysicalDensityLift4_pos S north c (hsub (mem_ball_self (by positivity)))
  have hP(z:E₄)(hz:z∈closedBall (0:E₄) R):
      Δ u z=-(V (radialSignedFlatProjection 1 z)*u z):=by
    have hz':z∈ball (0:E₄) (4*R):=closedBall_subset_ball (by linarith) hz
    rw [show V (radialSignedFlatProjection 1 z)=axisPhysicalDensityPotential4 S north c z from heq hz']
    simpa only [u,neg_mul] using axisPhysicalDensityLift4_equation S T north c z
  have hq(z:E₂):u (densityMeridianSection4 z)=q z:=axisPhysicalDensityMeridian_eq S north c z
  have hq0:u 0=q 0:=by simpa only [map_zero] using hq 0
  have hcenter:nativeOpenHorizonCenter4 0=0:=by ext i;fin_cases i <;> rfl
  have hsect(r:ℝ)(z:E₂)(hz:z∈physicalDensityHalfWindow 0 r):
      densityMeridianSection4 z∈closedBall (0:E₄) r ∧ radialSignedFlatProjection 1 (densityMeridianSection4 z)=z:=by
    simpa only [hcenter] using physicalDensityHalfWindow_section 0 r z hz
  refine ⟨hq0 ▸ huc,?_,?_⟩
  · intro z hz
    have hb:=hcmp (densityMeridianSection4 z) (hsect R z hz).1
    rwa [←hq0,←hq z]
  have HH:=HN V hVm hV0 hVmo 0 u (axisPhysicalDensityLift4_smooth S north c) huc hcmp hP
    densityMeridianSection4 densityMeridianSection4_opNorm
    (physicalDensityHalfWindow 0 (R/2)) (physicalDensityHalfWindow_measurable _ _)
    (flatWindow_volume_bound hR (microscopicEuclidean (0,0)) _ inter_subset_left) (hsect (R/2))
  have E:(fun y:E₂=>Real.log (u (densityMeridianSection4 y)))=fun y=>Real.log (q y):=by
    funext y
    rw [hq y]
  rw [E] at HH
  exact HH

theorem fixedSpin_axis_physical_logDensity_L5 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      let q:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let F:=fun z=>‖fderiv ℝ (fun y=>Real.log (q y)) z‖^5
      0<q 0∧
      (∀z∈physicalDensityHalfWindow 0 R,q 0/euclideanNewtonHarnackConstant 2≤q z∧
        q z≤euclideanNewtonHarnackConstant 2*q 0)∧
      IntegrableOn F (physicalDensityHalfWindow 0 (R/2))∧
        (∫ z in physicalDensityHalfWindow 0 (R/2),F z)≤N:=by
  obtain ⟨R,hR,_,N,hN,H⟩:=fixedSpin_axis_physical_logDensity_L5_with_radius_cap
    (A:=A) hΛ hJ hδ hδπ (Rcap:=1) (by norm_num)
  exact ⟨R,hR,N,hN,H⟩

theorem fixedSpin_horizon_physical_logDensity_L5 {Λ J A:ℝ}
    (hΛ:0<Λ)(hJ:J≠0):
    ∃R>0,∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (right:Bool)(c:ℝ),4*R≤c→c+4*R≤Real.pi→
      let q:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
      let F:=fun z=>‖fderiv ℝ (fun y=>Real.log (q y)) z‖^5
      let c₀:=microscopicEuclidean (0,c)
      0<q c₀∧
      (∀z∈physicalDensityHalfWindow c R,q c₀/euclideanNewtonHarnackConstant 2≤q z∧
        q z≤euclideanNewtonHarnackConstant 2*q c₀)∧
      IntegrableOn F (physicalDensityHalfWindow c (R/2))∧
        (∫ z in physicalDensityHalfWindow c (R/2),F z)≤N:=by
  obtain ⟨R,hR,M,hM,H⟩:=fixedSpin_horizon_physical_density_harnack (A:=A) hΛ hJ
  obtain ⟨K,hK,hker⟩:=radialSignedFlatProjection_kernel_bounds 1
  obtain ⟨N,hN,HN⟩:=flatLift_logDensity_gradient_L5 (p:=2) (by norm_num)
    hK.le hR (show 1≤euclideanNewtonHarnackConstant 2 by norm_num [euclideanNewtonHarnackConstant])
    hM (show 0≤Real.pi*R^2 by positivity) hker
  refine ⟨R,hR,N,hN,?_⟩
  intro S T hS hT hAl hAr right c hc hc' q F c₀
  obtain ⟨hsub,V,hVm,hV0,hVmo,heq,hcmp⟩:=H S T hS hT hAl hAr right c hc hc'
  let u:=horizonDensityLift4 S right
  let z₀:=nativeOpenHorizonCenter4 c
  have huc:0<u z₀:=horizonDensityLift4_pos S right (hsub (mem_ball_self (by positivity)))
  have hP(z:E₄)(hz:z∈closedBall z₀ R):Δ u z=-(V (radialSignedFlatProjection 1 z)*u z):=by
    have hz':z∈ball z₀ (4*R):=closedBall_subset_ball (by linarith) hz
    rw [show V (radialSignedFlatProjection 1 z)=horizonDensityPotential4 S right z from heq hz']
    simpa only [u,neg_mul] using horizonDensityLift4_equation S T right (hsub hz')
  have hq(z:E₂):u (densityMeridianSection4 z)=q z:=horizonPhysicalDensityMeridian_eq S right z
  have hq0:u z₀=q c₀:=by
    change u (nativeOpenHorizonCenter4 c)=q c₀
    rw [←densityMeridianSection4_horizonCenter c]
    exact hq c₀
  refine ⟨hq0 ▸ huc,?_,?_⟩
  · intro z hz
    have hb:=hcmp (densityMeridianSection4 z) (physicalDensityHalfWindow_section c R z hz).1
    rwa [←hq0,←hq z]
  have HH:=HN V hVm hV0 hVmo z₀ u (horizonDensityLift4_smooth S right) huc hcmp hP
    densityMeridianSection4 densityMeridianSection4_opNorm
    (physicalDensityHalfWindow c (R/2)) (physicalDensityHalfWindow_measurable _ _)
    (flatWindow_volume_bound hR c₀ _ inter_subset_left) (physicalDensityHalfWindow_section c (R/2))
  have E:(fun y:E₂=>Real.log (u (densityMeridianSection4 y)))=fun y=>Real.log (q y):=by
    funext y
    rw [hq y]
  rw [E] at HH
  exact HH

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
