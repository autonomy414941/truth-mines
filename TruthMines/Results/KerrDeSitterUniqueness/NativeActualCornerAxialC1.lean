/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalAxialC1Data
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxialRadialHolderSpecializations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxialHolderComplete
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialValueBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import Mathlib.Tactic

/-! Actual corner H2 estimate. The two radial blocks are genuinely
dimension two; the density H1 bound uses its separate dimension-six
lift and is restricted to its exact meridian. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem cornerAxialC1_projection (x:E₄):
    euclideanPlane (doubleRadialFlatProjection 0 0 x)=radialPoint22 x:=by
  rw [doubleRadialFlatProjection22_eq,microscopicEuclidean_plane]

private theorem cornerAxialC1_domain (S:Space)(right north:Bool){Rq R δ:ℝ}
    (hRq:0<Rq)(hRqR:R≤Rq/64)(hR4:R≤1/4)(hRδ:R≤δ)(hδ:0<δ)(hδπ:δ<Real.pi/2)
    (hDomain:ball (0:Euclidean 6) (4*Rq)⊆cornerPhysicalDensityDomain6 S):
    ∀x∈closedBall (0:E₄) R,(radialPoint22 x).1≤S.μ*Real.pi∧(radialPoint22 x).2≤1/4∧
      cornerPhysicalOrbit S right north (radialPoint22 x)∈closedOrbitRect2:=by
  let P:=doubleRadialFlatProjection 0 0
  have hPx(x:E₄):euclideanPlane (P x)=radialPoint22 x:=by
    change euclideanPlane (doubleRadialFlatProjection 0 0 x)=radialPoint22 x
    rw [doubleRadialFlatProjection22_eq,microscopicEuclidean_plane]
  have hNR(x:E₄)(hx:x∈closedBall (0:E₄) R):‖P x‖≤R:=by
    change ‖doubleRadialFlatProjection 0 0 x‖≤R
    rw [doubleRadialFlatProjection22_norm]
    simpa only [mem_closedBall,dist_zero_right] using hx
  intro x hx
  have hB:densityMeridianSection6 (P x)∈ball (0:Euclidean 6) (4*Rq):=by
    rw [mem_ball_zero_iff,densityMeridianSection6_norm]
    linarith [hNR x hx]
  have hRad:radialPoint6 (densityMeridianSection6 (P x))=radialPoint22 x:=by
    rw [densityMeridianSection6_radialPoint,abs_of_nonneg (doubleRadialFlatProjection22_nonneg x 0),
      abs_of_nonneg (doubleRadialFlatProjection22_nonneg x 1)]
    exact hPx x
  have hA:(radialPoint22 x).1<S.μ*Real.pi:=by
    rw [←hRad];exact (hDomain hB).1
  have hB':(radialPoint22 x).2≤R:=by
    rw [←hPx x,euclideanPlane_apply]
    exact ((le_abs_self _).trans (microscopic_coordinate_abs_le (P x) 1)).trans (hNR x hx)
  have hp0:0≤(radialPoint22 x).1:=norm_nonneg _
  have hp1:0≤(radialPoint22 x).2:=norm_nonneg _
  refine ⟨hA.le,hB'.trans hR4,?_⟩
  exact relativeAxisCollar_closed north hδ (by linarith) (cornerPhysicalOrbit_mem_collar S right north
    hδ (by linarith) hp0 hA.le hp1 (hB'.trans hRδ))

private theorem cornerAxialC1_value (S:Space)(right north:Bool){Rv R M:ℝ}
    (hRvR:R≤Rv/2)
    (HV:∀z∈physicalDensityQuarterWindow (Rv/2),|cornerPhysicalVLog S right north (z 0,z 1)|≤M):
    ∀x∈closedBall (0:E₄) R,|lift22 (cornerPhysicalVLog S right north) x|≤M:=by
  let v:=cornerPhysicalVLog S right north
  let P:=doubleRadialFlatProjection 0 0
  intro x hx
  have hNR:‖P x‖≤R:=by
    change ‖doubleRadialFlatProjection 0 0 x‖≤R
    rw [doubleRadialFlatProjection22_norm]
    simpa only [mem_closedBall,dist_zero_right] using hx
  have hx':P x∈physicalDensityQuarterWindow (Rv/2):=
    ⟨by rw [mem_closedBall,dist_zero_right];exact hNR.trans hRvR,
     doubleRadialFlatProjection22_nonneg x 0,doubleRadialFlatProjection22_nonneg x 1⟩
  have H:=HV (P x) hx'
  change |v (radialPoint22 x)|≤M
  rw [←cornerAxialC1_projection x]
  exact H

private theorem cornerAxialC1_source (S:Space)(T:GlobalTwist S)(right north:Bool){Λ N Tcap R:ℝ}
    (hΛ:0<Λ)(hS:S.Λ=Λ)
    (hdom:∀x∈closedBall (0:E₄) R,(radialPoint22 x).1≤S.μ*Real.pi∧(radialPoint22 x).2≤1/4∧
      cornerPhysicalOrbit S right north (radialPoint22 x)∈closedOrbitRect2)
    (Hσ:∀p∈closedOrbitRect2,|S.a p|≤N)
    (HT:∀p∈closedOrbitRect2,twistEnergy S T p≤Tcap):
    ∀x∈ball (0:E₄) R,|cornerPhysicalDensityPotential S right north (radialPoint22 x)|≤2*Λ*Real.exp (2*N)∧
      |twistEnergy S T (cornerPhysicalOrbit S right north (radialPoint22 x))|≤Tcap:=by
  intro x hx
  have hd:=(hdom x (ball_subset_closedBall hx)).2.2
  have hσ:=Hσ _ hd
  have hTw:=HT _ hd
  refine ⟨?_,?_⟩
  · change |2*S.Λ*Real.exp (2*S.a (cornerPhysicalOrbit S right north (radialPoint22 x)))|≤2*Λ*Real.exp (2*N)
    rw [hS,abs_of_nonneg (by positivity)]
    have hsle: S.a (cornerPhysicalOrbit S right north (radialPoint22 x))≤N :=
      (le_abs_self _).trans hσ
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · rw [abs_of_nonneg (by rw [compactness_twist_energy];positivity)]
    exact hTw

private theorem cornerAxialC1_meridian (v:OrbitPlane→ℝ)(ve:DoublyEven v):
    v∘euclideanPlane=lift22 v∘densityMeridianSection4:=by
  funext z
  change v (z 0,z 1)=v (radialPoint22 (densityMeridianSection4 z))
  rw [densityMeridianSection22_point]
  by_cases h0:0≤z 0
  · rw [abs_of_nonneg h0]
    by_cases h1:0≤z 1
    · rw [abs_of_nonneg h1]
    · rw [abs_of_neg (lt_of_not_ge h1),ve.2]
  · rw [abs_of_neg (lt_of_not_ge h0)]
    by_cases h1:0≤z 1
    · rw [abs_of_nonneg h1,ve.1]
    · rw [abs_of_neg (lt_of_not_ge h1),ve.1,ve.2]

private theorem cornerAxialC1_restrict {q v:OrbitPlane→ℝ}{R:ℝ}{C L:ℝ≥0}
    (hR:0<R)(hR4:R≤1/4)(qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(ve:DoublyEven v)
    (hq:∀z∈closedBall (0:E₂) (2*R),0<q (euclideanPlane z)∧
      ‖fderiv ℝ (fun x:E₂=>Real.log (q (euclideanPlane x))) z‖≤L)
    (hQ:HolderOnWith L (15/16:ℝ≥0)
      (fderiv ℝ (fun x:E₂=>Real.log (q (euclideanPlane x)))) (closedBall 0 (2*R)))
    (hB:∀z∈closedBall (0:E₄) (R/32),|lift22 v z|≤C∧‖fderiv ℝ (lift22 v) z‖≤C)
    (hH:HolderOnWith C (4/5:ℝ≥0) (fderiv ℝ (lift22 v)) (closedBall 0 (R/32))):
    PhysicalAxialC1Data (q∘euclideanPlane) (v∘euclideanPlane) (R/32) (C+L):=by
  have hw:=cornerAxialC1_meridian v ve
  have H:=physicalC1_section densityMeridianSection4 densityMeridianSection4_norm
    (lift22_smooth vs ve) hB hH
  rw [←hw] at H
  have hsub:closedBall (0:E₂) (R/32)⊆closedBall 0 (2*R):=closedBall_subset_closedBall (by linarith)
  exact physicalAxialC1Data_of_bounds (by linarith) (qs.comp euclideanPlane.contDiff)
    (vs.comp euclideanPlane.contDiff) (fun z hz=>hq z (hsub hz)) (hQ.mono hsub) H.1 H.2

private theorem cornerAxialC1_estimator {R M N Tcap Λ:ℝ}{L:ℝ≥0}
    (hR:0<R)(hR4:R≤1/4)(hM:0≤M)(hΛ:0<Λ)(hTcap:0≤Tcap):
    ∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S)(right north:Bool),
      let q:=cornerPhysicalDensityProfile S right north
      let v:=cornerPhysicalVLog S right north
      (∀z∈closedBall (0:E₂) (2*R),0<q (euclideanPlane z)∧
        ‖fderiv ℝ (fun x:E₂=>Real.log (q (euclideanPlane x))) z‖≤L)→
      HolderOnWith L (15/16:ℝ≥0) (fderiv ℝ (fun x:E₂=>Real.log (q (euclideanPlane x)))) (closedBall 0 (2*R))→
      (∀x∈closedBall (0:E₄) R,|lift22 v x|≤M)→
      (∀x∈closedBall (0:E₄) R,(radialPoint22 x).1≤S.μ*Real.pi∧(radialPoint22 x).2≤1/4∧
        cornerPhysicalOrbit S right north (radialPoint22 x)∈closedOrbitRect2)→
      (∀x∈ball (0:E₄) R,|cornerPhysicalDensityPotential S right north (radialPoint22 x)|≤2*Λ*Real.exp (2*N)∧
        |twistEnergy S T (cornerPhysicalOrbit S right north (radialPoint22 x))|≤Tcap)→
      PhysicalAxialC1Data (q∘euclideanPlane) (v∘euclideanPlane) (R/32) (C+L):=by
  obtain ⟨C,HC⟩:=axialProduct_lift22_holder_twenty (R:=R) hR hM L.coe_nonneg
    (show 0≤2*Λ*Real.exp (2*N) by positivity) hTcap L
  refine ⟨C,?_⟩
  intro S T right north
  dsimp only
  intro hq hQ hv hd hQT
  let q:=cornerPhysicalDensityProfile S right north
  let v:=cornerPhysicalVLog S right north
  let Q:=cornerPhysicalDensityPotential S right north
  let TT:=fun p:OrbitPlane=>twistEnergy S T (cornerPhysicalOrbit S right north p)
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  have ve:=cornerPhysicalVLog_even S right north
  obtain ⟨g,gs,_ge,hg,hEq⟩:=cornerPhysical_axialProduct_lift22 S T right north
  have hsub:closedBall (0:E₂) R⊆closedBall 0 (2*R):=closedBall_subset_closedBall (by linarith)
  obtain ⟨hB,hH⟩:=HC q v Q TT g qs qe vs ve gs.continuous hg
    (fun z hz=>(hq z (ball_subset_closedBall hz)).1) (fun z hz=>(hq z (hsub hz)).2)
    (hQ.mono hsub) hv hQT
    (fun x hx=>hEq x (hd x (ball_subset_closedBall hx)).1 (hd x (ball_subset_closedBall hx)).2.1)
  exact cornerAxialC1_restrict hR hR4 qs vs ve hq hQ hB hH

private theorem cornerAxialC1_log_data (S:Space)(right north:Bool){Rq:ℝ}{C L:ℝ≥0}
    (hp0:0<cornerPhysicalDensityProfile S right north (0,0))
    (hp:NormalizedDensityC1DataAt
      (densityNormalizedAt (fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)) 0)
      0 (Rq/32) (euclideanNewtonHarnackConstant 4) C L (15/16)):
    let p:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
    (∀z∈closedBall (0:E₂) (Rq/32),0<p z∧‖fderiv ℝ (fun x=>Real.log (p x)) z‖≤L)∧
    HolderOnWith L (15/16:ℝ≥0) (fderiv ℝ (fun x=>Real.log (p x))) (closedBall 0 (Rq/32)):=by
  let p:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
  have ps:ContDiff ℝ ∞ p:=(cornerPhysicalDensityProfile_smooth S right north).comp euclideanPlane.contDiff
  exact physicalDensity_log_derivative_data (q:=p) (c:=0) (r:=Rq/32)
    (K:=euclideanNewtonHarnackConstant 4) (C:=C) (L:=L) (α:=15/16) ps
    (by simpa [p] using hp0) (euclideanNewtonHarnackConstant_pos 4) hp

theorem fixedSpin_corner_physical_axial_C1 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃r>0,r≤1/8∧∃K:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
      let q:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let v:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
      PhysicalAxialC1Data q v r K:=by
  obtain ⟨Rq,hRq,hRq1,Cq,Lq,Hq⟩:=fixedSpin_corner_physical_density_C1_p96 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Rv,hRv,hRvδ,M,hM,HV⟩:=fixedSpin_corner_physical_axial_value_bound (A:=A) hΛ hJ hδ hδπ
  obtain ⟨N,hN,Hσ⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Tcap,hTcap,HT⟩:=fixedSpin_actual_twist_cap (A:=A) hΛ hJ hδ hδπ
  let R:=min (Rq/64) (min (Rv/2) (1/4))
  have hR:0<R:=by dsimp[R];positivity
  have hRqR:R≤Rq/64:=min_le_left _ _
  have hRvR:R≤Rv/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hR4:R≤1/4:=(min_le_right _ _).trans (min_le_right _ _)
  have hRδ:R≤δ:=by linarith
  obtain ⟨C,HC⟩:=cornerAxialC1_estimator (N:=N) (L:=Lq) hR hR4 hM hΛ hTcap
  refine ⟨R/32,by positivity,by linarith,C+Lq,?_⟩
  intro S T hS hT hAl hAr right north
  obtain ⟨hDomain,_hq0,hp0,_hQ6,hp⟩:=Hq S T hS hT hAl hAr right north
  obtain ⟨hpos,hlog⟩:=cornerAxialC1_log_data S right north (Rq:=Rq) (C:=Cq) (L:=Lq)
    (by simpa using hp0) hp
  have hsub:closedBall (0:E₂) (2*R)⊆closedBall 0 (Rq/32):=closedBall_subset_closedBall (by linarith only [hRqR])
  have hPxdom:=cornerAxialC1_domain S right north hRq hRqR hR4 hRδ hδ hδπ hDomain
  have hv:=cornerAxialC1_value S right north hRvR (HV S T hS hT hAl hAr right north)
  have hQT:=cornerAxialC1_source S T right north hΛ hS hPxdom
    (Hσ S T hS hT hAl hAr) (HT S T hS hT hAl hAr)
  exact HC S T right north (fun z hz=>hpos z (hsub hz)) (hlog.mono hsub) hv hPxdom hQT

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
