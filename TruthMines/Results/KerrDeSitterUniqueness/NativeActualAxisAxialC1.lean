/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialC1
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisAxialValueBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedDensityC1Holder
import Mathlib.Tactic

/-! Actual ordinary-axis H2 estimate with adjustable longitudinal
margin. The two-dimensional normal radial block and the signed
longitudinal direction are the true coordinates. -/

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

private theorem axisAxialC1_projection (x:E₃):
    euclideanPlane (radialSignedFlatProjection 0 x)=radialPoint x:=by
  rw [radialSignedFlatProjection3_eq,microscopicEuclidean_plane]

private theorem axisAxialC1_domain (S:Space)(north:Bool){c R margin δ:ℝ}
    (hm:0<margin)(hRm:R≤margin)(hR4:R≤1/4)(hRδ:R≤δ)(hδ:0<δ)(hδπ:δ<Real.pi/2)
    (hc:4*margin≤c)(hc':c+4*margin≤S.μ*Real.pi):
    ∀x∈closedBall (0:E₃) R,(radialPoint x).1≤1/4∧
      (radialPoint x).2∈Icc (-c) (S.μ*Real.pi-c)∧
      axisPhysicalOrbit S north c (radialPoint x)∈closedOrbitRect2:=by
  intro x hx
  let P:=radialSignedFlatProjection 0 x
  have hNR:‖P‖≤R:=by
    change ‖radialSignedFlatProjection 0 x‖≤R
    rw [radialSignedFlatProjection3_norm]
    simpa only [mem_closedBall,dist_zero_right] using hx
  have hN:(radialPoint x).1≤R:=by
    rw [←axisAxialC1_projection x,euclideanPlane_apply]
    exact ((le_abs_self _).trans (microscopic_coordinate_abs_le P 0)).trans hNR
  have hT:|(radialPoint x).2|≤R:=by
    rw [←axisAxialC1_projection x,euclideanPlane_apply]
    exact (microscopic_coordinate_abs_le P 1).trans hNR
  have hTl:-(R)≤(radialPoint x).2:=(abs_le.mp hT).1
  have hTu:(radialPoint x).2≤R:=(abs_le.mp hT).2
  have hTl':0≤c+(radialPoint x).2:=by linarith
  have hTu':c+(radialPoint x).2≤S.μ*Real.pi:=by linarith
  refine ⟨hN.trans hR4,⟨by linarith,by linarith⟩,?_⟩
  exact relativeAxisCollar_closed north hδ (by linarith)
    (axisPhysicalOrbit_mem_collar S north c hδ (by linarith)
      (norm_nonneg _) (hN.trans hRδ) hTl' hTu')

private theorem axisAxialC1_value (S:Space)(north:Bool)(c:ℝ){Rv R M:ℝ}
    (hRvR:R≤Rv/2)
    (HV:∀z∈physicalDensityHalfWindow 0 (Rv/2),|axisPhysicalVLog S north c (z 0,z 1)|≤M):
    ∀x∈closedBall (0:E₃) R,|lift3 (axisPhysicalVLog S north c) x|≤M:=by
  let P:=radialSignedFlatProjection 0
  intro x hx
  have hNR:‖P x‖≤R:=by
    change ‖radialSignedFlatProjection 0 x‖≤R
    rw [radialSignedFlatProjection3_norm]
    simpa only [mem_closedBall,dist_zero_right] using hx
  have hzero:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i <;> rfl
  have hx':P x∈physicalDensityHalfWindow 0 (Rv/2):=by
    refine ⟨?_,radialSignedFlatProjection3_nonneg x⟩
    rw [mem_closedBall,hzero,dist_zero_right]
    exact hNR.trans hRvR
  have H:=HV (P x) hx'
  change |axisPhysicalVLog S north c (radialPoint x)|≤M
  rw [←axisAxialC1_projection x]
  exact H

private theorem axisAxialC1_source (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ){Λ N Tcap R:ℝ}
    (hΛ:0<Λ)(hS:S.Λ=Λ)
    (hdom:∀x∈closedBall (0:E₃) R,(radialPoint x).1≤1/4∧
      (radialPoint x).2∈Icc (-c) (S.μ*Real.pi-c)∧axisPhysicalOrbit S north c (radialPoint x)∈closedOrbitRect2)
    (Hσ:∀p∈closedOrbitRect2,|S.a p|≤N)
    (HT:∀p∈closedOrbitRect2,twistEnergy S T p≤Tcap):
    ∀x∈ball (0:E₃) R,|axisPhysicalDensityPotential S north c (radialPoint x)|≤2*Λ*Real.exp (2*N)∧
      |twistEnergy S T (axisPhysicalOrbit S north c (radialPoint x))|≤Tcap:=by
  intro x hx
  have hd:=(hdom x (ball_subset_closedBall hx)).2.2
  have hσ:=Hσ _ hd
  have hTw:=HT _ hd
  refine ⟨?_,?_⟩
  · change |2*S.Λ*Real.exp (2*S.a (axisPhysicalOrbit S north c (radialPoint x)))|≤2*Λ*Real.exp (2*N)
    rw [hS,abs_of_nonneg (by positivity)]
    have hsle:S.a (axisPhysicalOrbit S north c (radialPoint x))≤N:=(le_abs_self _).trans hσ
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · rw [abs_of_nonneg (by rw [compactness_twist_energy];positivity)]
    exact hTw

private theorem axisAxialC1_meridian (v:OrbitPlane→ℝ)(ve:∀x y,v (-x,y)=v (x,y)):
    v∘euclideanPlane=lift3 v∘staticRegularSection3:=by
  funext z
  change v (z 0,z 1)=v (radialPoint (staticRegularSection3 z))
  rw [staticRegularSection3_radialPoint]
  by_cases hx:0≤z 0
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),ve]

private theorem axisAxialC1_restrict {q v:OrbitPlane→ℝ}{R:ℝ}{C L:ℝ≥0}
    (hR:0<R)(hR4:R≤1/4)(qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(ve:∀x y,v (-x,y)=v (x,y))
    (hq:∀z∈closedBall (0:E₂) (2*R),0<q (euclideanPlane z)∧
      ‖fderiv ℝ (fun x:E₂=>Real.log (q (euclideanPlane x))) z‖≤L)
    (hQ:HolderOnWith L (15/16:ℝ≥0)
      (fderiv ℝ (fun x:E₂=>Real.log (q (euclideanPlane x)))) (closedBall 0 (2*R)))
    (hB:∀z∈closedBall (0:E₃) (R/32),|lift3 v z|≤C∧‖fderiv ℝ (lift3 v) z‖≤C)
    (hH:HolderOnWith C (17/20:ℝ≥0) (fderiv ℝ (lift3 v)) (closedBall 0 (R/32))):
    PhysicalAxialC1Data (q∘euclideanPlane) (v∘euclideanPlane) (R/32) (C+L):=by
  have hw:=axisAxialC1_meridian v ve
  have H:=physicalC1_section staticRegularSection3 staticRegularSection3_norm
    (lift3_smooth vs ve) hB hH
  rw [←hw] at H
  have hV:HolderOnWith C (4/5:ℝ≥0) (fderiv ℝ (v∘euclideanPlane)) (closedBall 0 (R/32)):=by
    apply holder_of_dist
    intro x hx y hy
    by_cases he:x=y
    · subst y;simp
    · have hd:dist x y≤1:=smallBall_diam_one (by linarith) hx hy
      have J:=H.2.dist_le hx hy
      have ha:((17/20:ℝ≥0):ℝ)=17/20:=by norm_num
      have hb:((4/5:ℝ≥0):ℝ)=4/5:=by norm_num
      rw [ha] at J
      rw [hb]
      exact J.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hd (by norm_num)) C.coe_nonneg)
  have hsub:closedBall (0:E₂) (R/32)⊆closedBall 0 (2*R):=closedBall_subset_closedBall (by linarith)
  exact physicalAxialC1Data_of_bounds (by linarith) (qs.comp euclideanPlane.contDiff)
    (vs.comp euclideanPlane.contDiff) (fun z hz=>hq z (hsub hz)) (hQ.mono hsub) H.1 hV

private theorem axisAxialC1_estimator {R M N Tcap Λ:ℝ}{L:ℝ≥0}
    (hR:0<R)(hR4:R≤1/4)(hM:0≤M)(hΛ:0<Λ)(hTcap:0≤Tcap):
    ∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      let q:=axisPhysicalDensityProfile S north c
      let v:=axisPhysicalVLog S north c
      (∀z∈closedBall (0:E₂) (2*R),0<q (euclideanPlane z)∧
        ‖fderiv ℝ (fun x:E₂=>Real.log (q (euclideanPlane x))) z‖≤L)→
      HolderOnWith L (15/16:ℝ≥0) (fderiv ℝ (fun x:E₂=>Real.log (q (euclideanPlane x)))) (closedBall 0 (2*R))→
      (∀x∈closedBall (0:E₃) R,|lift3 v x|≤M)→
      (∀x∈closedBall (0:E₃) R,(radialPoint x).1≤1/4∧
        (radialPoint x).2∈Icc (-c) (S.μ*Real.pi-c)∧axisPhysicalOrbit S north c (radialPoint x)∈closedOrbitRect2)→
      (∀x∈ball (0:E₃) R,|axisPhysicalDensityPotential S north c (radialPoint x)|≤2*Λ*Real.exp (2*N)∧
        |twistEnergy S T (axisPhysicalOrbit S north c (radialPoint x))|≤Tcap)→
      PhysicalAxialC1Data (q∘euclideanPlane) (v∘euclideanPlane) (R/32) (C+L):=by
  obtain ⟨C,HC⟩:=axialProduct_lift3_holder_twenty (R:=R) hR hM L.coe_nonneg
    (show 0≤2*Λ*Real.exp (2*N) by positivity) hTcap L
  refine ⟨C,?_⟩
  intro S T north c
  dsimp only
  intro hq hQ hv hd hQT
  let q:=axisPhysicalDensityProfile S north c
  let v:=axisPhysicalVLog S north c
  let Q:=axisPhysicalDensityPotential S north c
  let TT:=fun p:OrbitPlane=>twistEnergy S T (axisPhysicalOrbit S north c p)
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have vs:=axisPhysicalVLog_smooth S north c
  have ve:=axisPhysicalVLog_even S north c
  obtain ⟨g,gs,_ge,hg,hEq⟩:=axisPhysical_axialProduct_lift3 S T north c
  have hsub:closedBall (0:E₂) R⊆closedBall 0 (2*R):=closedBall_subset_closedBall (by linarith)
  obtain ⟨hB,hH⟩:=HC q v Q TT g qs qe vs ve gs.continuous hg
    (fun z hz=>(hq z (ball_subset_closedBall hz)).1) (fun z hz=>(hq z (hsub hz)).2)
    (hQ.mono hsub) hv hQT
    (fun x hx=>hEq x (hd x (ball_subset_closedBall hx)).1 (hd x (ball_subset_closedBall hx)).2.1)
  exact axisAxialC1_restrict hR hR4 qs vs ve hq hQ hB hH

private theorem axisAxialC1_log_data (S:Space)(north:Bool)(c:ℝ){Rq:ℝ}{C L:ℝ≥0}
    (hp0:0<axisPhysicalDensityProfile S north c (0,0))
    (hp:NormalizedDensityC1DataAt
      (densityNormalizedAt (fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)) 0)
      0 (Rq/32) (euclideanNewtonHarnackConstant 2) C L (15/16)):
    let p:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
    (∀z∈closedBall (0:E₂) (Rq/32),0<p z∧‖fderiv ℝ (fun x=>Real.log (p x)) z‖≤L)∧
    HolderOnWith L (15/16:ℝ≥0) (fderiv ℝ (fun x=>Real.log (p x))) (closedBall 0 (Rq/32)):=by
  let p:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
  have ps:ContDiff ℝ ∞ p:=(axisPhysicalDensityProfile_smooth S north c).comp euclideanPlane.contDiff
  exact physicalDensity_log_derivative_data (q:=p) (c:=0) (r:=Rq/32)
    (K:=euclideanNewtonHarnackConstant 2) (C:=C) (L:=L) (α:=15/16) ps
    (by simpa [p] using hp0) (euclideanNewtonHarnackConstant_pos 2) hp

theorem fixedSpin_axis_physical_axial_C1 {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin/2∧r≤1/8∧∃K:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀(north:Bool)(c:ℝ),
      4*margin≤c→c+4*margin≤S.μ*Real.pi→
      let q:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let v:=fun z:E₂=>axisPhysicalVLog S north c (z 0,z 1)
      PhysicalAxialC1Data q v r K:=by
  obtain ⟨Rq,hRq,hRqcap,_hRq1,Cq,Lq,Hq⟩:=fixedSpin_axis_physical_density_C1_p96 (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨mV,hmV,hmVcap,Rv,hRv,hRvδ,M,hM,HV⟩:=fixedSpin_axis_physical_axial_value_bound (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨N,_hN,Hσ⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Tcap,hTcap,HT⟩:=fixedSpin_actual_twist_cap (A:=A) hΛ hJ hδ hδπ
  let margin:=max Rq mV
  have hm:0<margin:=hRq.trans_le (le_max_left _ _)
  have hmcap:margin≤Rcap:=max_le hRqcap hmVcap
  let R:=min (Rq/64) (min (Rv/2) (1/4))
  have hR:0<R:=by dsimp[R];positivity
  have hRqR:R≤Rq/64:=min_le_left _ _
  have hRvR:R≤Rv/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hR4:R≤1/4:=(min_le_right _ _).trans (min_le_right _ _)
  have hRδ:R≤δ:=by linarith only [hRvR,hRv,hRvδ]
  have hRm:R≤margin:=by linarith only [hRqR,hRq,le_max_left Rq mV]
  obtain ⟨C,HC⟩:=axisAxialC1_estimator (N:=N) (L:=Lq) hR hR4 hM hΛ hTcap
  refine ⟨margin,hm,hmcap,R/32,by positivity,by linarith only [hRm,hm],by linarith only [hR4],C+Lq,?_⟩
  intro S T hS hT hAl hAr north c hc hc'
  have hcq:4*Rq≤c:=by linarith only [hc,le_max_left Rq mV]
  have hcq':c+4*Rq≤S.μ*Real.pi:=by linarith only [hc',le_max_left Rq mV]
  have hcv:4*mV≤c:=by linarith only [hc,le_max_right Rq mV]
  have hcv':c+4*mV≤S.μ*Real.pi:=by linarith only [hc',le_max_right Rq mV]
  obtain ⟨_hDomain,_hq0,hp0,_hQ4,hp⟩:=Hq S T hS hT hAl hAr north c hcq hcq'
  obtain ⟨hpos,hlog⟩:=axisAxialC1_log_data S north c (Rq:=Rq) (C:=Cq) (L:=Lq)
    (by simpa using hp0) hp
  have hsub:closedBall (0:E₂) (2*R)⊆closedBall 0 (Rq/32):=closedBall_subset_closedBall (by linarith only [hRqR])
  have hdom:=axisAxialC1_domain S north hm hRm hR4 hRδ hδ hδπ hc hc'
  have hv:=axisAxialC1_value S north c hRvR (HV S T hS hT hAl hAr north c hcv hcv')
  have hQT:=axisAxialC1_source S T north c hΛ hS hdom
    (Hσ S T hS hT hAl hAr) (HT S T hS hT hAl hAr)
  exact HC S T north c (fun z hz=>hpos z (hsub hz)) (hlog.mono hsub) hv hdom hQT

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
