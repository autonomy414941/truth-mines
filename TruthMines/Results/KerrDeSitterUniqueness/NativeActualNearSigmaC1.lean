/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisAxialC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalSignedPacked
public import TruthMines.Results.KerrDeSitterUniqueness.NativeModulusFloor
import all TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowSigmaFromFourthMoment
import Mathlib.Tactic

/-! The third signed local regularity step of H at the physical
corner and ordinary axis. The actual regular logarithm estimates
and the two genuine reflected normal derivatives control the
Cartesian divided sources; no estimate of the unnormalized
complementary logarithm's value is needed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem PhysicalAxialC1Data.mono_radius {q v:E₂→ℝ}{r R:ℝ}{K:ℝ≥0}
    (h:PhysicalAxialC1Data q v R K)(hr:r≤R):PhysicalAxialC1Data q v r K:=by
  have hs:closedBall (0:E₂) r⊆closedBall 0 R:=closedBall_subset_closedBall hr
  exact ⟨fun z hz=>h.q_pos z (hs hz),fun z hz=>h.v_value_gradient z (hs hz),
    h.v_derivative_holder.mono hs,fun z hz=>h.log_gradient z (hs hz),
    h.log_derivative_holder.mono hs,fun z hz=>h.ell_gradient z (hs hz),
    h.ell_derivative_holder.mono hs⟩

/-- Quantifiers for the actual regular-log estimate and the signed
conformal source can be combined before selection of any field.
The source order is reversed precisely in the normal-first
ordinary-axis charts. -/
theorem physicalAxial_signed_sigma_C1 {R M Tcap:ℝ}{K:ℝ≥0}
    (hR:0<R)(hM:0≤M):
    ∃C:ℝ≥0,∀(i j swap:Bool)(q v u Tkin:E₂→ℝ),
      let ell:=fun z=>Real.log (q z)-v z
      let V:=if swap then ell else v
      let E:=if swap then v else ell
      PhysicalAxialC1Data q v R K→
      UnitPhysicalSignedPackedData R i j q V E u Tkin→
      (∀z∈closedBall 0 R,|u z|≤M∧|Tkin z|≤Tcap)→
      (∀z∈closedBall 0 (R/32),|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ))∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 (R/32)):=by
  let M0:=max M (max (K:ℝ) Tcap)
  have hM0:0≤M0:=hM.trans (le_max_left _ _)
  have hK0:(K:ℝ)≤M0:=(le_max_left _ _).trans (le_max_right _ _)
  have hT0:Tcap≤M0:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N,_hN,C,HC⟩:=signed_planar_sigma_source_nineHalves (H:=K) hR hM0
  refine ⟨C,?_⟩
  intro i j swap q v u Tkin ell V E h hv hBound
  have hV:HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ V) (closedBall 0 R):=by
    cases swap
    · exact h.v_derivative_holder
    · exact h.ell_derivative_holder
  have hE:HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ E) (closedBall 0 R):=by
    cases swap
    · exact h.ell_derivative_holder
    · exact h.v_derivative_holder
  have hB(z:E₂)(hz:z∈closedBall 0 R):
      |u z|≤M0∧‖fderiv ℝ V z‖≤M0∧‖fderiv ℝ E z‖≤M0∧|Tkin z|≤M0:=by
    refine ⟨(hBound z hz).1.trans (le_max_left _ _),?_,?_,(hBound z hz).2.trans hT0⟩
    · cases swap
      · exact (h.v_value_gradient z hz).2.trans hK0
      · exact (h.ell_gradient z hz).trans hK0
    · cases swap
      · exact (h.ell_gradient z hz).trans hK0
      · exact (h.v_value_gradient z hz).2.trans hK0
  have H0:=HC i j u V E Tkin hv.sigma_smooth
    (hv.axial_smooth.of_le (by simp)) (hv.lapse_smooth.of_le (by simp))
    hB hV hE hv.normalX_zero hv.normalY_zero hv.equation
  exact H0.2.2

/-- Actual global reflected scalar caps inherited from G and D.
The pullbacks may range outside the closed rectangle, but each
value folds back to a genuine point of that rectangle. -/
theorem fixedSpin_reflected_sigma_twist_caps {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃M≥0,∃Tcap≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p:OrbitPlane,|S.a p|≤M∧|twistEnergy S T p|≤Tcap:=by
  obtain ⟨M,hM,HM⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨K,hK,HK⟩:=fixedSpin_actual_twist_cap (A:=A) hΛ hJ hδ hδπ
  refine ⟨M,hM,K,hK,?_⟩
  intro S T hS hT hAl hAr p
  obtain ⟨q,hq,he⟩:=reflected_value_in_rectangle S.a_reflected p
  obtain ⟨q',hq',he'⟩:=reflected_value_in_rectangle (actual_twistEnergy_even_reflected S T) p
  refine ⟨by rw [he];exact HM S T hS hT hAl hAr q hq,?_⟩
  rw [he',abs_of_nonneg (by rw [compactness_twist_energy];positivity)]
  exact HK S T hS hT hAl hAr q' hq'

/-- Uniform actual conformal first-jet estimates on the signed
physical corner meridian, with no modulus upper bound. -/
theorem fixedSpin_corner_physical_sigma_C1 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃r>0,r≤1/256∧∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀right north:Bool,
      let u:=S.a∘cornerPhysicalOrbit S right north∘euclideanPlane
      (∀z∈closedBall 0 r,|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ))∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 r):=by
  obtain ⟨r0,hr0,hr8,K,HK⟩:=fixedSpin_corner_physical_axial_C1 (A:=A) hΛ hJ hδ hδπ
  obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
  obtain ⟨M,hM,Tcap,_hTcap,HCaps⟩:=fixedSpin_reflected_sigma_twist_caps (A:=A) hΛ hJ hδ hδπ
  let R:=min r0 (ε/4)
  have hR:0<R:=by dsimp [R];positivity
  have hRr:R≤r0:=min_le_left _ _
  have hRε:R≤ε/4:=min_le_right _ _
  obtain ⟨C,HC⟩:=physicalAxial_signed_sigma_C1 (K:=K) (Tcap:=Tcap) hR hM
  refine ⟨R/32,by positivity,by linarith only [hRr,hr8],C,?_⟩
  intro S T hS hT hAl hAr right north u
  let q:=cornerPhysicalDensityProfile S right north∘euclideanPlane
  let v:=cornerPhysicalVLog S right north∘euclideanPlane
  let TT:=twistEnergy S T∘cornerPhysicalOrbit S right north∘euclideanPlane
  have hspin:actualSpin S=J:=((T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩)).trans hT
  have hRx:2*R<S.μ*Real.pi:=by linarith only [hε,hRε,Hε S hS hspin]
  have hRy:2*R≤1/4:=by linarith only [hRr,hr8]
  have hAx:PhysicalAxialC1Data q v R K:=(HK S T hS hT hAl hAr right north).mono_radius hRr
  have hd:=cornerPhysical_signed_sigma_data S T right north hR hRx hRy
  exact HC true true false q v u TT hAx hd
    (fun z _=>HCaps S T hS hT hAl hAr (cornerPhysicalOrbit S right north (euclideanPlane z)))

/-- Uniform actual conformal first-jet estimates on the signed
normal-first ordinary-axis meridian, with the radius-cap selected
before the fields and centers. -/
theorem fixedSpin_axis_physical_sigma_C1 {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin/2∧r≤1/256∧∃C:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),4*margin≤c→c+4*margin≤S.μ*Real.pi→
      let u:=S.a∘axisPhysicalOrbit S north c∘euclideanPlane
      (∀z∈closedBall 0 r,|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ))∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 r):=by
  obtain ⟨margin,hm,hmcap,R,hR,hRm,hR8,K,HK⟩:=
    fixedSpin_axis_physical_axial_C1 (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨M,hM,Tcap,_hTcap,HCaps⟩:=fixedSpin_reflected_sigma_twist_caps (A:=A) hΛ hJ hδ hδπ
  obtain ⟨C,HC⟩:=physicalAxial_signed_sigma_C1 (K:=K) (Tcap:=Tcap) hR hM
  refine ⟨margin,hm,hmcap,R/32,by positivity,by linarith only [hRm,hR],by linarith only [hR8],C,?_⟩
  intro S T hS hT hAl hAr north c hc hc' u
  let q:=axisPhysicalDensityProfile S north c∘euclideanPlane
  let v:=axisPhysicalVLog S north c∘euclideanPlane
  let TT:=twistEnergy S T∘axisPhysicalOrbit S north c∘euclideanPlane
  have hAx:PhysicalAxialC1Data q v R K:=HK S T hS hT hAl hAr north c hc hc'
  have hd:=axisPhysical_signed_sigma_data S T north c hR
    (show 2*R<c by linarith only [hRm,hm,hc])
    (show c+2*R<S.μ*Real.pi by linarith only [hRm,hm,hc'])
    (show 2*R≤1/4 by linarith only [hR8])
  exact HC true false true q v u TT hAx hd
    (fun z _=>HCaps S T hS hT hAl hAr (axisPhysicalOrbit S north c (euclideanPlane z)))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
