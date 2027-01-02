/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualInteriorSigmaC1

/-! The exact cap-aware horizon and interior versions of the
actual conformal first-jet estimate. Only the selectable H2
chart margin changes; the scalar source, true cutoff germs and
actual reflected value caps remain identical. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The actual horizon estimate with a freely prescribed upper
bound on the selected angular margin. -/
theorem fixedSpin_horizon_physical_sigma_C1_with_margin_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧r≤1/1024∧∃C:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(right:Bool)(d:ℝ),4*margin≤d→d+4*margin≤Real.pi→
      let u:=S.a∘horizonTranslatedOrbit S right d∘euclideanPlane
      (∀z∈closedBall 0 r,|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ))∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 r):=by
  obtain ⟨margin,hm,hmc,r0,hr0,hrm,hr1,K,HK⟩:=
    fixedSpin_horizon_physical_axial_C1_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
  obtain ⟨M,hM,Tcap,_hTcap,HCaps⟩:=fixedSpin_reflected_sigma_twist_caps (A:=A) hΛ hJ hδ hδπ
  let R:=min (r0/32) (ε/4)
  have hR:0<R:=by dsimp [R];positivity
  have hRr:R≤r0/32:=min_le_left _ _
  have hRε:R≤ε/4:=min_le_right _ _
  obtain ⟨C,HC⟩:=physicalAxial_signed_sigma_C1 (K:=K) (Tcap:=Tcap) hR hM
  refine ⟨margin,hm,hmc,R/32,by positivity,by linarith only [hRr,hrm,hr0],
    by linarith only [hRr,hr1],C,?_⟩
  intro S T hS hT hAl hAr right d hd hd' u
  let q:=horizonTranslatedDensity S right d∘euclideanPlane
  let v:=horizonTranslatedVLog S right d r0∘euclideanPlane
  let TT:=twistEnergy S T∘horizonTranslatedOrbit S right d∘euclideanPlane
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hRx:2*R<S.μ*Real.pi:=by linarith only [hε,hRε,Hε S hS hspin]
  have hAx:PhysicalAxialC1Data q v R K:=(HK S T hS hT hAl hAr right d hd hd').mono_radius hRr
  have hData:=horizonPhysical_signed_sigma_data S T right hR hr0 hRx
    (show 2*R≤r0 by linarith only [hRr,hr0])
    (show r0<d by linarith only [hm,hrm,hd])
    (show d+r0<Real.pi by linarith only [hm,hrm,hd'])
  exact HC true false false q v u TT hAx hData
    (fun z _=>HCaps S T hS hT hAl hAr (horizonTranslatedOrbit S right d (euclideanPlane z)))

/-- The actual interior estimate with a freely prescribed upper
bound on the selected longitudinal margin. -/
theorem fixedSpin_interior_physical_sigma_C1_with_margin_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧r≤δ/8∧r≤1/1024∧∃C:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
      let u:=S.a∘interiorAxialChart S c
      (∀z∈closedBall 0 r,|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ))∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 r):=by
  obtain ⟨margin,hm,hmc,r0,hr0,hrm,hrδ,hr1,K,HK⟩:=
    fixedSpin_interior_physical_axial_C1_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨M,hM,Tcap,_hTcap,HCaps⟩:=fixedSpin_reflected_sigma_twist_caps (A:=A) hΛ hJ hδ hδπ
  let R:=r0/32
  have hR:0<R:=by dsimp [R];positivity
  obtain ⟨C,HC⟩:=physicalAxial_signed_sigma_C1 (K:=K) (Tcap:=Tcap) hR hM
  refine ⟨margin,hm,hmc,R/32,by positivity,by dsimp [R];linarith only [hr0,hrm],
    by dsimp [R];linarith only [hr0,hrδ],by dsimp [R];linarith only [hr1],C,?_⟩
  intro S T hS hT hAl hAr c hc hc1 hc2 u
  let q:=interiorAxialDensity S c
  let v:=interiorAxialVLog S c r0
  let TT:=twistEnergy S T∘interiorAxialChart S c
  have hAx:PhysicalAxialC1Data q v R K:=HK S T hS hT hAl hAr c hc hc1 hc2
  have hData:=interiorAxial_signed_sigma_data S T c hr0 hR
    (show 2*R≤r0 by dsimp [R];linarith only [hr0])
    (show 2*R<c 1 by dsimp [R];linarith only [hr0,hrm,hm,hc1])
    (show c 1+2*R<S.μ*Real.pi by dsimp [R];linarith only [hr0,hrm,hm,hc2])
    (show 2*R<c 0 by dsimp [R];linarith only [hrδ,hδ,hc.1])
    (show c 0+2*R<Real.pi by dsimp [R];linarith only [hrδ,hδ,hc.2])
  exact HC false false true q v u TT hAx hData
    (fun z _=>HCaps S T hS hT hAl hAr (interiorAxialChart S c z))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
