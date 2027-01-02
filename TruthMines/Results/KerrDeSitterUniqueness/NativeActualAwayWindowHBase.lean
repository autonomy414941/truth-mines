/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowHolderData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAwayTwistC1Holder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualFarSigmaMarginCap
import Mathlib.Tactic

/-! Actual initial H package on the two nonsingular angular chart
types. Recenter the true H1 normalized density at the same physical
center, while the axial logarithm uses its unchanged H2 sine cutoff
and the twist is the original raw Y. Independent cap-aware margins
are combined by maximum and the radii by minimum; all constants
therefore precede the fields. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Recenter only the normalized density, without changing its
normalization value. This is the actual translation of the H1 field,
not a new positive representative or a different density gauge. -/
private theorem recenteredDensity_windowC1 {p:E₂→ℝ}{c:E₂}{r R K:ℝ}{C L H:ℝ≥0}
    (hR:0<R)(hr:3*R/2≤r)(hR1:R≤1/16)(hC:C≤H)
    (hp:NormalizedDensityC1DataAt (densityNormalizedAt p c) c r K C L (15/16)):
    let q:=densityNormalizedAt (fun z=>p (z+c)) 0
    (∀z∈closedBall (0:E₂) R,K⁻¹≤q z∧q z≤K)∧
    SixNormalTwistC1Data q (3*R/2) H:=by
  intro q
  let f:=densityNormalizedAt p c
  have hq:q=fun z=>f (z+c):=by
    funext z
    simp [q,f,densityNormalizedAt]
  have hm(z:E₂)(hz:z∈closedBall 0 r):z+c∈closedBall c r:=by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right]
    exact mem_closedBall_zero_iff.mp hz
  have hD(z:E₂):fderiv ℝ q z=fderiv ℝ f (z+c):=by
    rw [hq,fderiv_comp_add_right]
  have hb(z:E₂)(hz:z∈closedBall 0 r):|q z|≤C∧‖fderiv ℝ q z‖≤C:=by
    rw [hq]
    change |f (z+c)|≤C∧‖fderiv ℝ (fun x=>f (x+c)) z‖≤C
    rw [fderiv_comp_add_right]
    exact hp.value_gradient _ (hm z hz)
  have hH:HolderOnWith C (15/16:ℝ≥0) (fderiv ℝ q) (closedBall 0 r):=by
    intro x hx y hy
    rw [hD,hD]
    simpa only [edist_add_right] using hp.derivative_holder (x+c) (hm x hx) (y+c) (hm y hy)
  have hsmall:R≤r:=by linarith
  refine ⟨fun z hz=>?_,physicalWindow_C1_data_restrict hr
    (by linarith) hC (by rw [←NNReal.coe_le_coe];norm_num) hb hH⟩
  rw [hq]
  exact hp.positive_range _ (hm z (closedBall_subset_closedBall hsmall hz))

/-- On each admitted horizon angular chart there are actual uniform
bounded Hölder first-order representatives of q-normalized, the H2
log-V, raw twist Y, and the conformal field. The cutoff radius r
remains available for the true subsequent PDE germ. -/
theorem fixedSpin_horizon_physical_H_base {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧∃R>0,R≤margin/2∧R≤1/16∧2*R<r∧
      ∃N≥0,∀(S:Space)(T:GlobalTwist S),
        S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀(right:Bool)(d:ℝ),4*margin≤d→d+4*margin≤Real.pi→
        let q:=densityNormalizedAt (horizonTranslatedDensity S right d∘euclideanPlane) 0
        let v:=horizonTranslatedVLog S right d r∘euclideanPlane
        let z:=T.Y∘horizonTranslatedOrbit S right d∘euclideanPlane
        let σ:=S.a∘horizonTranslatedOrbit S right d∘euclideanPlane
        let K:=euclideanNewtonHarnackConstant 2
        PhysicalWindowHolderData 1 (1/3) q v z σ R N K⁻¹ K:=by
  obtain ⟨mq,hmq,hmqc,Rq,hRq,hRqm,_hRq1,Cq,Lq,Hq⟩:=
    fixedSpin_horizon_physical_density_C1_p96_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨mv,hmv,hmvc,r,hr,hrm,_hr1,s,hs,hsr,Cv,Cz,_Cw,Hv⟩:=
    fixedSpin_horizon_physical_twist_C1_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨ms,hms,hmsc,rs,hrs,_hrsm,_hrs1,Cs,Hs⟩:=
    fixedSpin_horizon_physical_sigma_C1_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  let margin:=max mq (max mv ms)
  have hmq':mq≤margin:=le_max_left _ _
  have hmv':mv≤margin:=(le_max_left _ _).trans (le_max_right _ _)
  have hms':ms≤margin:=(le_max_right _ _).trans (le_max_right _ _)
  have hm:0<margin:=hmq.trans_le hmq'
  have hmc:margin≤Rcap:=max_le hmqc (max_le hmvc hmsc)
  let R:=min (Rq/128) (min (s/128) (min (rs/2) (1/16)))
  have hR:0<R:=by dsimp [R];positivity
  have hRqR:R≤Rq/128:=min_le_left _ _
  have hRvR:R≤s/128:=(min_le_right _ _).trans (min_le_left _ _)
  have hRsR:R≤rs/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR1:R≤1/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let H:=max Cq (max Cv (max Cz Cs))
  have hCq:Cq≤H:=le_max_left _ _
  have hCv:Cv≤H:=(le_max_left _ _).trans (le_max_right _ _)
  have hCz:Cz≤H:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCs:Cs≤H:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨N,hN,HN⟩:=physicalWindowHolderData_of_C1 hR H
  refine ⟨margin,hm,hmc,r,hr,hrm.trans hmv',R,hR,by linarith only [hRqR,hRqm,hmq',hm],
    hR1,by linarith only [hRvR,hsr,hr],N,hN,?_⟩
  intro S T hS hT hAl hAr right d hd hd'
  have hdq:4*mq≤d:=by linarith only [hd,hmq']
  have hdq':d+4*mq≤Real.pi:=by linarith only [hd',hmq']
  have hdv:4*mv≤d:=by linarith only [hd,hmv']
  have hdv':d+4*mv≤Real.pi:=by linarith only [hd',hmv']
  have hds:4*ms≤d:=by linarith only [hd,hms']
  have hds':d+4*ms≤Real.pi:=by linarith only [hd',hms']
  let p:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
  let c:=microscopicEuclidean (0,d)
  let q:=densityNormalizedAt (horizonTranslatedDensity S right d∘euclideanPlane) 0
  let v:=horizonTranslatedVLog S right d r∘euclideanPlane
  let z:=T.Y∘horizonTranslatedOrbit S right d∘euclideanPlane
  let σ:=S.a∘horizonTranslatedOrbit S right d∘euclideanPlane
  obtain ⟨_,_,_,_,hp⟩:=Hq S T hS hT hAl hAr right d hdq hdq'
  have hp':NormalizedDensityC1DataAt (densityNormalizedAt p c) c (Rq/32)
      (euclideanNewtonHarnackConstant 2) Cq Lq (15/16):=hp
  have hrec:horizonTranslatedDensity S right d∘euclideanPlane=fun x=>p (x+c):=by
    funext x
    simp [horizonTranslatedDensity,p,c,euclideanPlane_apply,PiLp.add_apply]
    congr 2
    · change x 0=x 0+0;ring
    · change d+x 1=x 1+d;ring
  have hQ:=recenteredDensity_windowC1 hR (by linarith only [hRqR,hRq]) hR1 hCq hp'
  rw [←hrec] at hQ
  obtain ⟨hv,_,hz,_⟩:=Hv S T hS hT hAl hAr right d hdv hdv'
  have hv':SixNormalTwistC1Data v (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRvR,hs]) (by linarith only [hR1])
      hCv (by rw [←NNReal.coe_le_coe];norm_num) hv.v_value_gradient hv.v_derivative_holder
  have hz':SixNormalTwistC1Data z (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRvR,hs]) (by linarith only [hR1])
      hCz le_rfl hz.value_gradient hz.derivative_holder
  obtain ⟨hs0,hs1⟩:=Hs S T hS hT hAl hAr right d hds hds'
  have hs':SixNormalTwistC1Data σ (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRsR,hrs]) (by linarith only [hR1])
      hCs le_rfl hs0 hs1
  have qs:ContDiff ℝ ∞ q:=((horizonTranslatedDensity_smooth S right d).comp euclideanPlane.contDiff).div_const _
  have vs:ContDiff ℝ ∞ v:=(horizonTranslatedVLog_smooth S right hr
    (by linarith only [hrm,hmv,hdv]) (by linarith only [hrm,hmv,hdv'])).comp euclideanPlane.contDiff
  have zs:ContDiff ℝ ∞ z:=T.smooth.comp ((horizonTranslatedOrbit_smooth S right d).comp euclideanPlane.contDiff)
  have ss:ContDiff ℝ ∞ σ:=S.a_smooth.comp ((horizonTranslatedOrbit_smooth S right d).comp euclideanPlane.contDiff)
  exact HN q v z σ _ _ qs vs zs ss hQ.1 hQ.2 hv' hz' hs'

/-- The corresponding true interior package in the original
normal-first coordinates, with the original angular and longitudinal
margin conditions. The Harnack interval is the actual common H1
interval selected before the spaces. -/
theorem fixedSpin_interior_physical_H_base {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧r≤δ/8∧∃R>0,R≤margin/2∧R≤δ/8∧R≤1/16∧2*R<r∧
      ∃K≥1,∃N≥0,∀(S:Space)(T:GlobalTwist S),
        S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
        let Aorb:=interiorAxialChart S c
        let q:=densityNormalizedAt (interiorAxialDensity S c) 0
        let v:=interiorAxialVLog S c r
        let z:=T.Y∘Aorb
        let σ:=S.a∘Aorb
        PhysicalWindowHolderData 1 (1/3) q v z σ R N K⁻¹ K:=by
  obtain ⟨mq,hmq,hmqc,Rq,hRq,hRqm,_hRqδ,_hRq1,K,hK,Cq,Lq,Hq⟩:=
    fixedSpin_interior_physical_density_C1_p96_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨mv,hmv,hmvc,r,hr,hrm,hrδ,_hr1,s,hs,hsr,Cv,Cz,_Cw,Hv⟩:=
    fixedSpin_interior_physical_twist_C1_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨ms,hms,hmsc,rs,hrs,_hrsm,_hrsδ,_hrs1,Cs,Hs⟩:=
    fixedSpin_interior_physical_sigma_C1_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  let margin:=max mq (max mv ms)
  have hmq':mq≤margin:=le_max_left _ _
  have hmv':mv≤margin:=(le_max_left _ _).trans (le_max_right _ _)
  have hms':ms≤margin:=(le_max_right _ _).trans (le_max_right _ _)
  have hm:0<margin:=hmq.trans_le hmq'
  have hmc:margin≤Rcap:=max_le hmqc (max_le hmvc hmsc)
  let R:=min (Rq/128) (min (s/128) (min (rs/2) (1/16)))
  have hR:0<R:=by dsimp [R];positivity
  have hRqR:R≤Rq/128:=min_le_left _ _
  have hRvR:R≤s/128:=(min_le_right _ _).trans (min_le_left _ _)
  have hRsR:R≤rs/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR1:R≤1/16:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let H:=max Cq (max Cv (max Cz Cs))
  have hCq:Cq≤H:=le_max_left _ _
  have hCv:Cv≤H:=(le_max_left _ _).trans (le_max_right _ _)
  have hCz:Cz≤H:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCs:Cs≤H:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨N,hN,HN⟩:=physicalWindowHolderData_of_C1 hR H
  refine ⟨margin,hm,hmc,r,hr,hrm.trans hmv',hrδ,R,hR,by linarith only [hRqR,hRqm,hmq',hm],
    by linarith only [hRvR,hsr,hrδ,hr],hR1,by linarith only [hRvR,hsr,hr],K,hK,N,hN,?_⟩
  intro S T hS hT hAl hAr c hc hc1 hc2 Aorb q v z σ
  have hcq:2*mq≤c 1:=by linarith only [hc1,hmq']
  have hcq':c 1+2*mq≤S.μ*Real.pi:=by linarith only [hc2,hmq']
  have hcv:2*mv≤c 1:=by linarith only [hc1,hmv']
  have hcv':c 1+2*mv≤S.μ*Real.pi:=by linarith only [hc2,hmv']
  have hcs:2*ms≤c 1:=by linarith only [hc1,hms']
  have hcs':c 1+2*ms≤S.μ*Real.pi:=by linarith only [hc2,hms']
  obtain ⟨_,_,_,_,hp⟩:=Hq S T hS hT hAl hAr c hc hcq hcq'
  have hQ:=recenteredDensity_windowC1 hR (by linarith only [hRqR,hRq]) hR1 hCq hp
  obtain ⟨hv,hz,_⟩:=Hv S T hS hT hAl hAr c hc hcv hcv'
  have hv':SixNormalTwistC1Data v (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRvR,hs]) (by linarith only [hR1])
      hCv (by rw [←NNReal.coe_le_coe];norm_num) hv.v_value_gradient hv.v_derivative_holder
  have hz':SixNormalTwistC1Data z (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRvR,hs]) (by linarith only [hR1])
      hCz le_rfl hz.value_gradient hz.derivative_holder
  obtain ⟨hs0,hs1⟩:=Hs S T hS hT hAl hAr c hc hcs hcs'
  have hs':SixNormalTwistC1Data σ (3*R/2) H:=
    physicalWindow_C1_data_restrict (by linarith only [hRsR,hrs]) (by linarith only [hR1])
      hCs le_rfl hs0 hs1
  have qs:ContDiff ℝ ∞ q:=((nativeOpenAxisNormalDensity_smooth S true 0).comp
    (contDiff_id.add contDiff_const)).div_const _
  have vs:ContDiff ℝ ∞ v:=interiorAxialVLog_smooth S c hr
    (by linarith only [hr,hrδ,hδ,hc.1]) (by linarith only [hr,hrδ,hδ,hc.2])
  have hA:ContDiff ℝ ∞ Aorb:=(nativeOpenAxisNormalChart_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have zs:ContDiff ℝ ∞ z:=T.smooth.comp hA
  have ss:ContDiff ℝ ∞ σ:=S.a_smooth.comp hA
  exact HN q v z σ _ _ qs vs zs ss hQ.1 hQ.2 hv' hz' hs'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
