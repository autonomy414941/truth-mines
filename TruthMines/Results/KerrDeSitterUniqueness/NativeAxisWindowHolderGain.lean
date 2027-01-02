/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerWindowHolderGain
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRadialPoissonPromotion
import all TruthMines.Results.KerrDeSitterUniqueness.NativeConcreteFiniteRadialLift
import Mathlib.Tactic

/-! The same actual coupled gain in the normal-first open-axis charts. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff Laplacian
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem axisWindow_H_gain (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {Λ r N a b:ℝ}(hr:0<r)(hr1:r≤1/16)(hN:0≤N)(ha:0<a):
    ∃N'≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),S.Λ=Λ→
      2*r<c→c+2*r<S.μ*Real.pi→
      let q:=normalizedOrbitDensity (axisPhysicalDensityProfile S north c)∘euclideanPlane
      let v:=axisPhysicalVLog S north c∘euclideanPlane
      let z:=axisPhysicalTwistZ S T north c∘euclideanPlane
      let σ:=S.a∘axisPhysicalOrbit S north c∘euclideanPlane
      PhysicalWindowHolderData (m+1) α q v z σ r N a b→
      PhysicalWindowHolderData (m+2) α q v z σ (r/65536) N' a b:=by
  obtain ⟨Cq,hCq,Pq⟩:=exists_localWindow_lift4_promoter m hα hα₁
    (by positivity:0<r/2) (by linarith only [hr1,hr]:r/2≤1/16)
  obtain ⟨Cv,hCv,Pv⟩:=exists_localWindow_lift3_promoter m hα hα₁
    (by positivity:0<r/32) (by linarith only [hr1,hr]:r/32≤1/16)
  obtain ⟨Cz,hCz,Pz⟩:=exists_localWindow_lift61_promoter m hα hα₁
    (by positivity:0<r/512) (by linarith only [hr1,hr]:r/512≤1/16)
  obtain ⟨Cs,hCs,Ps⟩:=exists_localWindow_planar_promoter m hα hα₁ (by positivity:0<r/8192)
  obtain ⟨N',hN',H⟩:=physicalWindow_H_gain m hα hα₁.le hr hr1 hN ha hCq hCv hCz hCs
    true 0 none (some 0)
  refine ⟨N',hN',?_⟩
  intro S T north c hΛ hc hc' q v z σ D
  let qo:=normalizedOrbitDensity (axisPhysicalDensityProfile S north c)
  let vo:=axisPhysicalVLog S north c
  let zo:=axisPhysicalTwistZ S T north c
  let Q:=axisPhysicalDensityPotential S north c
  let TT:=twistEnergy S T∘axisPhysicalOrbit S north c
  have qs:=normalizedOrbitDensity_smooth (axisPhysicalDensityProfile_smooth S north c)
  have qe:∀x y,qo (-x,y)=qo (x,y):=normalizedOrbitDensity_evenX (axisPhysicalDensityProfile_even S north c)
  have vs:=axisPhysicalVLog_smooth S north c
  have ve:=axisPhysicalVLog_even S north c
  have zs:=axisPhysicalTwistZ_smooth S T north c
  have ze:=axisPhysicalTwistZ_even S T north c
  have Qe:∀x y,Q (-x,y)=Q (x,y):=axisPhysicalDensityPotential_even S north c
  have hQ:Q∘euclideanPlane=unitWindowPotential Λ σ:=by
    funext x
    change 2*S.Λ*Real.exp (2*S.a (axisPhysicalOrbit S north c (euclideanPlane x)))=
      2*Λ*Real.exp (2*S.a (axisPhysicalOrbit S north c (euclideanPlane x)))
    rw [hΛ]
  have hT:EqOn (TT∘euclideanPlane) (unitWindowKineticSource true 0 v z) (closedBall 0 r):=by
    intro x hx
    exact (axisWindow_kinetic_source_eq S T north c hr (by linarith only [hc,hr])
      (by linarith only [hc',hr]) (by linarith only [hr1]) hx).symm
  obtain ⟨g,h,gs,ge,gf,hs,he,hf,Fve,Fze,EV,EZ⟩:=axisWindow_axial_fourth_sources S T north c
    (by linarith only [hr,hc]) (by linarith only [hr,hc'])
  obtain ⟨hLc,hLf,ES⟩:=axisWindow_conformal_source S T north c hr hc hc'
    (by linarith only [hr1]) g h gs.continuous hs.continuous gf hf
  let Hlam:=fun x:E₂=>g (euclideanPlane x)/q x-h (euclideanPlane x)
  have hnq:WindowNormalQuotientOn (some 0) q (g∘euclideanPlane) r:=
    packedNormalQuotientOn_of_factor 0 qs gs.continuous (by simpa using gf) r
  have hnv:WindowNormalQuotientOn (some 0) v (h∘euclideanPlane) r:=
    packedNormalQuotientOn_of_factor 0 vs hs.continuous (by simpa using hf) r
  have hnY:WindowNormalQuotientOn (some 0) (fun x=>Real.log (q x)-v x) Hlam r:=⟨hLc,hLf⟩
  apply H q v z σ (g∘euclideanPlane) (h∘euclideanPlane) (fun _=>0) Hlam D hnq hnv rfl hnY
  constructor
  · let f:=fun p=> -(Q p)*qo p
    have fe:∀x y,f (-x,y)=f (x,y):=fun x y=>by simp only [f,Qe x y,qe x y]
    apply Pq qo f _ (singleEven_window qe _) (singleEven_window fe _)
    · intro x _
      change -(Q∘euclideanPlane) x*q x= -(unitWindowPotential Λ σ x)*q x
      rw [hQ]
    · exact (lift4_smooth qs qe).of_le (by simp)
    · intro x _
      exact axisPhysical_normalizedDensity_lift4_equation S T north c x
  · apply Pv vo (windowOrbitAxialSource qo vo Q TT g) _ (singleEven_window ve _) (singleEven_window Fve _)
    · intro x hx
      rw [windowOrbitAxialSource_packed qs vs]
      have ht:=hT (closedBall_subset_closedBall (by linarith only [hr]) hx)
      have hQx:=congrFun hQ x
      simp only [unitWindowRegularLogSource,Function.comp_apply] at ht hQx ⊢
      rw [←hQx,←ht]
      rfl
    · exact (lift3_smooth vs ve).of_le (by simp)
    · intro x hx
      have hn:‖x‖<r/32/2:=by simpa only [mem_ball,dist_zero_right] using hx
      have hp:=projection_norm_le radialSplit lift3_block_contraction x
      have hpa:(radialPoint x).1≤‖x‖:=hp.1
      have hpb:|(radialPoint x).2|≤‖x‖:=hp.2
      refine EV x (hpa.trans (by linarith only [hn,hr1])) ⟨?_,?_⟩
      · linarith only [(abs_le.mp hpb).1,hn,hc,hr]
      · linarith only [(abs_le.mp hpb).2,hn,hc',hr]
  · apply Pz zo (regularFourthTwistSource qo vo zo g h) _ (singleEven_window ze _) (singleEven_window Fze _)
    · intro x _
      exact congrFun (windowOrbitFourthSource_packed qs vs zs) x
    · exact (lift61_smooth zs ze).of_le (by simp)
    · intro x hx
      have hn:‖x‖<r/512/2:=by simpa only [mem_ball,dist_zero_right] using hx
      have hp:=projection_norm_le radialSplit61 lift61_block_contraction x
      have hpa:(radialPoint61 x).1≤‖x‖:=hp.1
      have hpb:|(radialPoint61 x).2|≤‖x‖:=hp.2
      refine EZ x (hpa.trans (by linarith only [hn,hr1])) ⟨?_,?_⟩
      · linarith only [(abs_le.mp hpb).1,hn,hc,hr]
      · linarith only [(abs_le.mp hpb).2,hn,hc',hr]
  · apply Ps σ _
    · exact (axisPhysical_signed_sigma_data S T north c hr hc hc'
        (by linarith only [hr1])).sigma_smooth.of_le (by simp)
    · intro x hx
      have hxR:=ball_subset_ball (show r/8192/2≤r by linarith only [hr]) hx
      have ht:=hT (ball_subset_closedBall hxR)
      rw [ES x hxR]
      change unitWindowConformalSource v (fun x=>Real.log (q x)-v x) (TT∘euclideanPlane)
        Hlam (fun _=>0) x = _
      simp only [unitWindowConformalSource]
      rw [ht]
      ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
