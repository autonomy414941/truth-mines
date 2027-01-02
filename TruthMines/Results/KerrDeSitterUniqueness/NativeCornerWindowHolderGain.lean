/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeWindowPoissonPromoters
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearWindowConformalSources
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRadialPoissonPromotion
import all TruthMines.Results.KerrDeSitterUniqueness.NativeConcreteFiniteRadialLift
import Mathlib.Tactic

/-! The actual corner equations discharge every field promoter in
the coupled gain. Constants precede the space, twist and corner. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff Laplacian
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem DoublyEven.window {p:OrbitPlane→ℝ}(h:DoublyEven p)(r:ℝ):UnitWindowDoubleEvenOn p r:=
  ⟨fun d s _ _=>h.1 d s,fun d s _ _=>h.2 d s⟩

theorem singleEven_window {p:OrbitPlane→ℝ}(h:∀d s,p (-d,s)=p (d,s))(r:ℝ):
    UnitWindowSingleEvenOn p 0 r:=fun d s _ _=>h d s

theorem packedNormalQuotientOn_of_factor (i:Fin 2){p g:OrbitPlane→ℝ}
    (ps:ContDiff ℝ ∞ p)(gs:Continuous g)
    (hf:∀x,orbD i p x=(if i=0 then x.1 else x.2)*g x)(r:ℝ):
    WindowNormalQuotientOn (some i) (p∘euclideanPlane) (g∘euclideanPlane) r:=by
  refine ⟨(gs.comp euclideanPlane.continuous).continuousOn,?_⟩
  intro x _
  rw [plane_partial (ps.differentiable (by simp) _) i,hf]
  fin_cases i <;> rfl

theorem cornerWindow_H_gain (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {Λ r N a b:ℝ}(hr:0<r)(hr1:r≤1/16)(hN:0≤N)(ha:0<a):
    ∃N'≥0,∀(S:Space)(T:GlobalTwist S)(right north:Bool),S.Λ=Λ→2*r<S.μ*Real.pi→
      let q:=normalizedOrbitDensity (cornerPhysicalDensityProfile S right north)∘euclideanPlane
      let v:=cornerPhysicalVLog S right north∘euclideanPlane
      let z:=cornerPhysicalTwistZ S T right north∘euclideanPlane
      let σ:=S.a∘cornerPhysicalOrbit S right north∘euclideanPlane
      PhysicalWindowHolderData (m+1) α q v z σ r N a b→
      PhysicalWindowHolderData (m+2) α q v z σ (r/65536) N' a b:=by
  obtain ⟨Cq,hCq,Pq⟩:=exists_localWindow_lift6_promoter m hα hα₁
    (by positivity:0<r/2) (by linarith only [hr1,hr]:r/2≤1/16)
  obtain ⟨Cv,hCv,Pv⟩:=exists_localWindow_lift22_promoter m hα hα₁
    (by positivity:0<r/32) (by linarith only [hr1,hr]:r/32≤1/16)
  obtain ⟨Cz,hCz,Pz⟩:=exists_localWindow_lift26_promoter m hα hα₁
    (by positivity:0<r/512) (by linarith only [hr1,hr]:r/512≤1/16)
  obtain ⟨Cs,hCs,Ps⟩:=exists_localWindow_planar_promoter m hα hα₁ (by positivity:0<r/8192)
  obtain ⟨N',hN',H⟩:=physicalWindow_H_gain m hα hα₁.le hr hr1 hN ha hCq hCv hCz hCs
    true 1 (some 0) (some 1)
  refine ⟨N',hN',?_⟩
  intro S T right north hΛ hL q v z σ D
  let qo:=normalizedOrbitDensity (cornerPhysicalDensityProfile S right north)
  let vo:=cornerPhysicalVLog S right north
  let zo:=cornerPhysicalTwistZ S T right north
  let Q:=cornerPhysicalDensityPotential S right north
  let TT:=twistEnergy S T∘cornerPhysicalOrbit S right north
  have qs:=normalizedOrbitDensity_smooth (cornerPhysicalDensityProfile_smooth S right north)
  have qr:=cornerPhysicalDensityProfile_even S right north
  have qe:DoublyEven qo:=⟨normalizedOrbitDensity_evenX qr.1,normalizedOrbitDensity_evenY qr.2⟩
  have vs:=cornerPhysicalVLog_smooth S right north
  have ve:=cornerPhysicalVLog_even S right north
  have zs:=cornerPhysicalTwistZ_smooth S T right north
  have ze:=cornerPhysicalTwistZ_even S T right north
  have Qe:DoublyEven Q:=cornerPhysicalDensityPotential_even S right north
  have hQ:Q∘euclideanPlane=unitWindowPotential Λ σ:=by
    funext x
    change 2*S.Λ*Real.exp (2*S.a (cornerPhysicalOrbit S right north (euclideanPlane x)))=
      2*Λ*Real.exp (2*S.a (cornerPhysicalOrbit S right north (euclideanPlane x)))
    rw [hΛ]
  have hT:EqOn (TT∘euclideanPlane) (unitWindowKineticSource true 1 v z) (closedBall 0 r):=by
    intro x hx
    exact (cornerWindow_kinetic_source_eq S T right north hr (by linarith only [hL,hr])
      (by linarith only [hr1]) hx).symm
  obtain ⟨g,h,gs,ge,gf,hs,he,hf,Fve,Fze,EV,EZ⟩:=cornerWindow_axial_fourth_sources S T right north
  obtain ⟨gx,gxs,gxe,gxf,hLc,hLf,ES⟩:=cornerWindow_conformal_source S T right north hr hL
    (by linarith only [hr1]) g h gs.continuous hs.continuous gf hf
  let Hlam:=fun x:E₂=>g (euclideanPlane x)/q x-h (euclideanPlane x)
  have hnq:WindowNormalQuotientOn (some 1) q (g∘euclideanPlane) r:=
    packedNormalQuotientOn_of_factor 1 qs gs.continuous (by simpa using gf) r
  have hnv:WindowNormalQuotientOn (some 1) v (h∘euclideanPlane) r:=
    packedNormalQuotientOn_of_factor 1 vs hs.continuous (by simpa using hf) r
  have hnX:WindowNormalQuotientOn (some 0) v (gx∘euclideanPlane) r:=
    ⟨(gxs.continuous.comp euclideanPlane.continuous).continuousOn,gxf⟩
  have hnY:WindowNormalQuotientOn (some 1) (fun x=>Real.log (q x)-v x) Hlam r:=⟨hLc,hLf⟩
  apply H q v z σ (g∘euclideanPlane) (h∘euclideanPlane) (gx∘euclideanPlane) Hlam D hnq hnv hnX hnY
  constructor
  · let f:=fun p=> -(Q p)*qo p
    have fe:DoublyEven f:=⟨fun x y=>by simp only [f,Qe.1 x y,qe.1 x y],
      fun x y=>by simp only [f,Qe.2 x y,qe.2 x y]⟩
    apply Pq qo f _ (qe.window _) (fe.window _)
    · intro x _
      change -(Q∘euclideanPlane) x*q x= -(unitWindowPotential Λ σ x)*q x
      rw [hQ]
    · exact (lift6_smooth qs qe).of_le (by simp)
    · intro x hx
      have hn:‖x‖<r/2/2:=by simpa only [mem_ball,dist_zero_right] using hx
      have hp:=projection_norm_le (radialProj6Left.prod radialProj6Right) lift6_block_contraction x
      have hdom:x∈cornerPhysicalDensityDomain6 S:=
        ⟨lt_of_le_of_lt hp.1 (by linarith only [hn,hr,hL]),
          lt_of_le_of_lt hp.2 (by linarith only [hn,hr1,Real.pi_gt_three])⟩
      exact cornerPhysical_normalizedDensity_lift6_equation S T right north hdom
  · apply Pv vo (windowOrbitAxialSource qo vo Q TT g) _ (ve.window _) (Fve.window _)
    · intro x hx
      rw [windowOrbitAxialSource_packed qs vs]
      have ht:=hT (closedBall_subset_closedBall (by linarith only [hr]) hx)
      have hQx:=congrFun hQ x
      simp only [unitWindowRegularLogSource,Function.comp_apply] at ht hQx ⊢
      rw [←hQx,←ht]
      rfl
    · exact (lift22_smooth vs ve).of_le (by simp)
    · intro x hx
      have hn:‖x‖<r/32/2:=by simpa only [mem_ball,dist_zero_right] using hx
      have hp:=projection_norm_le (radialProj22Left.prod radialProj22Right) lift22_block_contraction x
      exact EV x (lt_of_le_of_lt hp.1 (by linarith only [hn,hL,hr]))
        (hp.2.trans (by linarith only [hn,hr1]))
  · apply Pz zo (regularFourthTwistSource qo vo zo g h) _ (ze.window _) (Fze.window _)
    · intro x _
      exact congrFun (windowOrbitFourthSource_packed qs vs zs) x
    · exact (lift26_smooth zs ze).of_le (by simp)
    · intro x hx
      have hn:‖x‖<r/512/2:=by simpa only [mem_ball,dist_zero_right] using hx
      have hp:=projection_norm_le (radialProj26Left.prod radialProj26Right) lift26_block_contraction x
      exact EZ x (lt_of_le_of_lt hp.1 (by linarith only [hn,hL,hr]))
        (hp.2.trans (by linarith only [hn,hr1]))
  · apply Ps σ _
    · exact (cornerPhysical_signed_sigma_data S T right north hr hL
        (by linarith only [hr1])).sigma_smooth.of_le (by simp)
    · intro x hx
      have hxR:=ball_subset_ball (show r/8192/2≤r by linarith only [hr]) hx
      have ht:=hT (ball_subset_closedBall hxR)
      rw [ES x hxR]
      change unitWindowConformalSource v (fun x=>Real.log (q x)-v x) (TT∘euclideanPlane)
        (gx∘euclideanPlane) Hlam x = _
      simp only [unitWindowConformalSource]
      rw [ht]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
