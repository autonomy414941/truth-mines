/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerWindowAxialFourthSources
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNearWindowDifferentialSourceAlgebra
import Mathlib.Tactic

/-! Actual ordinary-axis equations in the normal-first signed
coordinates, with the same unique genuine normal quotients. -/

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
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem axisWindow_axial_fourth_sources (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    (hc:0<c)(hc':c<S.μ*Real.pi):
    let q:=normalizedOrbitDensity (axisPhysicalDensityProfile S north c)
    let v:=axisPhysicalVLog S north c
    let z:=axisPhysicalTwistZ S T north c
    let Q:=axisPhysicalDensityPotential S north c
    let TT:=twistEnergy S T∘axisPhysicalOrbit S north c
    ∃g h:OrbitPlane→ℝ,
      ContDiff ℝ ∞ g∧(∀x y,g (-x,y)=g (x,y))∧(∀p,orbD 0 q p=p.1*g p)∧
      ContDiff ℝ ∞ h∧(∀x y,h (-x,y)=h (x,y))∧(∀p,orbD 0 v p=p.1*h p)∧
      (∀x y,windowOrbitAxialSource q v Q TT g (-x,y)=windowOrbitAxialSource q v Q TT g (x,y))∧
      (∀x y,regularFourthTwistSource q v z g h (-x,y)=regularFourthTwistSource q v z g h (x,y))∧
      (∀x:E₃,(radialPoint x).1≤1/4→(radialPoint x).2∈Ioo (-c) (S.μ*Real.pi-c)→
        Δ (lift3 v) x=lift3 (windowOrbitAxialSource q v Q TT g) x)∧
      (∀x:Euclidean 7,(radialPoint61 x).1≤1/4→(radialPoint61 x).2∈Ioo (-c) (S.μ*Real.pi-c)→
        Δ (lift61 z) x=lift61 (regularFourthTwistSource q v z g h) x):=by
  let q:=axisPhysicalDensityProfile S north c
  let v:=axisPhysicalVLog S north c
  let z:=axisPhysicalTwistZ S T north c
  let Q:=axisPhysicalDensityPotential S north c
  let TT:=twistEnergy S T∘axisPhysicalOrbit S north c
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have vs:=axisPhysicalVLog_smooth S north c
  have ve:=axisPhysicalVLog_even S north c
  have zs:=axisPhysicalTwistZ_smooth S T north c
  have ze:=axisPhysicalTwistZ_even S T north c
  have Qe:=axisPhysicalDensityPotential_even S north c
  have Te:=axisPhysicalTwistEnergy_even S T north c
  have hq0:0<q (0,0):=axisPhysicalDensityProfile_pos S north c
    ⟨le_rfl,Real.pi_pos⟩ (by simpa using hc) (by simpa using hc')
  obtain ⟨g,h,gs,ge,hg,hs,he,hh,hEqZ⟩:=axisPhysical_fourthTwist_lift61 S T north c
  obtain ⟨g',g's,_g'e,hg',hEqV⟩:=axisPhysical_axialProduct_lift3 S T north c
  have hG:g'=g:=orbitNormalQuotient_unique 0 g's.continuous gs.continuous
    (by simpa using hg') (by simpa using hg)
  rw [hG] at hEqV
  let l:=q (0,0)
  let G:=fun p=>g p/l
  have qNs:=normalizedOrbitDensity_smooth qs
  have qNe:=normalizedOrbitDensity_evenX qe
  have Ge:∀x y,G (-x,y)=G (x,y):=fun x y=>by simp [G,ge]
  have hgN:∀p,orbD 0 (normalizedOrbitDensity q) p=p.1*G p:=by
    have H:=normalizedOrbitDensity_quotient qs 0 (by simpa using hg)
    simpa [G,l] using H
  refine ⟨G,h,gs.div_const _,Ge,hgN,hs,he,hh,
    windowOrbitAxialSource_evenX qNs vs qNe ve Qe Te Ge,
    windowOrbitFourthSource_evenX qNs vs zs qNe ve ze Ge he,?_,?_⟩
  · intro x hy hx
    have hp:0<q (radialPoint x):=axisPhysicalDensityProfile_pos S north c
      ⟨norm_nonneg _,hy.trans_lt (by linarith [Real.pi_gt_three])⟩
      (by linarith only [hx.1]) (by linarith only [hx.2])
    have H:=axialProduct_euclidean_drift_equation (lift3_smooth qs qe) (lift3_smooth vs ve)
      (show 0<lift3 q x from hp) (hEqV x hy ⟨hx.1.le,hx.2.le⟩)
    rw [lift3_gradientDot_regular qs qe vs ve x] at H
    change Δ (lift3 v) x=windowOrbitAxialSource (normalizedOrbitDensity q) v Q TT G (radialPoint x)
    rw [windowOrbitAxialSource_normalized qs hq0.ne' hp.ne']
    unfold windowOrbitAxialSource
    rw [conformalDot_one_literal]
    exact H.trans (by
      change -(orbD 0 q (radialPoint x)*orbD 0 v (radialPoint x)+
        orbD 1 q (radialPoint x)*orbD 1 v (radialPoint x))/q (radialPoint x)-
        Q (radialPoint x)/2-2*TT (radialPoint x)-g (radialPoint x)/q (radialPoint x)=_
      ring)
  · intro x hy hx
    have hp:0<q (radialPoint61 x):=axisPhysicalDensityProfile_pos S north c
      ⟨norm_nonneg _,hy.trans_lt (by linarith [Real.pi_gt_three])⟩
      (by linarith only [hx.1]) (by linarith only [hx.2])
    change Δ (lift61 z) x=regularFourthTwistSource (normalizedOrbitDensity q) v z G h (radialPoint61 x)
    rw [windowOrbitFourthSource_normalized qs hq0.ne' hp.ne']
    exact hEqZ x hy hx

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
