/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNearWindowDifferentialSourceAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNearWindowDifferentialSourceAlgebra
import Mathlib.Tactic

/-! The actual regular axial and fourth twist equations at the
corner, with one common pair of genuine normal quotients and the
same normalized density used by the first-order package. -/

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

theorem cornerWindow_axial_fourth_sources (S:Space)(T:GlobalTwist S)(right north:Bool):
    let q:=normalizedOrbitDensity (cornerPhysicalDensityProfile S right north)
    let v:=cornerPhysicalVLog S right north
    let z:=cornerPhysicalTwistZ S T right north
    let Q:=cornerPhysicalDensityPotential S right north
    let TT:=twistEnergy S T∘cornerPhysicalOrbit S right north
    ∃g h:OrbitPlane→ℝ,
      ContDiff ℝ ∞ g∧DoublyEven g∧(∀p,orbD 1 q p=p.2*g p)∧
      ContDiff ℝ ∞ h∧DoublyEven h∧(∀p,orbD 1 v p=p.2*h p)∧
      DoublyEven (windowOrbitAxialSource q v Q TT g)∧
      DoublyEven (regularFourthTwistSource q v z g h)∧
      (∀x:E₄,(radialPoint22 x).1<S.μ*Real.pi→(radialPoint22 x).2≤1/4→
        Δ (lift22 v) x=lift22 (windowOrbitAxialSource q v Q TT g) x)∧
      (∀x:Euclidean 8,(radialPoint26 x).1<S.μ*Real.pi→(radialPoint26 x).2≤1/4→
        Δ (lift26 z) x=lift26 (regularFourthTwistSource q v z g h) x):=by
  let q:=cornerPhysicalDensityProfile S right north
  let v:=cornerPhysicalVLog S right north
  let z:=cornerPhysicalTwistZ S T right north
  let Q:=cornerPhysicalDensityPotential S right north
  let TT:=twistEnergy S T∘cornerPhysicalOrbit S right north
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  have ve:=cornerPhysicalVLog_even S right north
  have zs:=cornerPhysicalTwistZ_smooth S T right north
  have ze:=cornerPhysicalTwistZ_even S T right north
  have Qe:=cornerPhysicalDensityPotential_even S right north
  have Te:=cornerPhysicalTwistEnergy_even S T right north
  have hq0:0<q (0,0):=cornerPhysicalDensityProfile_pos S right north
    ⟨le_rfl,mul_pos S.μ_pos Real.pi_pos⟩ ⟨le_rfl,Real.pi_pos⟩
  obtain ⟨g,h,gs,ge,hg,hs,he,hh,hEqZ⟩:=cornerPhysical_fourthTwist_lift26 S T right north
  obtain ⟨g',g's,_g'e,hg',hEqV⟩:=cornerPhysical_axialProduct_lift22 S T right north
  have hG:g'=g:=orbitNormalQuotient_unique 1 g's.continuous gs.continuous
    (by simpa using hg') (by simpa using hg)
  rw [hG] at hEqV
  let l:=q (0,0)
  let G:=fun p=>g p/l
  have qNs:=normalizedOrbitDensity_smooth qs
  have qNe:DoublyEven (normalizedOrbitDensity q):=
    ⟨normalizedOrbitDensity_evenX qe.1,normalizedOrbitDensity_evenY qe.2⟩
  have Ge:DoublyEven G:=⟨fun x y=>by simp [G,ge.1],fun x y=>by simp [G,ge.2]⟩
  have hgN:∀p,orbD 1 (normalizedOrbitDensity q) p=p.2*G p:=by
    have H:=normalizedOrbitDensity_quotient qs 1 (by simpa using hg)
    simpa [G,l] using H
  refine ⟨G,h,gs.div_const _,Ge,hgN,hs,he,hh,
    ⟨windowOrbitAxialSource_evenX qNs vs qNe.1 ve.1 Qe.1 Te.1 Ge.1,
      windowOrbitAxialSource_evenY qNs vs qNe.2 ve.2 Qe.2 Te.2 Ge.2⟩,
    ⟨windowOrbitFourthSource_evenX qNs vs zs qNe.1 ve.1 ze.1 Ge.1 he.1,
      windowOrbitFourthSource_evenY qNs vs zs qNe.2 ve.2 ze.2 Ge.2 he.2⟩,?_,?_⟩
  · intro x hx hy
    have hp:0<q (radialPoint22 x):=cornerPhysicalDensityProfile_pos S right north
      ⟨norm_nonneg _,hx⟩ ⟨norm_nonneg _,hy.trans_lt (by linarith [Real.pi_gt_three])⟩
    have H:=axialProduct_euclidean_drift_equation (lift22_smooth qs qe) (lift22_smooth vs ve)
      (show 0<lift22 q x from hp) (hEqV x hx.le hy)
    rw [lift22_gradientDot qs qe vs ve x] at H
    change Δ (lift22 v) x=windowOrbitAxialSource (normalizedOrbitDensity q) v Q TT G (radialPoint22 x)
    rw [windowOrbitAxialSource_normalized qs hq0.ne' hp.ne']
    unfold windowOrbitAxialSource
    rw [conformalDot_one_literal]
    exact H.trans (by
      change -(orbD 0 q (radialPoint22 x)*orbD 0 v (radialPoint22 x)+
        orbD 1 q (radialPoint22 x)*orbD 1 v (radialPoint22 x))/q (radialPoint22 x)-
        Q (radialPoint22 x)/2-2*TT (radialPoint22 x)-g (radialPoint22 x)/q (radialPoint22 x)=_
      ring)
  · intro x hx hy
    have hp:0<q (radialPoint26 x):=cornerPhysicalDensityProfile_pos S right north
      ⟨norm_nonneg _,hx⟩ ⟨norm_nonneg _,hy.trans_lt (by linarith [Real.pi_gt_three])⟩
    change Δ (lift26 z) x=regularFourthTwistSource (normalizedOrbitDensity q) v z G h (radialPoint26 x)
    rw [windowOrbitFourthSource_normalized qs hq0.ne' hp.ne']
    exact hEqZ x hx hy

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
