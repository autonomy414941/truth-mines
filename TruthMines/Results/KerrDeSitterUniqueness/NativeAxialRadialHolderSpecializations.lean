/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxialHolderTwenty
import Mathlib.Tactic

/-! Genuine E3 ordinary-axis and E4 corner versions of the first
regular axial Holder bootstrap, with the literal radial lifts
and the actual dimension-two normal block. The input quantitative
bounds and the product equation remain explicit. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff NNReal ENNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Ordinary signed-axis lift (normal coordinate first). The
actual quotient is the smooth continuation of the normal
derivative of q divided by the normal coordinate. -/
theorem axialProduct_lift3_holder_twenty {R M B Pcap Tcap:ℝ}
    (hR:0<R)(hM:0≤M)(hB:0≤B)(hP:0≤Pcap)(hT:0≤Tcap)(H:ℝ≥0):
    ∃C:ℝ≥0,∀(q v Q T g:OrbitPlane→ℝ),
      ContDiff ℝ ∞ q→(∀x y,q (-x,y)=q (x,y))→
      ContDiff ℝ ∞ v→(∀x y,v (-x,y)=v (x,y))→Continuous g→
      (∀p,orbD 0 q p=p.1*g p)→
      (∀z∈ball (0:E₂) (2*R),0<q (euclideanPlane z))→
      (∀z∈closedBall (0:E₂) R,‖fderiv ℝ (fun w:E₂=>Real.log (q (euclideanPlane w))) z‖≤B)→
      HolderOnWith H (15/16:ℝ≥0) (fderiv ℝ (fun w:E₂=>Real.log (q (euclideanPlane w)))) (closedBall 0 R)→
      (∀z∈closedBall (0:E₃) R,|lift3 v z|≤M)→
      (∀z∈ball (0:E₃) R,|Q (radialPoint z)|≤Pcap∧|T (radialPoint z)|≤Tcap)→
      (∀z∈ball (0:E₃) R,
        Δ (lift3 (fun w=>q w*v w)) z=conductivityDiv (lift3 v) (lift3 q) z-
          lift3 q z*Q (radialPoint z)/2-2*lift3 q z*T (radialPoint z)-g (radialPoint z))→
      (∀z∈closedBall (0:E₃) (R/32),|lift3 v z|≤(C:ℝ)∧‖fderiv ℝ (lift3 v) z‖≤(C:ℝ))∧
      HolderOnWith C (17/20:ℝ≥0) (fderiv ℝ (lift3 v)) (closedBall 0 (R/32)):=by
  have hnorm(z:E₃):‖microscopicEuclidean (radialPoint z)‖=‖z‖:=by
    rw [←radialSignedFlatProjection3_eq];exact radialSignedFlatProjection3_norm z
  have hrad(z:E₃):microscopicEuclidean (radialPoint z) 0=‖(euclideanTwoBlockSplit 2 1 z).1‖:=by
    change ‖radialProj z‖=_
    congr 1
    ext j
    fin_cases j <;> rfl
  obtain ⟨C,HC⟩:=radial_axialProduct_holder_twenty (n:=3) (k:=1)
    (by norm_num) (by norm_num) hR hM hB hP hT H
    (euclideanTwoBlockSplit 2 1) (euclideanTwoBlockSplit_measurePreserving 2 1)
    (euclideanTwoBlockSplit_norm_le 2 1) radialPoint radialPoint_continuous 0 hnorm hrad
  refine ⟨C,?_⟩
  intro q v Q T g qs qe vs ve gc hg hp hd hh hv hQT hEq
  have hG(z:E₃):‖fderiv ℝ (q∘radialPoint) z‖=
      ‖fderiv ℝ (q∘euclideanPlane) (microscopicEuclidean (radialPoint z))‖:=by
    rw [←radialSignedFlatProjection3_eq]
    exact lift3_fderiv_norm qs qe z
  have H0:=HC q v Q T g qs (lift3_smooth qs qe) (lift3_smooth vs ve) gc hg hp hd hh hG hv hQT hEq
  have he:Real.toNNReal (1-((3:ℕ):ℝ)/20)=(17/20:ℝ≥0):=by
    ext
    norm_num
  rw [he] at H0
  exact H0

/-- Corner lift with two dimension-two radial blocks, the second
one being the normal block of the quotient in the axial equation.
The estimate is uniform on the true four-dimensional ball. -/
theorem axialProduct_lift22_holder_twenty {R M B Pcap Tcap:ℝ}
    (hR:0<R)(hM:0≤M)(hB:0≤B)(hP:0≤Pcap)(hT:0≤Tcap)(H:ℝ≥0):
    ∃C:ℝ≥0,∀(q v Q T g:OrbitPlane→ℝ),
      ContDiff ℝ ∞ q→DoublyEven q→ContDiff ℝ ∞ v→DoublyEven v→Continuous g→
      (∀p,orbD 1 q p=p.2*g p)→
      (∀z∈ball (0:E₂) (2*R),0<q (euclideanPlane z))→
      (∀z∈closedBall (0:E₂) R,‖fderiv ℝ (fun w:E₂=>Real.log (q (euclideanPlane w))) z‖≤B)→
      HolderOnWith H (15/16:ℝ≥0) (fderiv ℝ (fun w:E₂=>Real.log (q (euclideanPlane w)))) (closedBall 0 R)→
      (∀z∈closedBall (0:E₄) R,|lift22 v z|≤M)→
      (∀z∈ball (0:E₄) R,|Q (radialPoint22 z)|≤Pcap∧|T (radialPoint22 z)|≤Tcap)→
      (∀z∈ball (0:E₄) R,Δ (lift22 (fun w=>q w*v w)) z=
        (∑i:Fin 4,partialDeriv i (fun w=>lift22 v w*partialDeriv i (lift22 q) w) z)-
          lift22 q z*Q (radialPoint22 z)/2-2*lift22 q z*T (radialPoint22 z)-g (radialPoint22 z))→
      (∀z∈closedBall (0:E₄) (R/32),|lift22 v z|≤(C:ℝ)∧‖fderiv ℝ (lift22 v) z‖≤(C:ℝ))∧
      HolderOnWith C (4/5:ℝ≥0) (fderiv ℝ (lift22 v)) (closedBall 0 (R/32)):=by
  let split:=Prod.swap∘euclideanTwoBlockSplit 2 2
  have hm:MeasurePreserving split volume ((volume:Measure E₂).prod volume):=
    Measure.measurePreserving_swap.comp (euclideanTwoBlockSplit_measurePreserving 2 2)
  have hn(z:E₄):‖(split z).1‖≤‖z‖∧‖(split z).2‖≤‖z‖:=
    ⟨(euclideanTwoBlockSplit_norm_le 2 2 z).2,(euclideanTwoBlockSplit_norm_le 2 2 z).1⟩
  have hnorm(z:E₄):‖microscopicEuclidean (radialPoint22 z)‖=‖z‖:=by
    rw [←doubleRadialFlatProjection22_eq];exact doubleRadialFlatProjection22_norm z
  have hrad(z:E₄):microscopicEuclidean (radialPoint22 z) 1=‖(split z).1‖:=by
    change ‖radialProj22Right z‖=‖(euclideanTwoBlockSplit 2 2 z).2‖
    congr 1
    ext j
    rw [euclideanTwoBlockSplit_snd_apply,radialProj22Right_apply]
  obtain ⟨C,HC⟩:=radial_axialProduct_holder_twenty (n:=4) (k:=2)
    (by norm_num) (by norm_num) hR hM hB hP hT H split hm hn
    radialPoint22 radialPoint22_continuous 1 hnorm hrad
  refine ⟨C,?_⟩
  intro q v Q T g qs qe vs ve gc hg hp hd hh hv hQT hEq
  have hG(z:E₄):‖fderiv ℝ (q∘radialPoint22) z‖=
      ‖fderiv ℝ (q∘euclideanPlane) (microscopicEuclidean (radialPoint22 z))‖:=by
    rw [←doubleRadialFlatProjection22_eq]
    exact lift22_fderiv_norm qs qe z
  have H0:=HC q v Q T g qs (lift22_smooth qs qe) (lift22_smooth vs ve) gc hg hp hd hh hG hv hQT hEq
  have he:Real.toNNReal (1-((4:ℕ):ℝ)/20)=(4/5:ℝ≥0):=by
    ext
    norm_num
  rw [he] at H0
  exact H0

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
