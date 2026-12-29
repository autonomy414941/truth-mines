/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostConnectionDerivative5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryPrincipal5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveAlgebra5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostEquivariance5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeStationaryBoostFrame5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  (jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x)⁻¹*nativeBoostFrameMatrix5 S g (stationaryChart5 Ω₁ Ω₂ x)

lemma stationaryChartJac_det_ne5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.collarDomain5) :
    (jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x).det≠0 := by
  have h:=((stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂).lorentzian x hx).det_neg.ne
  change ((jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x).transpose*g (stationaryChart5 Ω₁ Ω₂ x)*
    jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x).det≠0 at h
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at h
  exact (mul_ne_zero_iff.mp h).2

lemma stationaryChart_calibratedRadius5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    calR5 S g (stationaryChart5 Ω₁ Ω₂ x)=calR5 S g x := by
  unfold stationaryChart5 calR5 calR4
  rw [proj4_embed4_5,S.rot_invariant_r _ _ _ hx,collingFactor4_rotation5 S g _ _ hx]

lemma stationaryChart_maps_nonzero5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ) :
    MapsTo (stationaryChart5 Ω₁ Ω₂) (nativeNonzeroCalibratedDomain5 S g) (nativeNonzeroCalibratedDomain5 S g) := by
  intro x hx
  exact ⟨stationaryChart5_maps S Ω₁ Ω₂ hx.1,by rw [stationaryChart_calibratedRadius5 S g Ω₁ Ω₂ hx.1]; exact hx.2⟩

lemma nativeStationaryBoost_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z i j) (nativeNonzeroCalibratedDomain5 S g) := by
  let U:=nativeNonzeroCalibratedDomain5 S g
  let F:=stationaryChart5 Ω₁ Ω₂
  have hu:=nativeNonzeroCalibratedDomain_open5 D
  have hf : ContDiffOn ℝ ∞ F U := (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn
  have hJ := Coordinate.smooth_jacobian_entry basisVec5 proj5CLM hu hf
  have hI := Coordinate.smooth_inv hJ (fun z hz=>stationaryChartJac_det_ne5 D hz.1)
  have hB(a b : Fin 5) := (nativeBoostMatrix_smooth5 D a b).comp hf
    (stationaryChart_maps_nonzero5 S g Ω₁ Ω₂)
  unfold nativeStationaryBoostFrame5
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _=>(hI i k).mul (hB k j)

lemma nativeStationaryBoost_det_ne5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5}
    (hx : x∈nativeNonzeroCalibratedDomain5 S g) :
    (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x).det≠0 := by
  let F:=stationaryChart5 Ω₁ Ω₂
  have hy:=stationaryChart_maps_nonzero5 S g Ω₁ Ω₂ hx
  unfold nativeStationaryBoostFrame5
  rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',nativeBoostFrame_det5 S g hy.1 hy.2]
  exact mul_ne_zero (inv_ne_zero (stationaryChartJac_det_ne5 D hx.1)) (collingFactor5_pos S g (F x)).ne'

lemma nativeStationaryBoost_intertwines5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.collarDomain5) :
    jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x*nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x=
      nativeBoostFrameMatrix5 S g (stationaryChart5 Ω₁ Ω₂ x) := by
  unfold nativeStationaryBoostFrame5
  rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (stationaryChartJac_det_ne5 D hx)),Matrix.one_mul]

lemma nativeStationaryBoost_metric5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeFrameMetric5 (stationaryChartMetric5 Ω₁ Ω₂ g) (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) x=
      nativeFrameMetric5 g (nativeBoostFrameMatrix5 S g) (stationaryChart5 Ω₁ Ω₂ x) := by
  let F:=stationaryChart5 Ω₁ Ω₂
  let J:=jacobianMat5 F x
  let C:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x
  let P:=nativeBoostFrameMatrix5 S g (F x)
  have he : J*C=P := nativeStationaryBoost_intertwines5 D hx
  change C.transpose*(J.transpose*g (F x)*J)*C=P.transpose*g (F x)*P
  rw [←he,Matrix.transpose_mul]
  noncomm_ring

/-- Actual stationary-chart boost connection equals the native
original-chart boost connection, by covariance of the Levi-Civita
connection under the genuine co-rotating diffeomorphism. -/
theorem nativeStationaryBoost_connection5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5}
    (hx : x∈nativeNonzeroCalibratedDomain5 S g) (i : Fin 5) :
    movingFrameConnection5 (stationaryChartMetric5 Ω₁ Ω₂ g) (nativeStationaryBoostFrame5 S g Ω₁ Ω₂) x i=
      nativeBoostConnection5 S g (stationaryChart5 Ω₁ Ω₂ x) i := by
  let U:=nativeNonzeroCalibratedDomain5 S g
  let F:=stationaryChart5 Ω₁ Ω₂
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let J:=jacobianMat5 F x
  let C:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
  let B:=nativeBoostFrameMatrix5 S g
  have hu:=nativeNonzeroCalibratedDomain_open5 D
  have hf : ContDiffOn ℝ ∞ F U := (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn
  have hy:=stationaryChart_maps_nonzero5 S g Ω₁ Ω₂ hx
  have hg (i j : Fin 5) := (D.vacuum.smooth i j).mono (show U⊆S.collarDomain5 from fun _ hz=>hz.1)
  have hs : ∀ z∈U,(g z).IsSymm := fun z hz=>(D.vacuum.lorentzian z hz.1).isSymm
  have hdg : ∀ z∈U,(g z).det≠0 := fun z hz=>(D.vacuum.lorentzian z hz.1).det_neg.ne
  have hdG : ∀ z∈U,(G z).det≠0 := fun z hz=>((stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂).lorentzian z hz.1).det_neg.ne
  have hEq (z : Vec5) (hz : z∈U) : jacobianMat5 F z*C z=B (F z) :=
    nativeStationaryBoost_intertwines5 D hz.1
  have hJ : J*C x=B (F x) := hEq x hx
  have hdC := nativeStationaryBoost_det_ne5 D hx
  have hdB : (B (F x)).det≠0 := by
    rw [←hJ,Matrix.det_mul]
    exact mul_ne_zero (stationaryChartJac_det_ne5 D hx.1) hdC
  have hInv : (B (F x))⁻¹*J=(C x)⁻¹ := by
    have he := congrArg (fun M=>(B (F x))⁻¹*M*(C x)⁻¹) hJ
    rw [←Matrix.mul_assoc,Matrix.mul_assoc ((B (F x))⁻¹*J),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdC),Matrix.mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdB),Matrix.one_mul] at he
    exact he
  have hC (a : Fin 5) : J*nativeFrameCovDeriv5 G C x a=
      ∑ p : Fin 5,J p a • nativeFrameCovDeriv5 g B (F x) p :=
    nativeFrameCovDeriv_transform5 hu hu hf (stationaryChart_maps_nonzero5 S g Ω₁ Ω₂) hg hs hdG hdg
      (nativeStationaryBoost_smooth5 D) (nativeBoostMatrix_smooth5 D) hEq hx a
  have hsum : (∑ a : Fin 5,C x a i • (J*nativeFrameCovDeriv5 G C x a))=
      ∑ p : Fin 5,B (F x) p i • nativeFrameCovDeriv5 g B (F x) p := by
    simp_rw [hC]
    ext k j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _=>?_
    have h:=congrFun (congrFun hJ p) i
    change (∑ a : Fin 5,J p a*C x a i)=B (F x) p i at h
    rw [←h,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _=>by ring
  change (C x)⁻¹*(∑ a : Fin 5,C x a i • nativeFrameCovDeriv5 G C x a)=
    (B (F x))⁻¹*(∑ p : Fin 5,B (F x) p i • nativeFrameCovDeriv5 g B (F x) p)
  rw [←hsum,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _=>by rw [Matrix.mul_smul,Matrix.mul_smul,←Matrix.mul_assoc,hInv]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
