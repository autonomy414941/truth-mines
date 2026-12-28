/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceDirections5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryBoostFrame5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma stationaryChartJac_entry5 (a b : ℝ) (x : Vec5) (i j : Fin 5) :
    jacobianMat5 (stationaryChart5 a b) x i j=(fderiv ℝ (stationaryChart5 a b) x (basisVec5 j)) i := by
  have hd : DifferentiableAt ℝ (stationaryChart5 a b) x := (stationaryChart5_smooth a b).contDiffAt.differentiableAt (by simp)
  unfold jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
  change fderiv ℝ ((proj5CLM i : Vec5→ℝ) ∘ stationaryChart5 a b) x (basisVec5 j)=_
  rw [fderiv_comp x (proj5CLM i).differentiableAt hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
  rfl

lemma stationaryChartJac_timeZero_action5 (a b : ℝ) {x : Vec5} (ht : x 0=0) (w : Vec5) :
    fderiv ℝ (stationaryChart5 a b) x w=
      embed4_5 (w 0) (proj4 w+w 0 • stationaryTorusGen4 a b (proj4 x)) := by
  let F:=stationaryChart5 a b
  have h0 : fderiv ℝ F x (basisVec5 0)=stationaryGen5 a b x := by
    rw [show fderiv ℝ F x (basisVec5 0)=stationaryGen5 a b (F x) from stationaryChart5_push_time a b x,
      stationaryChart_time_zero5 a b ht]
  conv_lhs=>rw [vec5_eq_sum_proj_basis w,map_sum]
  simp only [Fin.sum_univ_succ,map_smul,h0,stationaryChart_deriv_spatial_zero5 a b ht]
  ext i
  fin_cases i <;> simp [stationaryGen5,horizonNullGen5,torusGen1_5,torusGen2_5,embed4_5,mkVec5,proj4,
    stationaryTorusGen4,mkVec4,basisVec5,EuclideanSpace.single,Fin.sum_univ_four] <;> ring

/-- Actual co-rotating boost column (not a coordinate ansatz).
The singular temporal direction carries the negative
stationary torus drift. -/
lemma nativeStationaryBoost_timeZero_action5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5}
    (hx : x∈S.collarDomain5) (ht : x 0=0) (w : Vec5) :
    nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x *ᵥ (fun i=>w i)=fun i=>
      embed4_5 (w 0/calR5 S g x)
        (calibratedBoostSpatial4 S (proj4 x) (collingFactor5 S g x) (calR5 S g x)
          (fderiv ℝ (collingFactor4 S g) (proj4 x)) (proj4 w) -
          (w 0/calR5 S g x) • stationaryTorusGen4 Ω₁ Ω₂ (proj4 x)) i := by
  let F:=stationaryChart5 Ω₁ Ω₂
  let J:=jacobianMat5 F x
  let C:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x
  let B:=nativeBoostFrameMatrix5 S g x
  let v:=embed4_5 (w 0/calR5 S g x)
        (calibratedBoostSpatial4 S (proj4 x) (collingFactor5 S g x) (calR5 S g x)
          (fderiv ℝ (collingFactor4 S g) (proj4 x)) (proj4 w) -
          (w 0/calR5 S g x) • stationaryTorusGen4 Ω₁ Ω₂ (proj4 x))
  have hF : DifferentiableAt ℝ F x := (stationaryChart5_smooth Ω₁ Ω₂).contDiffAt.differentiableAt (by simp)
  have hJ : J*C=B := by
    rw [nativeStationaryBoost_intertwines5 D hx,stationaryChart_time_zero5 Ω₁ Ω₂ ht]
  have hV : J *ᵥ (fun i=>v i)=B *ᵥ (fun i=>w i) := by
    rw [jacobianMat5_mulVec_deriv hF]
    unfold B nativeBoostFrameMatrix5
    rw [nativeFrameMatrix_mulVec5,nativeBoostFrameCLM_apply5,stationaryChartJac_timeZero_action5 Ω₁ Ω₂ ht]
    unfold v calibratedBoostVector5
    simp only [embed4_5_zero,proj4_embed4_5,sub_add_cancel,calR5,collingFactor5]
  have he := congrArg J⁻¹.mulVec hV
  rw [←hJ,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (stationaryChartJac_det_ne5 D hx)),Matrix.one_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (stationaryChartJac_det_ne5 D hx)),Matrix.one_mul] at he
  exact he.symm

/-- Linear map of the actual reference derivatives in stationary
coordinates. Its zeroth column is the singular stationary
direction; its remaining columns are the genuine calibrated
product directions transported into the signed shell. -/
def nativeReferenceProductCLM5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) :
    Vec5→L[ℝ] (ℝ×Vec4) :=
  ((calR4 S g X) • ((fderiv ℝ S.r_fn (retractSection S X)).comp spatialProj45CLM)).prod
      ((tangentProj4CLM S (retractSection S X)).comp spatialProj45CLM)

lemma nativeReferenceProductCLM_apply5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (X : Vec4) (w : Vec5) :
    nativeReferenceProductCLM5 S g X w=nativeReferenceProductDirection4 S (proj4 w) (nativeCollarCoordinates4 S g X) := by
  unfold nativeReferenceProductCLM5 nativeReferenceProductDirection4
  simp [nativeCollarCoordinates4,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    spatialProj45CLM_apply,tangentProj4CLM_apply,radialGradient_dot,smul_eq_mul]

def nativeReferenceDerivativeCLM5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) (X : Vec4) :
    Vec5→L[ℝ] Vec5 :=
  let P:Vec5→L[ℝ] ℝ := (calR4 S g X)⁻¹ • proj5CLM 0
  let L := (fderiv ℝ (nativeCalibratedRay4 S g) (nativeCollarCoordinates4 S g X)).comp
    (nativeReferenceProductCLM5 S g X)
  P.smulRight (basisVec5 0) + embed04CLM.comp (L-P.smulRight (stationaryTorusGen4 a b X))

lemma nativeReferenceDerivativeCLM_apply5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (X : Vec4) (w : Vec5) :
    nativeReferenceDerivativeCLM5 S g a b X w=
      embed4_5 (w 0/calR4 S g X) (nativeReferenceSpatialDirection4 S g (proj4 w) X-
        (w 0/calR4 S g X) • stationaryTorusGen4 a b X) := by
  unfold nativeReferenceDerivativeCLM5
  dsimp only
  simp only [_root_.add_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,
    ContinuousLinearMap.smulRight_apply,proj5CLM,ContinuousLinearMap.comp_apply,
    nativeReferenceProductCLM_apply5,embed04CLM_apply]
  have he : ∀ v : Vec4,∀ t : ℝ,t • basisVec5 0+embed4_5 0 v=embed4_5 t v := by
    intro v t
    ext i; fin_cases i <;> simp [embed4_5,mkVec5,basisVec5,EuclideanSpace.single]
  rw [he]
  simp only [nativeReferenceSpatialDirection4,div_eq_mul_inv,mul_comm]

def nativeReferenceDerivativeMatrix5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ) (X : Vec4) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  nativeFrameMatrix5 (nativeReferenceDerivativeCLM5 S g a b X)

lemma nativeReferenceDerivativeMatrix_action5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (X : Vec4) (w : Vec5) :
    nativeReferenceDerivativeMatrix5 S g a b X *ᵥ (fun i=>w i)=fun i=>
      embed4_5 (w 0/calR4 S g X) (nativeReferenceSpatialDirection4 S g (proj4 w) X-
        (w 0/calR4 S g X) • stationaryTorusGen4 a b X) i := by
  unfold nativeReferenceDerivativeMatrix5
  rw [nativeFrameMatrix_mulVec5,nativeReferenceDerivativeCLM_apply5]

/-- Reference derivative factorization of the true stationary
boost. The reference matrix remains smooth as a coefficient
change at the horizon, not a new spacetime metric. -/
lemma nativeReferenceDerivativeMatrix_factor5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {x : Vec5}
    (hx : x∈S.collarDomain5) (ht : x 0=0) :
    nativeReferenceDerivativeMatrix5 S g Ω₁ Ω₂ (proj4 x)*nativeReferenceChangeMatrix5 S x=
      nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x := by
  ext i j
  have he := congrFun (nativeStationaryBoost_timeZero_action5 D hx ht (basisVec5 j)) i
  have hAj : ∀ k,nativeReferenceChangeMatrix5 S x k j=nativeReferenceChangeCLM5 S x (basisVec5 j) k := fun _=>rfl
  simp only [Matrix.mul_apply,hAj]
  have h := congrFun (nativeReferenceDerivativeMatrix_action5 S g Ω₁ Ω₂ (proj4 x)
    (nativeReferenceChangeCLM5 S x (basisVec5 j))) i
  change (∑ k : Fin 5,nativeReferenceDerivativeMatrix5 S g Ω₁ Ω₂ (proj4 x) i k*
    nativeReferenceChangeCLM5 S x (basisVec5 j) k)=_ at h
  rw [h]
  rw [nativeReferenceChange_apply5,embed4_5_zero,proj4_embed4_5,←nativeSpatialReferenceCLM_apply4,
    nativeReferenceSpatialDirection_change4 D hx]
  have hI : ∀ k : Fin 5,basisVec5 j k=if k=j then 1 else 0 := by intro k; simp [basisVec5,EuclideanSpace.single]
  unfold Matrix.mulVec dotProduct at he
  simp only [hI,ite_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true] at he
  exact he.symm

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

