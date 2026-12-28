/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostMetricInverseFlat5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRotationCLM5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma collingFactor4_rotation5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (a b : ℝ) {X : Vec4} (hX : X∈S.U_shell) :
    collingFactor4 S g (rotT2_4 a b X)=collingFactor4 S g X := by
  unfold collingFactor4
  rw [S.rot_invariant_y a b X hX]

lemma collingFactor4_derivative_rotation5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : ℝ)
    {X : Vec4} (hX : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ (collingFactor4 S g) (rotT2_4 a b X) (rotT2_4 a b w)=
      fderiv ℝ (collingFactor4 S g) X w := by
  let R:=rotationCLM a b
  have hY : R X∈S.U_shell := by rw [show R X=rotT2_4 a b X from rotationCLM_apply _ _ _]; exact S.rot_invariant_shell a b hX
  have hd := ((contDiffOn_collingFactor4 D).contDiffAt (S.isOpen_shell.mem_nhds hY)).differentiableAt (by simp)
  have hev : (collingFactor4 S g ∘ R)=ᶠ[𝓝 X] collingFactor4 S g := by
    filter_upwards [S.isOpen_shell.mem_nhds hX] with z hz
    change collingFactor4 S g (R z)=collingFactor4 S g z
    rw [show R z=rotT2_4 a b z from rotationCLM_apply _ _ _]
    exact collingFactor4_rotation5 S g a b hz
  have hh : HasFDerivAt (collingFactor4 S g ∘ R) ((fderiv ℝ (collingFactor4 S g) (R X)).comp R) X :=
    hd.hasFDerivAt.comp X R.hasFDerivAt
  have hh' := hh.congr_of_eventuallyEq hev.symm
  have he := congrArg (fun L : Vec4→L[ℝ] ℝ=>L w) hh'.fderiv
  change fderiv ℝ (collingFactor4 S g) X w=fderiv ℝ (collingFactor4 S g) (R X) (R w) at he
  rw [show R X=rotT2_4 a b X from rotationCLM_apply _ _ _,show R w=rotT2_4 a b w from rotationCLM_apply _ _ _] at he
  exact he.symm

lemma nativeTangentProj_rotation5 (S : CompactT2HorizonShell3) (a b : ℝ)
    {X : Vec4} (hX : X∈S.U_shell) (w : Vec4) :
    S.tangentProj4 (rotT2_4 a b X) (rotT2_4 a b w)=
      rotT2_4 a b (S.tangentProj4 X w) := by
  unfold CompactT2HorizonShell3.tangentProj4
  rw [S.gradR4_rotT2_4 a b hX,rotT2_4_inner]
  simp_rw [←rotationCLM_apply]
  rw [map_sub,map_smul]

/-- The actual calibrated frame intertwines the ambient torus action,
including its collapsed orbits. -/
theorem nativeBoostVector_rotation5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) (w : Vec5) :
    calibratedBoostVector5 S g (rotT2_5 a b x) (rotT2_5 a b w)=
      rotT2_5 a b (calibratedBoostVector5 S g x w) := by
  have hρ:=calR5_rotT2_5 S g a b hx
  have hΓ : collingFactor5 S g (rotT2_5 a b x)=collingFactor5 S g x := by
    unfold collingFactor5 rotT2_5
    rw [proj4_embed4_5,collingFactor4_rotation5 S g a b hx]
  have he : nativeBoostRankOneCLM5 S g (rotT2_5 a b x) (rotT2_5 a b w)=nativeBoostRankOneCLM5 S g x w := by
    rw [nativeBoostRankOne_apply5,nativeBoostRankOne_apply5,hΓ,hρ]
    simp only [rotT2_5,proj4_embed4_5,S.gradR4_rotT2_4 a b hx,rotT2_4_inner,
      nativeTangentProj_rotation5 S a b hx,collingFactor4_derivative_rotation5 D a b hx]
  rw [nativeBoostRankOne_vector5,nativeBoostRankOne_vector5,hρ,he]
  simp only [rotT2_5,proj4_embed4_5,embed4_5_zero,S.gradR4_rotT2_4 a b hx]
  rw [rotT2_4_linear_add,rotT2_4_linear_smul]

def nativeRotationCLM5 (a b : ℝ) : Vec5→L[ℝ] Vec5 :=
  (proj5CLM 0).smulRight (basisVec5 0)+embed04CLM.comp ((rotationCLM a b).comp spatialProj45CLM)

lemma nativeRotationCLM_apply5 (a b : ℝ) (w : Vec5) :
    nativeRotationCLM5 a b w=rotT2_5 a b w := by
  unfold nativeRotationCLM5
  simp only [_root_.add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    spatialProj45CLM_apply,embed04CLM_apply,rotationCLM_apply]
  ext i; fin_cases i <;> simp [rotT2_5,basisVec5,EuclideanSpace.single,embed4_5,mkVec5,proj5CLM]

lemma stationaryFlow_nativeRotation5 (Ω₁ Ω₂ t : ℝ) (x : Vec5) :
    stationaryFlow5 Ω₁ Ω₂ t x=nativeRotationCLM5 (t*Ω₁) (t*Ω₂) x+t • basisVec5 0 := by
  rw [nativeRotationCLM_apply5]
  ext i; fin_cases i <;> simp [stationaryFlow5,rotT2_5,embed4_5,basisVec5,EuclideanSpace.single]

lemma stationaryFlow_nativeRotation_deriv5 (Ω₁ Ω₂ t : ℝ) (x : Vec5) :
    fderiv ℝ (stationaryFlow5 Ω₁ Ω₂ t) x=nativeRotationCLM5 (t*Ω₁) (t*Ω₂) := by
  have h:=((nativeRotationCLM5 (t*Ω₁) (t*Ω₂)).hasFDerivAt (x:=x)).add_const (t • basisVec5 0)
  rw [show stationaryFlow5 Ω₁ Ω₂ t=(fun z=>nativeRotationCLM5 (t*Ω₁) (t*Ω₂) z+t • basisVec5 0)
    from funext (stationaryFlow_nativeRotation5 Ω₁ Ω₂ t)]
  exact h.fderiv

lemma nativeBoostVector_spatial5 (S : CompactT2HorizonShell3) (g : Sym2Field5) {x y : Vec5}
    (h : proj4 x=proj4 y) (w : Vec5) :
    calibratedBoostVector5 S g x w=calibratedBoostVector5 S g y w := by
  unfold calibratedBoostVector5
  rw [h]

lemma nativeBoost_stationary_matrix5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (t : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    let F:=stationaryFlow5 Ω₁ Ω₂ t
    let J:=jacobianMat5 F x
    nativeBoostFrameMatrix5 S g (F x)*J=J*nativeBoostFrameMatrix5 S g x := by
  intro F J
  let R:=nativeRotationCLM5 (t*Ω₁) (t*Ω₂)
  have hF : DifferentiableAt ℝ F x := by
    rw [show F=(fun z=>R z+t • basisVec5 0) from funext (stationaryFlow_nativeRotation5 Ω₁ Ω₂ t)]
    exact (R.hasFDerivAt (x:=x)).add_const _ |>.differentiableAt
  have hJ : J=nativeFrameMatrix5 R := by
    ext i j
    unfold J jacobianMat5 Coordinate.jacobian Coordinate.partialAlong nativeFrameMatrix5
    change fderiv ℝ ((proj5CLM i : Vec5→ℝ) ∘ F) x (basisVec5 j)=_
    rw [fderiv_comp x (proj5CLM i).differentiableAt hF,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
    rw [show fderiv ℝ F x=R from stationaryFlow_nativeRotation_deriv5 Ω₁ Ω₂ t x]
    rfl
  rw [hJ,nativeBoostFrameMatrix5,nativeBoostFrameMatrix5,←nativeFrameMatrix_mul5,←nativeFrameMatrix_mul5]
  congr 1
  ext w i
  simp only [ContinuousLinearMap.comp_apply,nativeBoostFrameCLM_apply5]
  change (calibratedBoostVector5 S g (F x) (R w)) i=(R (calibratedBoostVector5 S g x w)) i
  rw [show ∀ z,R z=rotT2_5 (t*Ω₁) (t*Ω₂) z from nativeRotationCLM_apply5 _ _]
  have he : proj4 (F x)=proj4 (rotT2_5 (t*Ω₁) (t*Ω₂) x) := by
    unfold F stationaryFlow5 rotT2_5; simp [proj4_embed4_5]
  rw [nativeBoostVector_spatial5 S g he,nativeBoostVector_rotation5 D _ _ hx]
  rw [show R (calibratedBoostVector5 S g x w)=_ from nativeRotationCLM_apply5 _ _ _]

/-- The smooth extended boost metric has the actual stationary
Killing invariance, even on the horizon where the unextended
coordinate boost is singular. -/
theorem nativeBoostMetricExtension_stationary5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (t : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ t) (nativeBoostMetricExtension5 S g A B) x=
      nativeBoostMetricExtension5 S g A B x := by
  let F:=stationaryFlow5 Ω₁ Ω₂ t
  let M:=nativeBoostMetricExtension5 S g A B
  have hf : ContDiffOn ℝ ∞ F S.collarDomain5 :=
    ((stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hm : MapsTo F S.collarDomain5 S.collarDomain5 := fun z hz=>S.rot_invariant_shell (t*Ω₁) (t*Ω₂) hz
  ext i j
  apply native_eq_of_eq_nonzero5 D
    (pullbackSym2_5_smooth S.isOpen_collarDomain5 hf (nativeBoostMetricExtension_smooth5 D hAs hBs) hm i j)
    (nativeBoostMetricExtension_smooth5 D hAs hBs i j) _ hx
  intro z hz hρ
  let J:=jacobianMat5 F z
  let P:=nativeBoostFrameMatrix5 S g
  have hyρ : calR5 S g (F z)≠0 := by
    change calR5 S g (stationaryFlow5 Ω₁ Ω₂ t z)≠0
    rw [calR5_stationaryFlow5 S g Ω₁ Ω₂ t hz]
    exact hρ
  have hJ : P (F z)*J=J*P z := nativeBoost_stationary_matrix5 D t hz
  have hginv := pullbackSym2_5_stationaryFlow5_eq S S.isOpen_collarDomain5 D.vacuum.smooth D.killing_T t z hz
  change J.transpose*g (F z)*J=g z at hginv
  have heq : pullbackSym2_5 F M z=M z := by
    unfold pullbackSym2_5 M
    rw [nativeBoostMetricExtension_eq5 D hA hB (hm hz) hyρ,nativeBoostMetricExtension_eq5 D hA hB hz hρ]
    change J.transpose*((P (F z)).transpose*g (F z)*P (F z))*J=(P z).transpose*g z*P z
    calc
      _ = (P (F z)*J).transpose*g (F z)*(P (F z)*J) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (P z).transpose*(J.transpose*g (F z)*J)*P z := by rw [hJ,Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hginv]
  exact congrFun (congrFun heq i) j

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
