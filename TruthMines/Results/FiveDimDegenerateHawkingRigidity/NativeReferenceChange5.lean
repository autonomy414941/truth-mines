/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeCollarDirections5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The calibrated shell is identified with its reference section by
the genuine differential of the normal retraction. The normal and
time coordinates of the boosted derivative are kept unchanged. -/
def nativeReferenceChangeCLM5 (S : CompactT2HorizonShell3) (x : Vec5) : Vec5→L[ℝ] Vec5 :=
  (proj5CLM 0).smulRight (basisVec5 0)+
    embed04CLM.comp ((fderiv ℝ (retractSection S) (proj4 x)+
      (fderiv ℝ S.r_fn (proj4 x)).smulRight (S.gradR4 (proj4 x))).comp spatialProj45CLM)

lemma nativeReferenceChange_apply5 (S : CompactT2HorizonShell3) (x w : Vec5) :
    nativeReferenceChangeCLM5 S x w=embed4_5 (w 0)
      (fderiv ℝ (retractSection S) (proj4 x) (proj4 w)+
        ⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ • S.gradR4 (proj4 x)) := by
  unfold nativeReferenceChangeCLM5
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    spatialProj45CLM_apply,radialGradient_dot,embed04CLM_apply]
  ext i; fin_cases i <;> simp [proj5CLM,basisVec5,EuclideanSpace.single,embed4_5,mkVec5]

def nativeReferenceChangeMatrix5 (S : CompactT2HorizonShell3) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  nativeFrameMatrix5 (nativeReferenceChangeCLM5 S x)

lemma nativeReferenceChange_smooth5 (S : CompactT2HorizonShell3) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>nativeReferenceChangeMatrix5 S x i j) S.collarDomain5 := by
  let h:=fun x : Vec5=>proj4 x
  have hX : ContDiffOn ℝ ∞ h S.collarDomain5:=contDiff_proj4.contDiffOn
  have hmap : MapsTo h S.collarDomain5 S.U_shell:=fun _ hx=>hx
  have hR:=(((retractSection_smooth S).fderiv_of_isOpen S.isOpen_shell (by simp)).comp hX hmap).clm_apply (contDiffOn_const (c:=proj4 (basisVec5 j)))
  have hr:=((S.smooth_r.fderiv_of_isOpen S.isOpen_shell (by simp)).comp hX hmap).clm_apply (contDiffOn_const (c:=proj4 (basisVec5 j)))
  have hn:=S.contDiffOn_gradR4.comp hX hmap
  change ContDiffOn ℝ ∞ (fun x=>nativeReferenceChangeCLM5 S x (basisVec5 j) i) S.collarDomain5
  simp_rw [nativeReferenceChange_apply5,←radialGradient_dot]
  exact (proj5CLM i).contDiff.comp_contDiffOn (contDiff_embed4_5.comp_contDiffOn
    (contDiffOn_const.prodMk (hR.add (hr.smul hn))))

lemma nativeReferenceChange_horizon5 (S : CompactT2HorizonShell3) {x : Vec5}
    (hx : x∈S.horizonSet5) :
    nativeReferenceChangeMatrix5 S x=1 := by
  have he : nativeReferenceChangeCLM5 S x=ContinuousLinearMap.id ℝ Vec5 := by
    ext w i
    simp only [nativeReferenceChange_apply5,retractSection_initial_deriv S hx,tangentProj4CLM_apply,
      CompactT2HorizonShell3.tangentProj4,sub_add_cancel,ContinuousLinearMap.id_apply]
    exact congrArg (fun z : Vec5=>z i) (embed4_5_proj4 w)
  rw [nativeReferenceChangeMatrix5,he]
  ext i j
  simp [nativeFrameMatrix5,basisVec5,EuclideanSpace.single,Matrix.one_apply]

lemma retractSection_deriv_rotation5 (S : CompactT2HorizonShell3) (a b : ℝ)
    {X : Vec4} (hX : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ (retractSection S) (rotT2_4 a b X) (rotT2_4 a b w)=
      rotT2_4 a b (fderiv ℝ (retractSection S) X w) := by
  let R:=rotationCLM a b
  have hY : R X∈S.U_shell := by rw [show R X=rotT2_4 a b X from rotationCLM_apply _ _ _]; exact S.rot_invariant_shell a b hX
  have hd := (((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hY)).differentiableAt (by simp)).hasFDerivAt
  have h0 := (((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
  have hL:=hd.comp X R.hasFDerivAt
  have hR:=R.hasFDerivAt.comp X h0
  have he : retractSection S ∘ R=ᶠ[𝓝 X] R ∘ retractSection S := by
    filter_upwards [S.isOpen_shell.mem_nhds hX] with z hz
    change retractSection S (R z)=R (retractSection S z)
    simp only [R,rotationCLM_apply,retractSection_rot S hz]
  have h:=DFunLike.congr_fun ((hL.congr_of_eventuallyEq he.symm).unique hR) w
  simpa only [ContinuousLinearMap.comp_apply,R,rotationCLM_apply] using h

lemma nativeReferenceChange_rotation5 (S : CompactT2HorizonShell3) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) (w : Vec5) :
    nativeReferenceChangeCLM5 S (rotT2_5 a b x) (rotT2_5 a b w)=
      rotT2_5 a b (nativeReferenceChangeCLM5 S x w) := by
  rw [nativeReferenceChange_apply5,nativeReferenceChange_apply5]
  simp only [rotT2_5,proj4_embed4_5,embed4_5_zero,retractSection_deriv_rotation5 S a b hx,
    S.gradR4_rotT2_4 a b hx,rotT2_4_inner,rotT2_4_linear_add,rotT2_4_linear_smul]

lemma nativeReferenceChange_matrix_rotation5 (S : CompactT2HorizonShell3) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    let R:=nativeFrameMatrix5 (nativeRotationCLM5 a b)
    nativeReferenceChangeMatrix5 S (rotT2_5 a b x)*R=R*nativeReferenceChangeMatrix5 S x := by
  intro R
  unfold R nativeReferenceChangeMatrix5
  rw [←nativeFrameMatrix_mul5,←nativeFrameMatrix_mul5]
  congr 1
  ext w i
  simp only [ContinuousLinearMap.comp_apply,nativeRotationCLM_apply5]
  exact congrArg (fun z : Vec5=>z i) (nativeReferenceChange_rotation5 S a b hx w)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
