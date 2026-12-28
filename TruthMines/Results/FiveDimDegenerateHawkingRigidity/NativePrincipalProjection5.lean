/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeContravariantLie5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRetractionDrift5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativeZeroTimeProjection5 (x : Vec5) : Vec5 := embed4_5 0 (proj4 x)

def nativeSectionProjection5 (S : CompactT2HorizonShell3) (x : Vec5) : Vec5 :=
  embed4_5 0 (retractSection S (proj4 x))

lemma nativeZeroTimeProjection_smooth5 : ContDiff ℝ ∞ nativeZeroTimeProjection5 :=
  embedSection_smooth.comp contDiff_proj4

lemma nativeZeroTimeProjection_maps5 (S : CompactT2HorizonShell3) :
    MapsTo nativeZeroTimeProjection5 S.collarDomain5 S.collarDomain5 :=
  fun _ hx=>embedSection_maps S hx

lemma nativeZeroTimeProjection_horizon5 (S : CompactT2HorizonShell3) :
    MapsTo nativeZeroTimeProjection5 S.horizonSet5 S.horizonSet5 := by
  intro x hx
  change proj4 (embed4_5 0 (proj4 x))∈S.U_shell ∧ S.r_fn (proj4 (embed4_5 0 (proj4 x)))=0
  rw [proj4_embed4_5]
  exact hx

lemma nativeSectionProjection_smooth5 (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ ∞ (nativeSectionProjection5 S) S.collarDomain5 :=
  embedSection_smooth.comp_contDiffOn ((retractSection_smooth S).comp contDiff_proj4.contDiffOn fun _ hx=>hx)

lemma nativeSectionProjection_horizon5 (S : CompactT2HorizonShell3) :
    MapsTo (nativeSectionProjection5 S) S.collarDomain5 S.horizonSet5 := by
  intro x hx
  change proj4 (embed4_5 0 (retractSection S (proj4 x)))∈S.U_shell ∧
    S.r_fn (proj4 (embed4_5 0 (retractSection S (proj4 x))))=0
  rw [proj4_embed4_5]
  exact retractSection_mem S hx

lemma nativeSectionProjection_maps5 (S : CompactT2HorizonShell3) :
    MapsTo (nativeSectionProjection5 S) S.collarDomain5 S.collarDomain5 :=
  fun _ hx=>(nativeSectionProjection_horizon5 S hx).1

lemma nativeSectionProjection_horizon_eq5 (S : CompactT2HorizonShell3) {x : Vec5} (hx : x∈S.horizonSet5) :
    nativeSectionProjection5 S x=nativeZeroTimeProjection5 x := by
  unfold nativeSectionProjection5 nativeZeroTimeProjection5 retractSection
  rw [hx.2,zero_smul,sub_zero]

lemma nativeZeroTimeProjection_eq5 {x : Vec5} (ht : x 0=0) : nativeZeroTimeProjection5 x=x := by
  unfold nativeZeroTimeProjection5
  rw [←ht,embed4_5_proj4]

def nativeTorusVector5 (a b : ℝ) : VecField5 := fun z=>a • torusGen1_5 z+b • torusGen2_5 z

lemma nativeTorusVector_eq5 (a b : ℝ) (x : Vec5) :
    nativeTorusVector5 a b x=embed4_5 0 (stationaryTorusGen4 a b (proj4 x)) := by
  ext i; fin_cases i <;> simp [nativeTorusVector5,torusGen1_5,torusGen2_5,stationaryTorusGen4,embed4_5,mkVec5,mkVec4,proj4]

lemma nativeTorusVectorJacobian_const5 (a b : ℝ) (x y : Vec5) :
    nativeVectorJacobian5 (nativeTorusVector5 a b) x=nativeVectorJacobian5 (nativeTorusVector5 a b) y := by
  change (Matrix.of fun i j=>pderiv5 j (fun z=>nativeTorusVector5 a b z i) x)=
    (Matrix.of fun i j=>pderiv5 j (fun z=>nativeTorusVector5 a b z i) y)
  unfold nativeTorusVector5
  rw [pderiv5_torusLinComb_eq,pderiv5_torusLinComb_eq]

lemma nativeZeroTimeProjection_drift5 (a b : ℝ) (x : Vec5) :
    fderiv ℝ nativeZeroTimeProjection5 x (nativeTorusVector5 a b x)=
      nativeTorusVector5 a b (nativeZeroTimeProjection5 x) := by
  have he : nativeZeroTimeProjection5=(embed04CLM.comp spatialProj45CLM : Vec5→L[ℝ] Vec5) := by
    funext z
    simp [nativeZeroTimeProjection5,ContinuousLinearMap.comp_apply,spatialProj45CLM_apply,embed04CLM_apply]
  rw [he,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,nativeTorusVector_eq5,nativeTorusVector_eq5]
  simp [spatialProj45CLM_apply,embed04CLM_apply,proj4_embed4_5]

lemma nativeSectionProjection_drift5 (S : CompactT2HorizonShell3) {x : Vec5} (hx : x∈S.collarDomain5)
    (a b : ℝ) :
    fderiv ℝ (nativeSectionProjection5 S) x (nativeTorusVector5 a b x)=
      nativeTorusVector5 a b (nativeSectionProjection5 S x) := by
  have hR : DifferentiableAt ℝ (retractSection S) (proj4 x) :=
    ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hP : proj4=(spatialProj45CLM : Vec5→Vec4) := funext fun z=>(spatialProj45CLM_apply z).symm
  unfold nativeSectionProjection5
  rw [show (fun z=>embed4_5 0 (retractSection S (proj4 z)))=
    ((embed04CLM : Vec4→Vec5) ∘ retractSection S ∘ proj4) from funext fun z=>(embed04CLM_apply _).symm]
  have hR' : DifferentiableAt ℝ (retractSection S) (spatialProj45CLM x) := by
    simpa only [spatialProj45CLM_apply] using hR
  have hD := (embed04CLM.hasFDerivAt.comp x (hR'.hasFDerivAt.comp x spatialProj45CLM.hasFDerivAt)).fderiv
  rw [hP,hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,nativeTorusVector_eq5]
  simp only [spatialProj45CLM_apply,proj4_embed4_5,embed04CLM_apply]
  rw [retractSection_drift S hx a b,nativeTorusVector_eq5,proj4_embed4_5]

lemma nativeDirectionalMatrix_apply5 (Z : VecField5) (M : Sym2Field5) (x : Vec5) (i j : Fin 5) :
    nativeDirectionalMatrix5 Z M x i j=fderiv ℝ (fun z=>M z i j) x (Z x) := by
  unfold nativeDirectionalMatrix5
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,matrixPderiv5,pderiv5,Coordinate.partialAlong]
  conv_rhs=>rw [vec5_eq_sum_proj_basis (Z x),map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

lemma nativeLieContravariant_comp5 {U V : Set Vec5} (hu : IsOpen U) (hv : IsOpen V)
    {F : Vec5→Vec5} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {M : Sym2Field5} (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) V)
    (a b : ℝ) {x : Vec5} (hx : x∈U)
    (he : fderiv ℝ F x (nativeTorusVector5 a b x)=nativeTorusVector5 a b (F x)) :
    nativeLieContravariantMatrix5 (nativeTorusVector5 a b) (M ∘ F) x=
      nativeLieContravariantMatrix5 (nativeTorusVector5 a b) M (F x) := by
  have hfd := (hf.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hdir : nativeDirectionalMatrix5 (nativeTorusVector5 a b) (M ∘ F) x=
      nativeDirectionalMatrix5 (nativeTorusVector5 a b) M (F x) := by
    ext i j
    rw [nativeDirectionalMatrix_apply5,nativeDirectionalMatrix_apply5]
    change fderiv ℝ ((fun z=>M z i j) ∘ F) x (nativeTorusVector5 a b x)=_
    have hd := ((hM i j).contDiffAt (hv.mem_nhds (hm hx))).differentiableAt (by simp)
    rw [fderiv_comp x hd hfd,ContinuousLinearMap.comp_apply,he]
  unfold nativeLieContravariantMatrix5
  rw [hdir,nativeTorusVectorJacobian_const5 a b x (F x)]
  rfl

lemma nativeLieContravariant_sub5 (Z : VecField5) {U : Set Vec5} (hu : IsOpen U)
    {M N : Sym2Field5} (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) U)
    (hN : ∀ i j,ContDiffOn ℝ ∞ (fun z=>N z i j) U) {x : Vec5} (hx : x∈U) :
    nativeLieContravariantMatrix5 Z (fun z=>M z-N z) x=
      nativeLieContravariantMatrix5 Z M x-nativeLieContravariantMatrix5 Z N x := by
  have hd : nativeDirectionalMatrix5 Z (fun z=>M z-N z) x=
      nativeDirectionalMatrix5 Z M x-nativeDirectionalMatrix5 Z N x := by
    ext i j
    rw [Matrix.sub_apply,nativeDirectionalMatrix_apply5,nativeDirectionalMatrix_apply5,nativeDirectionalMatrix_apply5]
    have hm := ((hM i j).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    have hn := ((hN i j).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun z=>M z i j-N z i j) x (Z x)=_
    rw [fderiv_fun_sub hm hn,_root_.sub_apply]
  unfold nativeLieContravariantMatrix5
  rw [hd,mul_sub,sub_mul]
  abel

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
