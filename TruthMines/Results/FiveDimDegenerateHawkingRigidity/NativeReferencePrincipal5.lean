/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceChange5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeRotation_jacobian5 (a b : ℝ) (x : Vec5) :
    jacobianMat5 (rotT2_5 a b) x=nativeFrameMatrix5 (nativeRotationCLM5 a b) := by
  have he : rotT2_5 a b=(nativeRotationCLM5 a b : Vec5→Vec5) :=
    funext fun z=>(nativeRotationCLM_apply5 a b z).symm
  rw [he]
  ext i j
  unfold jacobianMat5 Coordinate.jacobian Coordinate.partialAlong nativeFrameMatrix5
  change fderiv ℝ ((proj5CLM i : Vec5→ℝ) ∘ (nativeRotationCLM5 a b : Vec5→Vec5)) x (basisVec5 j)=_
  rw [fderiv_comp x (proj5CLM i).differentiableAt (nativeRotationCLM5 a b).differentiableAt,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv]
  rfl

/-- Actual tensorial endomorphism Lie derivative of a smooth
equivariant field; evaluated via the native torus flow. -/
lemma nativeEndomorphism_drift5 (S : CompactT2HorizonShell3) {A : Sym2Field5}
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun z=>A z i j) S.collarDomain5)
    (a b : ℝ)
    (hrot : ∀ t : ℝ,∀ x∈S.collarDomain5,
      A (rotT2_5 (a*t) (b*t) x)*jacobianMat5 (rotT2_5 (a*t) (b*t)) x=
        jacobianMat5 (rotT2_5 (a*t) (b*t)) x*A x)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeDirectionalMatrix5 (nativeTorusVector5 a b) A x=
      nativeVectorJacobian5 (nativeTorusVector5 a b) x*A x-
        A x*nativeVectorJacobian5 (nativeTorusVector5 a b) x := by
  let R:=fun t : ℝ=>rotT2_5 (a*t) (b*t)
  let J:=fun t : ℝ=>jacobianMat5 (R t) x
  let Z:=nativeTorusVector5 a b
  let L:=nativeVectorJacobian5 Z x
  let dA:=nativeDirectionalMatrix5 Z A x
  have hR0 : R 0 x=x := by simp [R,rotT2_5_zero]
  have hJ0 : J 0=1 := by
    unfold J R
    rw [jacobianMat5_rotT2_5_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hvel : HasDerivAt (fun t=>R t x) (Z x) 0 := by
    unfold Z R
    rw [nativeTorusVector_eq5]
    simpa only [mul_comm] using MeridianShear5.rotT2_5_path_deriv_zero a b x
  have hD (i j : Fin 5) : HasDerivAt (fun t=>A (R t x) i j) (dA i j) 0 := by
    have hd : DifferentiableAt ℝ (fun z=>A z i j) (R 0 x) := by
      rw [hR0]
      exact ((hA i j).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
    have he := hasDerivAt_comp_vec5 hd hvel
    rw [hR0] at he
    change HasDerivAt (fun t=>A (R t x) i j) _ 0 at he
    change HasDerivAt (fun t=>A (R t x) i j) (∑ k : Fin 5,Z x k*pderiv5 k (fun z=>A z i j) x) 0
    exact he
  have hJ (i j : Fin 5) : HasDerivAt (fun t=>J t i j) (L i j) 0 :=
    hasDerivAt_jacobian_rotT2_5_zero a b x i j
  ext i j
  have hleft := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun k _=>(hD i k).fun_mul (hJ k j)
  have hright := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun k _=>(hJ i k).mul_const (A x k j)
  have he : (fun t=>∑ k : Fin 5,A (R t x) i k*J t k j)=fun t=>∑ k : Fin 5,J t i k*A x k j := by
    funext t
    exact congrFun (congrFun (hrot t x hx) i) j
  rw [he] at hleft
  have h:=hleft.unique hright
  simp only [hR0,hJ0,Finset.sum_add_distrib] at h
  change (dA*(1 : Matrix (Fin 5) (Fin 5) ℝ)) i j+(A x*L) i j=(L*A x) i j at h
  rw [Matrix.mul_one] at h
  change dA i j=(L*A x-A x*L) i j
  rw [Matrix.sub_apply]
  linarith

lemma nativeReferenceChange_directional5 (S : CompactT2HorizonShell3) (a b : ℝ) {x : Vec5}
    (hx : x∈S.collarDomain5) :
    nativeDirectionalMatrix5 (nativeTorusVector5 a b) (nativeReferenceChangeMatrix5 S) x=
      nativeVectorJacobian5 (nativeTorusVector5 a b) x*nativeReferenceChangeMatrix5 S x-
        nativeReferenceChangeMatrix5 S x*nativeVectorJacobian5 (nativeTorusVector5 a b) x := by
  apply nativeEndomorphism_drift5 S (nativeReferenceChange_smooth5 S) a b _ hx
  intro t y hy
  rw [nativeRotation_jacobian5]
  exact nativeReferenceChange_matrix_rotation5 S (a*t) (b*t) hy

lemma nativeMatrixField_mul_smooth5 {U : Set Vec5} {A H : Sym2Field5}
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun z=>A z i j) U)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) U) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>(A z*H z) i j) U := by
  simp_rw [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _=>(hA i k).mul (hH k j)

lemma nativeDirectionalMatrix_mul5 {U : Set Vec5} (hu : IsOpen U) (Z : VecField5)
    {A H : Sym2Field5}
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun z=>A z i j) U)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) U)
    {x : Vec5} (hx : x∈U) :
    nativeDirectionalMatrix5 Z (fun z=>A z*H z) x=
      nativeDirectionalMatrix5 Z A x*H x+A x*nativeDirectionalMatrix5 Z H x := by
  unfold nativeDirectionalMatrix5
  simp_rw [matrixPderiv_mul5 hu hA hH hx,smul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul]

lemma nativeDirectionalMatrix_transpose5 (Z : VecField5) (A : Sym2Field5) (x : Vec5) :
    nativeDirectionalMatrix5 Z (fun z=>(A z).transpose) x=(nativeDirectionalMatrix5 Z A x).transpose := by
  ext i j
  rw [nativeDirectionalMatrix_apply5,Matrix.transpose_apply,nativeDirectionalMatrix_apply5]
  rfl

/-- The spatial product-coordinate change is a smooth true
endomorphism. Its torus equivariance removes all singular angular
differentiation of the change itself. -/
lemma nativeLieContravariant_reference5 {U : Set Vec5} (hu : IsOpen U) (Z : VecField5)
    {A H : Sym2Field5}
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun z=>A z i j) U)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) U)
    {x : Vec5} (hx : x∈U)
    (hEq : nativeDirectionalMatrix5 Z A x=
      nativeVectorJacobian5 Z x*A x-A x*nativeVectorJacobian5 Z x) :
    nativeLieContravariantMatrix5 Z (fun z=>A z*H z*(A z).transpose) x=
      A x*nativeLieContravariantMatrix5 Z H x*(A x).transpose := by
  unfold nativeLieContravariantMatrix5
  rw [nativeDirectionalMatrix_mul5 hu Z (A:=fun z=>A z*H z) (H:=fun z=>(A z).transpose) (nativeMatrixField_mul_smooth5 hA hH) (fun i j=>hA j i) hx,
    nativeDirectionalMatrix_mul5 hu Z hA hH hx,nativeDirectionalMatrix_transpose5,hEq]
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,add_mul,mul_sub,sub_mul,Matrix.mul_assoc]
  abel

def nativeReferencePrincipal5 (S : CompactT2HorizonShell3) (H : Sym2Field5) (x : Vec5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  nativeReferenceChangeMatrix5 S x*H x*(nativeReferenceChangeMatrix5 S x).transpose

lemma nativeReferencePrincipal_smooth5 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeReferencePrincipal5 S H z i j) S.collarDomain5 :=
  nativeMatrixField_mul_smooth5 (nativeMatrixField_mul_smooth5 (nativeReferenceChange_smooth5 S) hH)
    (fun i j=>nativeReferenceChange_smooth5 S j i) i j

lemma nativeReferencePrincipal_horizon5 (S : CompactT2HorizonShell3) (H : Sym2Field5)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    nativeReferencePrincipal5 S H x=H x := by
  unfold nativeReferencePrincipal5
  rw [nativeReferenceChange_horizon5 S hx,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

lemma nativeReferencePrincipal_lie_flat5 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (a b : ℝ)
    (hF : ∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H z i j)) (i j : Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>nativeLieContravariantMatrix5 (nativeTorusVector5 a b) (nativeReferencePrincipal5 S H) z i j) := by
  let A:=nativeReferenceChangeMatrix5 S
  let F:=fun z=>nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H z
  have hA:=nativeReferenceChange_smooth5 S
  have h0 : AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>(A z*F z*(A z).transpose) i j) := by
    change AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>∑ k : Fin 5,(∑ l : Fin 5,A z i l*F z l k)*A z j k)
    apply AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ
    intro k _
    apply AmbientFlat5.mul_right S.isOpen_collarDomain5 (fun _ h=>h.1) _ (hA j k)
    apply AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ
    intro l _
    exact (hF l k).mul_left S.isOpen_collarDomain5 (fun _ h=>h.1) (hA i l)
  apply h0.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro x hx
  have he:=nativeLieContravariant_reference5 S.isOpen_collarDomain5 (nativeTorusVector5 a b)
    hA hH hx (nativeReferenceChange_directional5 S a b hx)
  exact (congrFun (congrFun he i) j).symm

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
