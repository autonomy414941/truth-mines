/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostStationarity5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

def nativeVectorJacobian5 (Z : VecField5) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>pderiv5 j (fun z=>Z z i) x

def nativeDirectionalMatrix5 (Z : VecField5) (M : Sym2Field5) (x : Vec5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  ∑ a : Fin 5,Z x a • matrixPderiv5 a M x

def nativeLieCovariantMatrix5 (Z : VecField5) (M : Sym2Field5) (x : Vec5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  nativeDirectionalMatrix5 Z M x+(nativeVectorJacobian5 Z x).transpose*M x+M x*nativeVectorJacobian5 Z x

def nativeLieContravariantMatrix5 (Z : VecField5) (M : Sym2Field5) (x : Vec5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  nativeDirectionalMatrix5 Z M x-nativeVectorJacobian5 Z x*M x-M x*(nativeVectorJacobian5 Z x).transpose

lemma nativeLieCovariantMatrix_apply5 (Z : VecField5) (M : Sym2Field5) (x : Vec5) (i j : Fin 5) :
    nativeLieCovariantMatrix5 Z M x i j=lieDerivMetric5 Z M x i j := by
  unfold nativeLieCovariantMatrix5 nativeDirectionalMatrix5
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
  unfold nativeVectorJacobian5 matrixPderiv5 lieDerivMetric5
  have he : (∑ a : Fin 5,pderiv5 i (fun z=>Z z a) x*M x a j)=
    ∑ a : Fin 5,M x a j*pderiv5 i (fun z=>Z z a) x := Finset.sum_congr rfl fun a _=>mul_comm _ _
  rw [he]

lemma nativeDirectionalMatrix_inv5 {U : Set Vec5} (hu : IsOpen U) (Z : VecField5)
    {M : Sym2Field5} (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) U)
    (hd : ∀ z∈U,(M z).det≠0) {x : Vec5} (hx : x∈U) :
    nativeDirectionalMatrix5 Z (fun z=>(M z)⁻¹) x=
      -((M x)⁻¹*nativeDirectionalMatrix5 Z M x*(M x)⁻¹) := by
  unfold nativeDirectionalMatrix5
  simp_rw [matrixPderiv_inv5 hu hM hd hx,smul_neg,Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _=>by rw [Matrix.mul_smul,Matrix.smul_mul]

/-- The native Lie derivative of the true contravariant inverse is
minus the corresponding sandwich of the covariant Lie derivative. -/
theorem nativeLieContravariant_inv5 {U : Set Vec5} (hu : IsOpen U) (Z : VecField5)
    {M : Sym2Field5} (hM : ∀ i j,ContDiffOn ℝ ∞ (fun z=>M z i j) U)
    (hd : ∀ z∈U,(M z).det≠0) {x : Vec5} (hx : x∈U) :
    nativeLieContravariantMatrix5 Z (fun z=>(M z)⁻¹) x=
      -((M x)⁻¹*nativeLieCovariantMatrix5 Z M x*(M x)⁻¹) := by
  unfold nativeLieContravariantMatrix5 nativeLieCovariantMatrix5
  rw [nativeDirectionalMatrix_inv5 hu Z hM hd hx]
  simp only [mul_add,add_mul]
  have h₁ : (M x)⁻¹*((nativeVectorJacobian5 Z x).transpose*M x)*(M x)⁻¹=
      (M x)⁻¹*(nativeVectorJacobian5 Z x).transpose := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd x hx)),
      Matrix.mul_one]
  have h₂ : (M x)⁻¹*(M x*nativeVectorJacobian5 Z x)*(M x)⁻¹=
      nativeVectorJacobian5 Z x*(M x)⁻¹ := by
    rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd x hx)),Matrix.one_mul]
  rw [h₁,h₂]
  abel

/-- Exact stationary relation for the contravariant boosted metric
throughout the collar: its torus Lie derivative is the negative
generator-time derivative, and is therefore flat. -/
theorem nativeBoostInverse_torusLie_flat5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    (i j : Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun x=>nativeLieContravariantMatrix5 (fun z=>Ω₁ • torusGen1_5 z+Ω₂ • torusGen2_5 z)
        (fun z=>(nativeBoostMetricExtension5 S g A B z)⁻¹) x i j) := by
  let M:=nativeBoostMetricExtension5 S g A B
  let Z:VecField5:=fun z=>Ω₁ • torusGen1_5 z+Ω₂ • torusGen2_5 z
  have hs:=nativeBoostMetricExtension_smooth5 D hAs hBs
  have hd : ∀ z∈S.collarDomain5,(M z).det≠0 := fun z hz=>by
    unfold M
    rw [nativeBoostMetricExtension_det5 D hAs hBs hA hB hz]
    exact mul_ne_zero (pow_ne_zero _ (collingFactor5_pos S g z).ne') (D.vacuum.lorentzian z hz).det_neg.ne
  have hCov (x : Vec5) (hx : x∈S.collarDomain5) : nativeLieCovariantMatrix5 Z M x= -matrixPderiv5 0 M x := by
    ext i j
    rw [nativeLieCovariantMatrix_apply5]
    exact stationary_generator_metric_relation5 hs
      (fun t z hz=>nativeBoostMetricExtension_stationary5 D hAs hBs hA hB t hz) hx i j
  have hInv (x : Vec5) (hx : x∈S.collarDomain5) :
      nativeLieContravariantMatrix5 Z (fun z=>(M z)⁻¹) x= -matrixPderiv5 0 (fun z=>(M z)⁻¹) x := by
    rw [nativeLieContravariant_inv5 S.isOpen_collarDomain5 Z hs hd hx,hCov x hx,
      matrixPderiv_inv5 S.isOpen_collarDomain5 hs hd hx]
    simp only [Matrix.mul_neg,Matrix.neg_mul,M]
  have hF := (nativeBoostMetricExtension_inverse_timeFlat5 D hAs hBs hA hB i j).flat
  apply (hF.mul_left S.isOpen_collarDomain5 (fun _ h=>h.1) (contDiffOn_const (c:=(-1:ℝ)))).congr_on
    S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro z hz
  have h := congrFun (congrFun (hInv z hz) i) j
  change nativeLieContravariantMatrix5 Z (fun z=>(M z)⁻¹) z i j=
    -pderiv5 0 (fun z=>(M z)⁻¹ i j) z at h
  change -1*pderiv5 0 (fun z=>(M z)⁻¹ i j) z=nativeLieContravariantMatrix5 Z (fun z=>(M z)⁻¹) z i j
  rw [h]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
