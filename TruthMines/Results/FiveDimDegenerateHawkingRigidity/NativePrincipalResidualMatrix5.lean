/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMultiplierMetricBounds5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonRellichCoercivity5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

def nativePrincipalResidualMatrix5 (M E L : Matrix (Fin 5) (Fin 5) ℝ) (b j : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  (1/2:ℝ) • E+(j/2+b) • M-M.transpose*L

def nativeRellichRemainderMatrix5 (Hrad c₀ : ℝ) (n : Fin 5→ℝ)
    (error : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>((if i=0 then Hrad else 0)-c₀*n i)*(if j=0 then 1 else 0)+error i j

def nativeMultiplierCommErrorMatrix4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (Ω₁ Ω₂ : ℝ)
    (H : Sym2Field5) (X : Vec4) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>Fin.cases (nativeMultiplierTimeError4 S g Ω₁ Ω₂ H X j)
    (fun i=>nativeMultiplierSpatialCommError4 S g H i j X) i

lemma nativePrincipalResidualMatrix_apply5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M P L : Matrix (Fin 5) (Fin 5) ℝ) (z : Fin 5→E) (b j : ℝ) :
    ∑ i,∑ k,nativePrincipalResidualMatrix5 M P L b j i k*⟪z i,z k⟫_ℝ=
      (1/2:ℝ)*(∑ i,∑ k,P i k*⟪z i,z k⟫_ℝ)+(j/2+b)*(∑ i,⟪∑ k,M i k • z k,z i⟫_ℝ)-
      ∑ i,⟪∑ k,M i k • z k,∑ k,L i k • z k⟫_ℝ := by
  have he (i k : Fin 5) :
      nativePrincipalResidualMatrix5 M P L b j i k*⟪z i,z k⟫_ℝ=
      (1/2:ℝ)*(P i k*⟪z i,z k⟫_ℝ)+(j/2+b)*(M i k*⟪z k,z i⟫_ℝ)-
      (M.transpose*L) i k*⟪z i,z k⟫_ℝ := by
    unfold nativePrincipalResidualMatrix5
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    rw [real_inner_comm (z k) (z i)]
    ring
  have h2 : (∑ i : Fin 5,∑ k : Fin 5,(M.transpose*L) i k*⟪z i,z k⟫_ℝ)=
      ∑ i : Fin 5,⟪∑ l : Fin 5,M i l • z l,∑ k : Fin 5,L i k • z k⟫_ℝ := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    calc
      _ = ∑ i : Fin 5,∑ l : Fin 5,∑ k : Fin 5,M l i*L l k*⟪z i,z k⟫_ℝ :=
        Finset.sum_congr rfl fun i _=>Finset.sum_comm
      _ = ∑ l : Fin 5,∑ i : Fin 5,∑ k : Fin 5,M l i*L l k*⟪z i,z k⟫_ℝ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _=>by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun k _=>by ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [h2]
  simp only [sum_inner,real_inner_smul_left]

lemma nativePrincipalRellich_rotation_cancel5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M J K P L : Matrix (Fin 5) (Fin 5) ℝ) (z : Fin 5→E) (comm : Fin 5→E)
    (a p b j : ℝ)
    (hM : ∀ i k,M i k=M k i) (hJ : ∀ i k,J i k= -J k i) (hK : ∀ i k,K i k= -K k i)
    (hc : ∀ i,comm i=a • (∑ k,J i k • z k)+p • (∑ k,K i k • z k)+∑ k,L i k • z k) :
    (1/2:ℝ)*(∑ i,∑ k,(-a*(J*M-M*J) i k-p*(K*M-M*K) i k+P i k)*⟪z i,z k⟫_ℝ)+
      (j/2+b)*(∑ i,⟪∑ k,M i k • z k,z i⟫_ℝ)-∑ i,⟪∑ k,M i k • z k,comm i⟫_ℝ=
    ∑ i,∑ k,nativePrincipalResidualMatrix5 M P L b j i k*⟪z i,z k⟫_ℝ := by
  rw [nativePrincipalResidualMatrix_apply5]
  have h1:=nativeDerivativeIndexRotation_cancel M J z hM hJ
  have h2:=nativeDerivativeIndexRotation_cancel M K z hM hK
  simp only [hc,inner_add_right,real_inner_smul_right,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,←Finset.mul_sum]
  have he (R : Matrix (Fin 5) (Fin 5) ℝ) (i k : Fin 5) :
      (R*M-M*R) i k=∑ l,(R i l*M l k-M i l*R l k) := by
    simp [Matrix.sub_apply,Matrix.mul_apply,Finset.sum_sub_distrib]
  simp only [he]
  linarith only [congrArg (fun y : ℝ=>a*y) h1,congrArg (fun y : ℝ=>p*y) h2]

lemma nativePrincipalQuadratic_small5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M M₀ : Matrix (Fin 5) (Fin 5) ℝ) (z : Fin 5→E) {C r : ℝ}
    (hC : 0≤C) (hr : 0≤r) (h : ∀ i j,|M i j-M₀ i j|≤C*r) :
    |(∑ i,∑ j,M i j*⟪z i,z j⟫_ℝ)-(∑ i,∑ j,M₀ i j*⟪z i,z j⟫_ℝ)|≤
      5*C*r*(∑ i,‖z i‖^2) := by
  rw [←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib,←sub_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hpair (i j : Fin 5) :
      |(M i j-M₀ i j)*⟪z i,z j⟫_ℝ|≤C*r*((‖z i‖^2+‖z j‖^2)/2) := by
    rw [abs_mul]
    have hi : |⟪z i,z j⟫_ℝ|≤(‖z i‖^2+‖z j‖^2)/2 := by
      have h' := abs_real_inner_le_norm (z i) (z j)
      nlinarith only [h',sq_nonneg (‖z i‖-‖z j‖)]
    exact mul_le_mul (h i j) hi (abs_nonneg _) (mul_nonneg hC hr)
  calc
    _≤∑ i : Fin 5,∑ j : Fin 5,|(M i j-M₀ i j)*⟪z i,z j⟫_ℝ| :=
      Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _≤∑ i : Fin 5,∑ j : Fin 5,C*r*((‖z i‖^2+‖z j‖^2)/2) :=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hpair i j
    _=_ := by
      simp only [Fin.sum_univ_five]
      ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

