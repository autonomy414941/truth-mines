/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionLinkRepresentation
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ZeroModeShiftCoulombAndLowerBound
import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact Wilson hopping norm on arbitrary unitary link fields

The native weighted site permutation is unitary. Orthogonality of the
two actual Clifford projections makes each axial Wilson hopping
matrix twice a unitary operator, before any sum over axes. Thus the
full hopping bound is eight, not a row-wise bound depending on the
spin representation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Matrix Finset
open scoped Matrix Kronecker Matrix.Norms.L2Operator ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The actual unit-link-weighted forward site shift. -/
def weightedForwardSite (U : Link4D L → ℂ) (μ : Fin 4) :
    Matrix (Site4D L) (Site4D L) ℂ :=
  Matrix.diagonal (fun x ↦ U (x,μ)) * Equiv.Perm.permMatrix ℂ (noncompactShiftEquiv (L := L) μ)

theorem weightedForwardSite_apply (U : Link4D L → ℂ) (μ : Fin 4) (x y : Site4D L) :
    weightedForwardSite U μ x y = if y = shiftSite x μ then U (x,μ) else 0 := by
  rw [weightedForwardSite,Matrix.diagonal_mul]
  by_cases h : y = shiftSite x μ
  · subst y
    simp [Equiv.toPEquiv_apply,noncompactShiftEquiv]
  · simp [Equiv.toPEquiv_apply,noncompactShiftEquiv,h,Ne.symm h]

theorem weightedForwardSite_conjTranspose_mul (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) (μ : Fin 4) :
    (weightedForwardSite U μ)ᴴ * weightedForwardSite U μ = 1 := by
  let σ : Equiv.Perm (Site4D L) := noncompactShiftEquiv (L := L) μ
  let d : Matrix (Site4D L) (Site4D L) ℂ := Matrix.diagonal fun x ↦ U (x,μ)
  have hD : dᴴ*d=1 := by
    simp only [d,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases h : x = y
    · subst y; simpa using hU (x,μ)
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  change (d * (Equiv.Perm.permMatrix ℂ σ))ᴴ * (d * (Equiv.Perm.permMatrix ℂ σ)) = 1
  calc
    _ = ((Equiv.Perm.permMatrix ℂ σ))ᴴ * (dᴴ*d) * (Equiv.Perm.permMatrix ℂ σ) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hD, Matrix.mul_one, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
        mul_inv_cancel, Matrix.permMatrix_one]

theorem weightedForwardSite_mul_conjTranspose (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) (μ : Fin 4) :
    weightedForwardSite U μ * (weightedForwardSite U μ)ᴴ = 1 := by
  let σ : Equiv.Perm (Site4D L) := noncompactShiftEquiv (L := L) μ
  let d : Matrix (Site4D L) (Site4D L) ℂ := Matrix.diagonal fun x ↦ U (x,μ)
  have hD : d*dᴴ=1 := by
    simp only [d,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases h : x = y
    · subst y
      simpa [mul_comm] using hU (x,μ)
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  change (d * (Equiv.Perm.permMatrix ℂ σ)) * (d * (Equiv.Perm.permMatrix ℂ σ))ᴴ = 1
  have hP : (Equiv.Perm.permMatrix ℂ σ) * ((Equiv.Perm.permMatrix ℂ σ))ᴴ = 1 := by
    rw [Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one]
  calc
    _ = d*((Equiv.Perm.permMatrix ℂ σ)*((Equiv.Perm.permMatrix ℂ σ))ᴴ)*dᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hP,Matrix.mul_one,hD]

/-- The true axial hopping block in the frozen Wilson operator. -/
def wilsonAxialHopping (U : Link4D L → ℂ) (μ : Fin 4) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  weightedForwardSite U μ ⊗ₖ (1 + euclideanGamma μ) +
    (weightedForwardSite U μ)ᴴ ⊗ₖ (1 - euclideanGamma μ)

def wilsonHopping (U : Link4D L → ℂ) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  ∑ μ : Fin 4, wilsonAxialHopping U μ

theorem wilsonLinkMatrix_eq_hopping (κ : ℝ) (U : Link4D L → ℂ) :
    wilsonLinkMatrix κ U = 1 - (κ : ℂ) • wilsonHopping U := by
  ext p q
  rcases p with ⟨x,i⟩
  rcases q with ⟨y,j⟩
  simp only [wilsonLinkMatrix, wilsonHopping, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [wilsonAxialHopping,Matrix.add_apply,Matrix.kronecker_apply,
    Matrix.conjTranspose_apply,weightedForwardSite_apply]
  by_cases h : y=shiftSite x μ
  · by_cases h' : x=shiftSite y μ
    · simp only [ite_eq_left h,ite_eq_left h',Matrix.sub_apply,Matrix.one_apply]
    · simp only [ite_eq_left h,ite_eq_right h',star_zero,zero_mul,add_zero]
  · by_cases h' : x=shiftSite y μ
    · simp only [ite_eq_right h,ite_eq_left h',Matrix.sub_apply,Matrix.one_apply,zero_mul,zero_add]
    · simp only [ite_eq_right h,ite_eq_right h',star_zero,zero_mul,zero_add]

theorem wilsonAxialHopping_gram (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) (μ : Fin 4) :
    (wilsonAxialHopping U μ)ᴴ * wilsonAxialHopping U μ = 4 := by
  let γ := euclideanGamma μ
  let N := weightedForwardSite U μ
  have hγ : γᴴ=γ := euclideanGamma_conjTranspose μ
  have hγsq : γ*γ=1 := euclideanGamma_square μ
  have hN : Nᴴ*N=1 := weightedForwardSite_conjTranspose_mul U hU μ
  have hN' : N*Nᴴ=1 := weightedForwardSite_mul_conjTranspose U hU μ
  have h₁ : (1+γ)*(1-γ)=0 := by
    calc
      _ = 1-γ*γ := by noncomm_ring
      _ = 0 := by rw [hγsq,sub_self]
  have h₂ : (1-γ)*(1+γ)=0 := by
    calc
      _ = 1-γ*γ := by noncomm_ring
      _ = 0 := by rw [hγsq,sub_self]
  change (N ⊗ₖ (1+γ) + Nᴴ ⊗ₖ (1-γ))ᴴ *
    (N ⊗ₖ (1+γ) + Nᴴ ⊗ₖ (1-γ)) = _
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_sub,hγ,Matrix.conjTranspose_conjTranspose]
  have hsum : (1+γ)*(1+γ)+(1-γ)*(1-γ) = 4 := by
    calc
      _ = (1+1)+(γ*γ+γ*γ) := by noncomm_ring
      _ = 4 := by rw [hγsq]; norm_num
  calc
    _ = (Nᴴ ⊗ₖ (1+γ))*(N ⊗ₖ (1+γ)) +
        (Nᴴ ⊗ₖ (1+γ))*(Nᴴ ⊗ₖ (1-γ)) +
        (N ⊗ₖ (1-γ))*(N ⊗ₖ (1+γ)) +
        (N ⊗ₖ (1-γ))*(Nᴴ ⊗ₖ (1-γ)) := by noncomm_ring
    _ = (1 : Matrix (Site4D L) (Site4D L) ℂ) ⊗ₖ (4 : Matrix (Fin 4) (Fin 4) ℂ) := by
      simp only [← Matrix.mul_kronecker_mul,hN,hN',h₁,h₂,Matrix.kronecker_zero,add_zero,
        ← Matrix.kronecker_add,hsum]
    _ = _ := by
      simpa using (Matrix.natCast_kronecker_natCast
        (α := ℂ) (m := Site4D L) (n := Fin 4) 1 4)

theorem wilsonAxialHopping_norm_le (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) (μ : Fin 4) :
    ‖wilsonAxialHopping U μ‖ ≤ 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (wilsonAxialHopping U μ)
  rw [wilsonAxialHopping_gram U hU μ] at h
  have h₄ : ‖(4 : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ)‖ ≤ 4 := by
    have he : (4 : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ) =
        (4 : ℂ) • 1 := by rw [Algebra.smul_def,mul_one,map_ofNat]
    rw [he,norm_smul,norm_one]
    norm_num
  nlinarith [norm_nonneg (wilsonAxialHopping U μ)]

/-- The uniform all-field Wilson hopping norm. -/
theorem wilsonHopping_norm_le (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) :
    ‖wilsonHopping U‖ ≤ 8 := by
  calc
    _ ≤ ∑ μ : Fin 4, ‖wilsonAxialHopping U μ‖ := norm_sum_le _ _
    _ ≤ ∑ _μ : Fin 4, (2 : ℝ) := Finset.sum_le_sum fun μ _ ↦ wilsonAxialHopping_norm_le U hU μ
    _ = 8 := by norm_num

theorem wilsonLinkMatrix_norm_le (κ : ℝ) (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) :
    ‖wilsonLinkMatrix κ U‖ ≤ 1+8*|κ| := by
  rw [wilsonLinkMatrix_eq_hopping]
  calc
    _ ≤ ‖(1 : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ)‖ +
        ‖(κ : ℂ) • wilsonHopping U‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_one,norm_smul,Complex.norm_real,Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left (wilsonHopping_norm_le U hU) (abs_nonneg κ)]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
