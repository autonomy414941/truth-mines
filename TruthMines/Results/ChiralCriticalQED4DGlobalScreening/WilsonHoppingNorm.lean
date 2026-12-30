/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionLinkRepresentation
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ZeroModeShiftCoulombAndLowerBound
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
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
  Matrix.diagonal (fun x ↦ U (x,μ)) * (noncompactShiftEquiv μ).permMatrix ℂ

theorem weightedForwardSite_apply (U : Link4D L → ℂ) (μ : Fin 4) (x y : Site4D L) :
    weightedForwardSite U μ x y = if y = shiftSite x μ then U (x,μ) else 0 := by
  rw [weightedForwardSite,Matrix.diagonal_mul]
  by_cases h : y = shiftSite x μ
  · subst y
    simp [PEquiv.toMatrix,Equiv.toPEquiv_apply,noncompactShiftEquiv]
  · simp [PEquiv.toMatrix,Equiv.toPEquiv_apply,noncompactShiftEquiv,h,Ne.symm h]

theorem weightedForwardSite_conjTranspose_mul (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) (μ : Fin 4) :
    (weightedForwardSite U μ)ᴴ * weightedForwardSite U μ = 1 := by
  let σ := noncompactShiftEquiv (L := L) μ
  let d : Matrix (Site4D L) (Site4D L) ℂ := Matrix.diagonal fun x ↦ U (x,μ)
  have hD : dᴴ*d=1 := by
    simp only [d,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases h : x = y
    · subst y; simp [hU]
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  change (d * σ.permMatrix ℂ)ᴴ * (d * σ.permMatrix ℂ) = 1
  calc
    _ = (σ.permMatrix ℂ)ᴴ * (dᴴ*d) * σ.permMatrix ℂ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hD, Matrix.mul_one, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
        mul_inv_cancel, Matrix.permMatrix_one]

theorem weightedForwardSite_mul_conjTranspose (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) (μ : Fin 4) :
    weightedForwardSite U μ * (weightedForwardSite U μ)ᴴ = 1 := by
  exact Matrix.mul_eq_one_comm.mp (weightedForwardSite_conjTranspose_mul U hU μ)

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
  simp only [wilsonLinkMatrix, wilsonHopping, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 2
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [wilsonAxialHopping,Matrix.add_apply,Matrix.kronecker_apply,
    Matrix.conjTranspose_apply,weightedForwardSite_apply,star_ite,star_zero]
  split_ifs <;> ring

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
    Matrix.conjTranspose_one,Matrix.conjTranspose_sub,hγ,Matrix.conjTranspose_conjTranspose,
    add_mul,mul_add,← Matrix.mul_kronecker_mul,hN,hN',h₁,h₂,
    Matrix.kronecker_zero,add_zero,zero_add,← Matrix.kronecker_add]
  have hsum : (1+γ)*(1+γ)+(1-γ)*(1-γ) = 4 := by
    calc
      _ = 2+2*(γ*γ) := by noncomm_ring
      _ = 4 := by rw [hγsq,mul_one]; norm_num
  rw [hsum]
  simpa using (Matrix.natCast_kronecker_natCast
    (α := ℂ) (m := Site4D L) (n := Fin 4) 1 4)

theorem wilsonAxialHopping_norm_le (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p) * U p = 1) (μ : Fin 4) :
    ‖wilsonAxialHopping U μ‖ ≤ 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (wilsonAxialHopping U μ)
  rw [wilsonAxialHopping_gram U hU μ] at h
  have h₄ : ‖(4 : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ)‖ ≤ 4 := by
    have hs := norm_smul (4 : ℂ) (1 : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ)
    simpa [Algebra.smul_def] using hs.le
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
