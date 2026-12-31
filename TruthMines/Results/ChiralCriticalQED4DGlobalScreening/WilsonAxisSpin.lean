/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionLinkRepresentation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact spin basis at the selected Wilson reflection axis

A scalar multiple of the sum of two anticommuting gamma involutions
gives an explicit similarity sending the selected gamma matrix to
the specified diagonal gamma zero. The entire Clifford algebra and
Hermiticity are preserved. No abstract choice of spin basis is used.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Matrix
open scoped Matrix BigOperators

/-- Explicit spin change (a common scalar is immaterial to
similarity). -/
def axisSpinChange (α : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  if α = 0 then 1 else euclideanGamma α + euclideanGamma 0

def axisSpinChangeInv (α : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  if α = 0 then 1 else (2 : ℂ)⁻¹ • axisSpinChange α

private theorem gammaSum_square (α : Fin 4) (h : α ≠ 0) :
    (euclideanGamma α + euclideanGamma 0) * (euclideanGamma α + euclideanGamma 0) =
      (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  calc
    _ = euclideanGamma α * euclideanGamma α + euclideanGamma 0 * euclideanGamma 0 +
        (euclideanGamma α * euclideanGamma 0 + euclideanGamma 0 * euclideanGamma α) := by
          noncomm_ring
    _ = _ := by rw [euclideanGamma_square, euclideanGamma_square, euclideanGamma_anticommute α 0 h,
      add_zero, two_smul]

theorem axisSpinChange_mul_inv (α : Fin 4) : axisSpinChange α * axisSpinChangeInv α = 1 := by
  by_cases h : α = 0
  · simp [axisSpinChange, axisSpinChangeInv, h]
  · simp only [axisSpinChange, axisSpinChangeInv, h, ite_false, Matrix.mul_smul, gammaSum_square α h,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

theorem axisSpinChange_inv_mul (α : Fin 4) : axisSpinChangeInv α * axisSpinChange α = 1 := by
  by_cases h : α = 0
  · simp [axisSpinChange, axisSpinChangeInv, h]
  · simp only [axisSpinChange, axisSpinChangeInv, h, ite_false, Matrix.smul_mul, gammaSum_square α h,
      smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

theorem axisSpinChange_hermitian (α : Fin 4) : (axisSpinChange α)ᴴ = axisSpinChange α := by
  by_cases h : α = 0 <;> simp [axisSpinChange, h, Matrix.conjTranspose_add, euclideanGamma_conjTranspose]

/-- The actual gamma matrices written in the selected axis spin
basis. -/
def axisGamma (α μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  axisSpinChangeInv α * euclideanGamma μ * axisSpinChange α

theorem axisGamma_at_axis (α : Fin 4) : axisGamma α α = euclideanGamma 0 := by
  by_cases h : α = 0
  · subst α; simp [axisGamma, axisSpinChange, axisSpinChangeInv]
  · have hs : euclideanGamma α * axisSpinChange α = axisSpinChange α * euclideanGamma 0 := by
      simp only [axisSpinChange, h, ite_false, Matrix.mul_add, Matrix.add_mul, euclideanGamma_square]
      rw [add_comm]
    unfold axisGamma
    rw [Matrix.mul_assoc, hs, ← Matrix.mul_assoc, axisSpinChange_inv_mul, Matrix.one_mul]

theorem axisGamma_hermitian (α μ : Fin 4) : (axisGamma α μ)ᴴ = axisGamma α μ := by
  by_cases h : α = 0
  · subst α; simp [axisGamma, axisSpinChange, axisSpinChangeInv, euclideanGamma_conjTranspose]
  · simp only [axisGamma, Matrix.conjTranspose_mul, axisSpinChange_hermitian,
      euclideanGamma_conjTranspose, axisSpinChangeInv, h, ite_false, Matrix.conjTranspose_smul,
      star_inv₀, star_ofNat, Matrix.smul_mul]
    rw [Matrix.mul_assoc]

theorem axisGamma_square (α μ : Fin 4) : axisGamma α μ * axisGamma α μ = 1 := by
  let S := axisSpinChange α
  let T := axisSpinChangeInv α
  change T * euclideanGamma μ * S * (T * euclideanGamma μ * S) = 1
  have hST : S * T = 1 := axisSpinChange_mul_inv α
  calc
    _ = T * euclideanGamma μ * (S * T) * euclideanGamma μ * S := by noncomm_ring
    _ = T * (euclideanGamma μ * euclideanGamma μ) * S := by simp [hST, Matrix.mul_assoc]
    _ = _ := by rw [euclideanGamma_square, Matrix.mul_one]; exact axisSpinChange_inv_mul α

theorem axisGamma_anticommute (α μ ν : Fin 4) (h : μ ≠ ν) :
    axisGamma α μ * axisGamma α ν + axisGamma α ν * axisGamma α μ = 0 := by
  let S := axisSpinChange α
  let T := axisSpinChangeInv α
  change T * euclideanGamma μ * S * (T * euclideanGamma ν * S) +
      T * euclideanGamma ν * S * (T * euclideanGamma μ * S) = 0
  have hST : S * T = 1 := axisSpinChange_mul_inv α
  calc
    _ = T * euclideanGamma μ * (S * T) * euclideanGamma ν * S +
      T * euclideanGamma ν * (S * T) * euclideanGamma μ * S := by noncomm_ring
    _ = T * (euclideanGamma μ * euclideanGamma ν + euclideanGamma ν * euclideanGamma μ) * S := by
      rw [hST]; noncomm_ring
    _ = _ := by rw [euclideanGamma_anticommute μ ν h, Matrix.mul_zero, Matrix.zero_mul]

/-- The diagonal reflection spin factor `-γ₀`. -/
def negativeSpinPhase : Fin 4 → ℂ := ![-1, -1, 1, 1]

theorem negativeSpinPhase_star (i : Fin 4) : star (negativeSpinPhase i) = negativeSpinPhase i := by
  fin_cases i <;> norm_num [negativeSpinPhase]

theorem negativeSpinPhase_sq (i : Fin 4) : negativeSpinPhase i * negativeSpinPhase i = 1 := by
  fin_cases i <;> norm_num [negativeSpinPhase]

theorem negativeSpinPhase_eq : Matrix.diagonal negativeSpinPhase = -euclideanGamma 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [negativeSpinPhase, euclideanGamma, Matrix.diagonal_apply]

theorem negativeSpin_axisGamma (α μ : Fin 4) :
    Matrix.diagonal negativeSpinPhase * axisGamma α μ * Matrix.diagonal negativeSpinPhase =
      if μ = α then axisGamma α μ else -axisGamma α μ := by
  rw [negativeSpinPhase_eq]
  by_cases h : μ = α
  · subst μ
    rw [axisGamma_at_axis, ite_eq_left rfl]
    calc
      _ = (euclideanGamma 0 * euclideanGamma 0) * euclideanGamma 0 := by noncomm_ring
      _ = _ := by rw [euclideanGamma_square, Matrix.one_mul]
  · rw [ite_eq_right h]
    have hc := axisGamma_anticommute α α μ (Ne.symm h)
    rw [axisGamma_at_axis] at hc
    have hc' : euclideanGamma 0 * axisGamma α μ = -(axisGamma α μ * euclideanGamma 0) :=
      eq_neg_of_add_eq_zero_left hc
    calc
      _ = euclideanGamma 0 * axisGamma α μ * euclideanGamma 0 := by noncomm_ring
      _ = _ := by rw [hc', Matrix.neg_mul, Matrix.mul_assoc, euclideanGamma_square, Matrix.mul_one]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
