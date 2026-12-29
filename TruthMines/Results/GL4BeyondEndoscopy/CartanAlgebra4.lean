-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanEvaluation4

/-! # The actual real Cartan algebras and their polynomial evaluation maps

Real unit coordinates and complex multiplication blocks are compared as
algebras, including their ordinary real matrix determinants. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial
open scoped Classical Matrix BigOperators Polynomial

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

/-- The mixed Cartan's polynomial algebra in its genuine block matrices. -/
def mixedCartanAlg4 : (ℝ × ℝ × ℂ) →ₐ[ℝ] M4 where
  toFun p := mixedMat4 p.1 p.2.1 p.2.2
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [mixedMat4]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [mixedMat4]
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mixedMat4,Matrix.add_apply,Complex.add_re,Complex.add_im]
    all_goals ring
  map_mul' p q := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [mixedMat4,Complex.mul_re,Complex.mul_im]
    all_goals ring
  commutes' r := by
    change mixedMat4 r r (r : ℂ) = algebraMap ℝ M4 r
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mixedMat4,Matrix.smul_apply]

/-- The two-complex-block Cartan algebra. -/
def ellipticCartanAlg4 : (ℂ × ℂ) →ₐ[ℝ] M4 where
  toFun p := ellipticMat4 p.1 p.2
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [ellipticMat4]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [ellipticMat4]
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ellipticMat4,Matrix.add_apply,Complex.add_re,Complex.add_im]
    all_goals ring
  map_mul' p q := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [ellipticMat4,Complex.mul_re,Complex.mul_im]
    all_goals ring
  commutes' r := by
    change ellipticMat4 (r : ℂ) (r : ℂ) = algebraMap ℝ M4 r
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ellipticMat4,Matrix.smul_apply]

/-- Explicit ordinary real determinant of the mixed multiplication matrix. -/
theorem det_mixedMat4 (a b : ℝ) (z : ℂ) : (mixedMat4 a b z).det = a*b*‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [mixedMat4,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
  ring

/-- Explicit ordinary real determinant of the two complex multiplication blocks. -/
theorem det_ellipticMat4 (z w : ℂ) : (ellipticMat4 z w).det = ‖z‖^2*‖w‖^2 := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [ellipticMat4,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
  ring

/-- Actual mixed evaluation of real coefficient polynomials. The evaluation
matrix contains the real and imaginary parts in the correct real coordinates. -/
theorem mixedCartan_eval4 (a b : ℝ) (z : ℂ) (v : V4) :
    let u := mixedEvaluation4 a b z *ᵥ v
    mixedMat4 (u 0) (u 1) ⟨u 2,u 3⟩ = ∑ j : Fin 4, v j • (mixedMat4 a b z)^j.val := by
  let u := mixedEvaluation4 a b z *ᵥ v
  let x : ℝ × ℝ × ℂ := (a,b,z)
  let y : ℝ × ℝ × ℂ := (u 0,u 1,⟨u 2,u 3⟩)
  have h : y = ∑ j : Fin 4, v j • x ^ j.val := by
    ext
    all_goals try apply Complex.ext
    all_goals simp [y,x,u,Matrix.mulVec,dotProduct,mixedEvaluation4,Fin.sum_univ_four,
      Complex.mul_re,Complex.mul_im,smul_eq_mul]
    all_goals ring
  change mixedCartanAlg4 y = _
  rw [h,map_sum]
  simp only [map_smul,map_pow]
  rfl

/-- Actual elliptic evaluation of real coefficient polynomials. -/
theorem ellipticCartan_eval4 (z w : ℂ) (v : V4) :
    let u := ellipticEvaluation4 z w *ᵥ v
    ellipticMat4 ⟨u 0,u 1⟩ ⟨u 2,u 3⟩ = ∑ j : Fin 4, v j • (ellipticMat4 z w)^j.val := by
  let u := ellipticEvaluation4 z w *ᵥ v
  let x : ℂ × ℂ := (z,w)
  let y : ℂ × ℂ := (⟨u 0,u 1⟩,⟨u 2,u 3⟩)
  have h : y = ∑ j : Fin 4, v j • x ^ j.val := by
    ext
    all_goals try apply Complex.ext
    all_goals simp [y,x,u,Matrix.mulVec,dotProduct,ellipticEvaluation4,Fin.sum_univ_four,
      Complex.mul_re,Complex.mul_im]
    all_goals ring
  change ellipticCartanAlg4 y = _
  rw [h,map_sum]
  simp only [map_smul,map_pow]
  rfl

/-- The corresponding split evaluation, using Mathlib's diagonal algebra hom. -/
theorem splitCartan_eval4 (a v : V4) :
    Matrix.diagonal (splitEvaluation4 a *ᵥ v) = ∑ j : Fin 4, v j • (Matrix.diagonal a)^j.val := by
  let f : V4 →ₐ[ℝ] M4 := Matrix.diagonalAlgHom (n := Fin 4) (α := ℝ) ℝ
  have h : splitEvaluation4 a *ᵥ v = ∑ j : Fin 4, v j • a ^ j.val := by
    funext i
    simp [splitEvaluation4,Matrix.vandermonde_apply,Matrix.mulVec,dotProduct,
      Finset.sum_apply,smul_eq_mul,mul_comm]
  change f (splitEvaluation4 a *ᵥ v) = _
  rw [h,map_sum]
  simp only [map_smul,map_pow]
  rfl

end TruthMines.Results.GL4BeyondEndoscopy
