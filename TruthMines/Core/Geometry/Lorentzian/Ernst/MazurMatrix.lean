module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Matrix model of the axial vacuum Ernst potential

For positive axial norm `f` and twist `u`, the positive determinant-one
matrix is the standard upper half-plane model of `SL(2, ℝ) / SO(2)`.
Its relative trace and the trace on the right of the Mazur identity
are expressed without introducing a parallel metric or matrix type.
-/

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

open Matrix
open scoped BigOperators Matrix
noncomputable section

public abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Symmetric-space matrix of the norm and twist of the axial Killing field. -/
@[expose] public def potential (f u : ℝ) : Mat :=
  !![1 / f, u / f; u / f, f + u ^ 2 / f]

/-- Explicit inverse of the Ernst potential matrix. -/
@[expose] public def inversePotential (f u : ℝ) : Mat :=
  !![f + u ^ 2 / f, -u / f; -u / f, 1 / f]

/-- The potential matrix is symmetric in ordinary real matrix algebra. -/
public theorem potential_isSymm (f u : ℝ) : (potential f u).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The potential lies in the determinant-one symmetric space. -/
public theorem potential_det {f : ℝ} (hf : f ≠ 0) (u : ℝ) :
    (potential f u).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [potential]
  field_simp
  ring

/-- The explicit inverse is the ordinary Mathlib matrix inverse. -/
public theorem potential_inv {f : ℝ} (hf : f ≠ 0) (u : ℝ) :
    (potential f u)⁻¹ = inversePotential f u := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [potential, inversePotential, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- Relative trace is the squared coordinate difference divided by the two
positive heights; in hyperbolic metric language it is `2(cosh d - 1)`. -/
public theorem relative_trace_eq {f₁ f₂ : ℝ} (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0) (u₁ u₂ : ℝ) :
    trace (potential f₂ u₂ * inversePotential f₁ u₁) - 2 =
      ((f₂ - f₁) ^ 2 + (u₂ - u₁) ^ 2) / (f₁ * f₂) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, potential, inversePotential]
  field_simp
  ring

/-- Cholesky factor for the real symmetric potential. -/
@[expose] public def upperFactor (f u : ℝ) : Mat :=
  !![1 / Real.sqrt f, u / Real.sqrt f; 0, Real.sqrt f]

/-- Inverse triangular factor, used to exhibit the Mazur energy as squares. -/
@[expose] public def inverseUpperFactor (f u : ℝ) : Mat :=
  !![Real.sqrt f, -u / Real.sqrt f; 0, 1 / Real.sqrt f]

/-- The usual positive factorization of the Ernst matrix. -/
public theorem potential_factor {f : ℝ} (hf : 0 < f) (u : ℝ) :
    potential f u = (upperFactor f u)ᵀ * upperFactor f u := by
  have hs : Real.sqrt f ≠ 0 := Real.sqrt_ne_zero'.mpr hf
  rw [← Real.sq_sqrt hf.le]
  simp only [upperFactor, Real.sqrt_sq (Real.sqrt_nonneg _)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [potential, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  all_goals ring

/-- The inverse has the corresponding factorization with the factors reversed. -/
public theorem inversePotential_factor {f : ℝ} (hf : 0 < f) (u : ℝ) :
    inversePotential f u = inverseUpperFactor f u * (inverseUpperFactor f u)ᵀ := by
  have hs : Real.sqrt f ≠ 0 := Real.sqrt_ne_zero'.mpr hf
  rw [← Real.sq_sqrt hf.le]
  simp only [inverseUpperFactor, Real.sqrt_sq (Real.sqrt_nonneg _)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inversePotential, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp

/-- Sum of squared real coefficients of the conjugated relative current. -/
@[expose] public def squareEnergy (A : Mat) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2

private theorem trace_mul_transpose_eq_squares (A : Mat) :
    trace (A * Aᵀ) = squareEnergy A := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, squareEnergy, pow_two]

/-- The right-hand trace of the vacuum Mazur identity is a genuine
Frobenius square of the relative current. -/
public theorem relative_current_trace_eq_squares {f₁ f₂ : ℝ} (h₁ : 0 < f₁) (h₂ : 0 < f₂)
    (u₁ u₂ : ℝ) (D : Mat) :
    trace (potential f₂ u₂ * D * inversePotential f₁ u₁ * Dᵀ) =
      squareEnergy (upperFactor f₂ u₂ * D * inverseUpperFactor f₁ u₁) := by
  rw [potential_factor h₂, inversePotential_factor h₁, ← trace_mul_transpose_eq_squares,
    Matrix.transpose_mul, Matrix.transpose_mul]
  let B := upperFactor f₂ u₂
  let C := inverseUpperFactor f₁ u₁
  change trace (Bᵀ * B * D * (C * Cᵀ) * Dᵀ) = trace (B * D * C * (Cᵀ * (Dᵀ * Bᵀ)))
  calc
    _ = trace (Bᵀ * (B * D * C * (Cᵀ * Dᵀ))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

public theorem squareEnergy_nonneg (A : Mat) : 0 ≤ squareEnergy A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end TruthMines.Core.Geometry.Lorentzian.Ernst
