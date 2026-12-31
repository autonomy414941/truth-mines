module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Single-qubit Pauli matrices

The matrices use the order identity, X, Y, Z, including the usual sign of Y.
The common matrix identities are used by spin-chain calculations, Pauli words,
and normalized covariance observables.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace TruthMines.Core.LinearAlgebra

/-- The unnormalized `I, X, Y, Z` matrices in the computational basis. -/
def pauliMatrix (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] a

theorem pauliMatrix_zero : pauliMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

theorem pauliMatrix_conjTranspose (a : Fin 4) : (pauliMatrix a)ᴴ = pauliMatrix a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

theorem pauliMatrix_sq (a : Fin 4) : pauliMatrix a * pauliMatrix a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I, Matrix.one_apply]

theorem pauliMatrix_trace_of_ne_zero {a : Fin 4} (ha : a ≠ 0) :
    (pauliMatrix a).trace = 0 := by
  fin_cases a <;> simp_all [pauliMatrix, Matrix.trace, Fin.sum_univ_two]

/-- Trace orthogonality of the four Pauli matrices, each of squared norm two. -/
theorem pauliMatrix_trace_mul (a b : Fin 4) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem pauliMatrix_complete_entry (b₁ b₂ c₁ c₂ : Fin 2) :
    (∑ a : Fin 4, star (pauliMatrix a b₁ b₂) * pauliMatrix a c₁ c₂) =
      if b₁ = c₁ ∧ b₂ = c₂ then (2 : ℂ) else 0 := by
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    norm_num [Fin.sum_univ_four, pauliMatrix, Complex.I_mul_I]

end TruthMines.Core.LinearAlgebra
