module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The sign in a product of Kronecker matrices

An entrywise interchange sign permits the usual product formula over
a noncommutative ring; this is the identity used for homogeneous
matrix-valued forms in tensor-product curvature.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped Kronecker

/-- Kronecker multiplication when interchanging the middle entries gives a fixed
integer sign. The two geometric applications are ordinary commutation with a
zero-form and the negative sign for two one-forms. -/
public theorem mul_kronecker_mul_of_cross_sign {R I J K I' J' K' : Type*} [Ring R]
    [Fintype J] [Fintype J'] (a : Matrix I J R) (b : Matrix I' J' R)
    (c : Matrix J K R) (d : Matrix J' K' R) (s : ℤ)
    (h : ∀ i j k l, b i j * c k l = s • (c k l * b i j)) :
    (a ⊗ₖ b) * (c ⊗ₖ d) = s • ((a * c) ⊗ₖ (b * d)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  calc
    (a i.1 k * b i.2 l) * (c k j.1 * d l j.2) =
        (a i.1 k * (b i.2 l * c k j.1)) * d l j.2 := by simp only [mul_assoc]
    _ = s • ((a i.1 k * c k j.1) * (b i.2 l * d l j.2)) := by
      rw [h, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]

end TruthMines.Core.Geometry.Hodge
