module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The sign in a product of Kronecker matrices

An entrywise interchange sign permits the usual product formula over
a noncommutative ring; this is the identity used for homogeneous
matrix-valued forms in tensor-product curvature.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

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

/-- Kronecker products act on pure product vectors by the two factor
matrix actions. This is the rank-one case of Mathlib's vectorization
identity, with the factor order matched to product coordinates. -/
public theorem kronecker_mulVec_product {R ι κ : Type*} [CommSemiring R]
    [Fintype ι] [Fintype κ] (A : Matrix ι ι R) (B : Matrix κ κ R)
    (u : ι → R) (v : κ → R) :
    (A ⊗ₖ B).mulVec (fun x => u x.1 * v x.2) =
      fun x => (A.mulVec u) x.1 * (B.mulVec v) x.2 := by
  have h := Matrix.kronecker_mulVec_vec B (Matrix.vecMulVec v u) A
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose] at h
  have hvec (g : ι → R) (f : κ → R) :
      Matrix.vec (Matrix.vecMulVec f g) = fun x => g x.1 * f x.2 := by
    funext x
    exact mul_comm _ _
  simpa only [hvec] using h

end TruthMines.Core.AlgebraicGeometry.Hodge
