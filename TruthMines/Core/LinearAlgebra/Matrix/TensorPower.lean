module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Finite repeated-factor matrix tensor powers in the product coordinate basis. -/

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.TensorPower

open Finset Matrix

variable {R d ι κ : Type*}

/-- Matrix of a repeated tensor factor in a finite family of coordinate slots. -/
def tmat (d : Type*) [Fintype d] [CommMonoid R] (A : Matrix ι κ R) :
    Matrix (d → ι) (d → κ) R :=
  Matrix.of fun x y => ∏ k, A (x k) (y k)

theorem tmat_apply (d : Type*) [Fintype d] [CommMonoid R] (A : Matrix ι κ R)
    (x : d → ι) (y : d → κ) :
    tmat d A x y = ∏ k, A (x k) (y k) := rfl

theorem tmat_smul (d : Type*) [Fintype d] [CommMonoid R] (a : R) (A : Matrix ι κ R) :
    tmat d (a • A) = a ^ Fintype.card d • tmat d A := by
  ext x y
  simp [tmat, prod_mul_distrib]

@[simp] theorem tmat_one [Fintype d] [CommSemiring R] [DecidableEq ι] :
    tmat d (1 : Matrix ι ι R) = 1 := by
  classical
  ext x y
  simp [tmat, Matrix.one_apply, prod_boole, funext_iff]

end TruthMines.Core.LinearAlgebra.TensorPower
