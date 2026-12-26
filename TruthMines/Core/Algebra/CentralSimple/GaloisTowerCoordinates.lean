/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Galois semilinear matrices in a finite field tower

The matrix of an automorphism relative to a basis of the upper field
is semilinear with respect to the actual restriction automorphism.
Its twisted product rule and covariance with the native multiplication
matrix are the coordinates of the scalar-extended crossed product.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Matrix

namespace TruthMines.Core.Algebra.CentralSimple

universe u
variable {K L M : Type u} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [IsGalois K L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι L M)

/-- The matrix of the actual upper-field automorphism on the chosen
basis. The scalar twist is its restriction to the normal lower field. -/
def galoisSemilinearMatrix (g : Gal(M/K)) : Matrix ι ι L :=
  Matrix.of fun i j => b.repr (g (b j)) i

omit [Algebra K L] [IsScalarTower K L M] [IsGalois K L] [Fintype ι] [DecidableEq ι] in
@[simp] theorem galoisSemilinearMatrix_apply (g : Gal(M/K)) (i j : ι) :
    galoisSemilinearMatrix b g i j = b.repr (g (b j)) i := rfl

omit [DecidableEq ι] in
theorem galoisSemilinearMatrix_coordinate (g : Gal(M/K)) (x : M) (i : ι) :
    b.repr (g x) i =
      ∑ j, galoisSemilinearMatrix b g i j * (AlgEquiv.restrictNormalHom L g) (b.repr x j) := by
  calc
    _ = b.repr (g (∑ j, b.repr x j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, b.repr (g (b.repr x j • b j)) i := by
      simp only [map_sum,Finsupp.finsetSum_apply]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Algebra.smul_def,map_mul]
      rw [← g.restrictNormal_commutes L (b.repr x j)]
      rw [← Algebra.smul_def]
      change b.repr ((AlgEquiv.restrictNormalHom L g) (b.repr x j) • g (b j)) i = _
      simp [mul_comm]

omit [Algebra K L] [IsScalarTower K L M] [IsGalois K L] [Fintype ι] in
theorem galoisSemilinearMatrix_one :
    galoisSemilinearMatrix b (1 : Gal(M/K)) = 1 := by
  ext i j
  simp [Matrix.one_apply, Finsupp.single_apply,eq_comm]

omit [DecidableEq ι] in
/-- The actual semilinear matrix multiplication law, with restriction
on the coefficients of the second automorphism. -/
theorem galoisSemilinearMatrix_mul (g h : Gal(M/K)) :
    galoisSemilinearMatrix b (g*h) =
      galoisSemilinearMatrix b g *
        (galoisSemilinearMatrix b h).map (AlgEquiv.restrictNormalHom L g) := by
  ext i j
  rw [Matrix.mul_apply]
  change b.repr (g (h (b j))) i =
    ∑ k, galoisSemilinearMatrix b g i k * (AlgEquiv.restrictNormalHom L g)
      (b.repr (h (b j)) k)
  exact galoisSemilinearMatrix_coordinate b g (h (b j)) i

/-- Covariance of the native field multiplication matrix under the
genuine Galois semilinear action. -/
theorem galoisSemilinearMatrix_leftMul (g : Gal(M/K)) (a : M) :
    galoisSemilinearMatrix b g * (Algebra.leftMulMatrix b a).map (AlgEquiv.restrictNormalHom L g) =
      Algebra.leftMulMatrix b (g a) * galoisSemilinearMatrix b g := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul,
    galoisSemilinearMatrix_apply]
  have h₁ := galoisSemilinearMatrix_coordinate b g (a*b j) i
  simp only [galoisSemilinearMatrix_apply,map_mul] at h₁
  have h₂ := congrFun (Algebra.leftMulMatrix_mulVec_repr b (g a) (g (b j))) i
  simp only [Matrix.mulVec, dotProduct,Algebra.leftMulMatrix_eq_repr_mul] at h₂
  exact h₁.symm.trans h₂.symm

end TruthMines.Core.Algebra.CentralSimple
