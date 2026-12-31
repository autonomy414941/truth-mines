module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrices of homogeneous elements

The grading and the derivation on matrices are entrywise. The
curvature of the induced derivation is the scalar curvature matrix.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open DirectSum

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

namespace CurvedAlgebra

variable (A : CurvedAlgebra K R)

/-- The degree of a matrix of forms on a bundle in a single degree. -/
def matrixDegree (n : ℤ) : Submodule K (Matrix ι ι R) := (A.degree n).matrix

theorem matrix_total (x : Matrix ι ι R) :
    x ∈ ⨆ n, A.matrixDegree ι n := by
  rw [Matrix.matrix_eq_sum_single x]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  generalize x i j = z
  induction z using Decomposition.inductionOn A.degree with
  | zero => simp
  | add a b ha hb => rw [Matrix.single_add]; exact Submodule.add_mem _ ha hb
  | @homogeneous n z =>
    apply (le_iSup (A.matrixDegree ι) n)
    intro i' j'
    rw [Matrix.single_apply]
    split
    · exact z.property
    · exact (A.degree n).zero_mem

instance matrixGrading : GradedAlgebra (A.matrixDegree ι) where
  one_mem := by
    intro i j
    rw [Matrix.one_apply]
    split
    · exact SetLike.one_mem_graded A.degree
    · exact (A.degree 0).zero_mem
  mul_mem := by
    intro i j x y hx hy a b
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun k _ => SetLike.mul_mem_graded (hx a k) (hy k b)
  toDecomposition := IsInternal.chooseDecomposition _ <|
    internal_of_components _ (fun i => (GradedAlgebra.proj A.degree i).mapMatrix)
      (fun i x hx => Matrix.ext fun a b => decompose_of_mem_same A.degree (hx a b))
      (fun i j h x hx => Matrix.ext fun a b => decompose_of_mem_ne A.degree (hx a b) h)
      (A.matrix_total ι)

theorem matrix_proj (n : ℤ) (x : Matrix ι ι R) (i j : ι) :
    GradedAlgebra.proj (A.matrixDegree ι) n x i j = GradedAlgebra.proj A.degree n (x i j) := by
  induction x using Decomposition.inductionOn (A.matrixDegree ι) with
  | zero => simp
  | add x y hx hy => rw [map_add, Matrix.add_apply, Matrix.add_apply, map_add, hx, hy]
  | @homogeneous d x =>
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]
    by_cases h : d = n
    · subst d
      rw [decompose_of_mem_same (A.matrixDegree ι) x.property, decompose_of_mem_same A.degree (x.property i j)]
    · rw [decompose_of_mem_ne (A.matrixDegree ι) x.property h, decompose_of_mem_ne A.degree (x.property i j) h]
      rfl

theorem matrix_sign (x : Matrix ι ι R) (i j : ι) :
    gradedSign (A.matrixDegree ι) x i j = A.s (x i j) := by
  induction x using Decomposition.inductionOn (A.matrixDegree ι) with
  | zero => simp
  | add x y hx hy => rw [map_add, Matrix.add_apply, Matrix.add_apply, map_add, hx, hy]
  | @homogeneous d x =>
    rw [gradedSign_apply _ x.property, A.parity d _ (x.property i j)]
    split <;> rfl

/-- The endomorphism algebra on a finite free module. -/
def matrices : CurvedAlgebra K (Matrix ι ι R) where
  degree := A.matrixDegree ι
  grading := A.matrixGrading ι
  D := A.D.mapMatrix
  F := Matrix.scalar ι A.F
  leibniz x y := by
    ext i j
    change A.D ((x * y) i j) = _
    simp only [Matrix.add_apply, Matrix.mul_apply, map_sum, A.diff_mul, A.matrix_sign ι,
      Finset.sum_add_distrib, LinearMap.mapMatrix_apply, Matrix.map_apply]
  square x := by
    ext i j
    change A.D (A.D (x i j)) = _
    rw [A.diff_square, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
  curvature_closed := by
    ext i j
    change A.D (Matrix.scalar ι A.F i j) = 0
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split <;> simp [A.curvature_closed]
  raises n x hx i j := A.raises n _ (hx i j)
  curvature := by
    intro i j
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split
    · exact A.curvature
    · exact (A.degree 2).zero_mem

end CurvedAlgebra
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
