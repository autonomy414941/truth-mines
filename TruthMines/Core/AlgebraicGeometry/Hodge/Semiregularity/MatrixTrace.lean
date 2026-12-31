module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Matrices
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Restriction
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Trace

/-!
# Semiregularity for projective modules with connection

Take a parallel direct summand of a finite free module over a
graded-commutative differential algebra. The ordinary matrix trace on
the corner is a graded cochain trace. The curvature need only belong
to the filtration after restriction to the summand.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

namespace CurvedAlgebra

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {A : CurvedAlgebra K R}

/-- Apply an ideal entrywise. -/
def DifferentialIdeal.matrices (I : A.DifferentialIdeal) : (A.matrices ι).DifferentialIdeal where
  sub := I.sub.matrix
  homogeneous n x hx i j := by
    change GradedAlgebra.proj (A.matrixDegree ι) n x i j ∈ I.sub
    rw [A.matrix_proj ι]
    exact I.homogeneous _ _ (hx i j)
  stable x hx i j := I.stable _ (hx i j)
  left x y hy i j := by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun k _ => I.left _ _ (hy k j)
  right x y hy i j := by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun k _ => I.right _ _ (hy i k)

/-- Graded commutativity of the coefficient algebra. -/
def GradedComm (A : CurvedAlgebra K R) : Prop :=
  ∀ n, ∀ x ∈ A.degree n, ∀ y, x * y = (if Even n then y else A.s y) * x

variable {ι}

theorem GradedComm.sq (h : A.GradedComm) (x : R) : A.D (A.D x) = 0 := by
  rw [A.diff_square, h 2 _ A.curvature x]
  simp

theorem GradedComm.trace_mul (h : A.GradedComm) (n : ℤ) (x : Matrix ι ι R)
    (hx : x ∈ A.matrixDegree ι n) (y : Matrix ι ι R) :
    (x * y).trace = ((if Even n then y else gradedSign (A.matrixDegree ι) y) * x).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h n _ (hx j i)]
  by_cases hn : Even n
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn, A.matrix_sign ι]

theorem GradedComm.trace_covariant (h : A.GradedComm) {a : Matrix ι ι R}
    (ha : a ∈ A.matrixDegree ι 1) (x : Matrix ι ι R) :
    ((A.matrices ι).covariant a x).trace = A.D x.trace := by
  rw [covariant_apply, Matrix.trace_sub, Matrix.trace_add, h.trace_mul _ a ha x,
    ite_eq_right Int.not_even_one]
  change ((A.D.mapMatrix x).trace + _ - (gradedSign (A.matrixDegree ι) x * a).trace) = _
  rw [add_sub_cancel_right]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.mapMatrix_apply, Matrix.map_apply,
    map_sum]

variable (I : A.DifferentialIdeal) {a : Matrix ι ι R}
  (ha : a ∈ A.matrixDegree ι 1) (p : ((A.matrices ι).connect ha).Parallel)

/-- The endomorphism pair of the image bundle. -/
def endomorphisms
    (hF : p.F.val ∈ (I.sub.matrix : Submodule K (Matrix ι ι R))) : Pair K p.End :=
  (p.restrict ((I.matrices ι).connect ha)).toPair hF

/-- The scalar cochain trace on endomorphisms of a projective module. -/
def endomorphismTrace (h : A.GradedComm)
    (hF : p.F.val ∈ (I.sub.matrix : Submodule K (Matrix ι ι R))) :
    (endomorphisms I ha p hF).Trace R where
  degree := A.degree
  grading := A.grading.toDecomposition
  d := A.D
  raises := A.raises
  sq := h.sq
  tr := (Matrix.traceLinearMap ι K R).comp p.inc
  homogeneous i x hx := by
    change (p.inc x).trace ∈ A.degree i
    change p.inc x ∈ A.matrixDegree ι i at hx
    exact Submodule.sum_mem _ fun j _ => hx j j
  chain x := h.trace_covariant ha (p.inc x)
  cyclic z hz := by
    apply LinearMap.mem_ker.mp
    refine Submodule.span_le.mpr ?_ hz
    rintro _ ⟨n, x, hx, y, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (p.inc (x * y - (if Even n then y else gradedSign p.degree y) * x)).trace = 0
    rw [map_sub, p.inc_mul, p.inc_mul, Matrix.trace_sub, h.trace_mul n _ hx]
    split
    · exact sub_self _
    · rw [p.inc_sign]; exact sub_self _

end CurvedAlgebra
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
