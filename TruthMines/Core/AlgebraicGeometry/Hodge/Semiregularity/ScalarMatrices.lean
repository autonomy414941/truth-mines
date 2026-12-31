module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.MatrixTrace

/-!
# Semiregularity with scalar curvature on a free module

For scalar curvature the traced map factors through the cohomology
class of the matrix trace. This connects the scalar injectivity test
to the obstruction theory of a noncommutative algebra.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.CurvedAlgebra.DifferentialIdeal

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
  {A : CurvedAlgebra K R} (I : A.DifferentialIdeal)
  (ι : Type*) [Fintype ι] [DecidableEq ι] (hF : A.F ∈ I.sub)

/-- The free module with the same scalar curvature. -/
def matrixPair (hF : A.F ∈ I.sub) : Pair K (Matrix ι ι R) :=
  (I.matrices ι).toPair (by
    intro i j
    change Matrix.scalar ι A.F i j ∈ I.sub
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split
    · exact hF
    · exact I.sub.zero_mem)

variable (h : A.GradedComm)

/-- Trace on the full matrix complex. -/
def matrixTrace (h : A.GradedComm) : (I.matrixPair ι hF).Trace R where
  degree := A.degree
  grading := A.grading.toDecomposition
  d := A.D
  raises := A.raises
  sq := h.sq
  tr := Matrix.traceLinearMap ι K R
  homogeneous i x hx := by
    change x.trace ∈ A.degree i
    exact Submodule.sum_mem _ fun j _ => hx j j
  chain x := by
    change (A.D.mapMatrix x).trace = A.D x.trace
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.mapMatrix_apply, Matrix.map_apply, map_sum]
  cyclic z hz := by
    apply LinearMap.mem_ker.mp
    refine Submodule.span_le.mpr ?_ hz
    rintro _ ⟨n,x,hx,y,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (x * y - (if Even n then y else gradedSign (A.matrixDegree ι) y) * x).trace = 0
    rw [Matrix.trace_sub,h.trace_mul n x hx,sub_self]

private theorem entry_mem (k : ℕ) (x : Matrix ι ι R)
    (hx : x ∈ (I.matrixPair ι hF).I ^ k * ⊤) (i j : ι) :
    x i j ∈ I.sub ^ k * ⊤ := by
  induction k generalizing x i j with
  | zero => rw [pow_zero,one_mul]; exact Submodule.mem_top
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Matrix.mul_apply]
      exact Submodule.sum_mem _ fun r _ => Submodule.mul_mem_mul (ha i r) (ih b hb r j)
    · intro a b ha hb
      rw [Matrix.add_apply]
      exact Submodule.add_mem _ ha hb

theorem matrixTarget_le (k : ℕ) :
    ((I.matrixTrace ι hF h).target k).N ≤ ((I.toPair hF).cyclicQuotient k).N := by
  rintro _ ⟨x,hx,rfl⟩
  change x.trace ∈ (I.toPair hF).truncation k
  exact Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ => I.entry_mem ι hF _ x hx j j)

def traceCycle (z : (I.matrixPair ι hF).lieQuotient.cycles 2) :
    (I.toPair hF).lieQuotient.cycles 2 := by
  refine ⟨z.val.trace, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ => z.property.1 i i
  · change A.D z.val.trace ∈ I.sub
    rw [Matrix.trace, map_sum]
    exact I.sub.sum_mem (fun i _ => z.property.2 i i)

variable [CharZero K]

/-- A traced component of matrix semiregularity, with its natural
target in the scalar truncated cyclic quotient. -/
def matrixSigma (k : ℕ) :=
  (I.matrixTrace ι hF h).sigmaTo k _ (I.matrixTarget_le ι hF h k)

theorem matrixSigma_apply (k : ℕ) (z : (I.matrixPair ι hF).lieQuotient.cycles 2) :
    I.matrixSigma ι hF h k ((I.matrixPair ι hF).lieQuotient.toH 2 z) =
      (I.toPair hF).sigma k ((I.toPair hF).lieQuotient.toH 2 (I.traceCycle ι hF z)) := by
  refine ((I.matrixTrace ι hF h).sigmaTo_apply k _ (I.matrixTarget_le ι hF h k) z).trans ?_
  rw [Pair.sigma_apply]
  congr 2
  apply Subtype.ext
  change ((Matrix.scalar ι A.F)^k * z.val).trace = A.F^k * z.val.trace
  rw [← map_pow]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.scalar_apply,Matrix.diagonal_mul,
    Finset.mul_sum]

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.CurvedAlgebra.DifferentialIdeal
