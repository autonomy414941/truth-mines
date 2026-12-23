module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.MatrixTrace
public import TruthMines.Core.Geometry.Hodge.Semiregularity.MovingIdeal

/-!
# Scalar extension of the endomorphism complex

Entries of a parallel summand, their products, covariant
differential and trace are computed over an arbitrary coefficient
algebra. No trivialization of the bundle is used.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.CurvedAlgebra

open TensorProduct

variable {K B R ι : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  [Fintype ι] [DecidableEq ι]

namespace Parallel

section Entry

variable {C : CurvedAlgebra K (Matrix ι ι R)} (p : C.Parallel)

def entry (i j : ι) : p.End →ₗ[K] R where
  toFun x := x.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev entryB (i j : ι) : B ⊗[K] p.End →ₗ[K] B ⊗[K] R := (p.entry i j).lTensor B

theorem entry_tmul (i j : ι) (b : B) (x : p.End) :
    p.entryB i j (b ⊗ₜ[K] x) = b ⊗ₜ[K] x.val i j :=
  LinearMap.lTensor_tmul _ _ _ _

theorem entry_mul (i j : ι) (x y : B ⊗[K] p.End) :
    p.entryB i j (x*y) = ∑ r, p.entryB i r x * p.entryB r j y := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [add_mul,map_add,hx,hy,Finset.sum_add_distrib]
  | tmul b x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      simp only [mul_add,map_add,hy,hz,Finset.sum_add_distrib]
    | tmul c y =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,entry_tmul]
      change (b*c) ⊗ₜ[K] (x.val * y.val) i j = _
      rw [Matrix.mul_apply, TensorProduct.tmul_sum]

end Entry

variable {A : CurvedAlgebra K R} {a : Matrix ι ι R} {ha : a ∈ A.matrixDegree ι 1}
  (p : ((A.matrices ι).connect ha).Parallel)

theorem entry_project (n : ℤ) (i j : ι) (x : B ⊗[K] p.End) :
    p.entryB i j ((GradedAlgebra.proj p.degree n).lTensor B x) =
      (GradedAlgebra.proj A.degree n).lTensor B (p.entryB i j x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul b x =>
    rw [LinearMap.lTensor_tmul,entry_tmul,entry_tmul,LinearMap.lTensor_tmul]
    change b ⊗ₜ[K] p.inc (GradedAlgebra.proj p.degree n x) i j =
      b ⊗ₜ[K] GradedAlgebra.proj A.degree n (x.val i j)
    rw [p.inc_proj]
    exact congrArg (fun w : R => b ⊗ₜ[K] w) (A.matrix_proj ι n x.val i j)

/-- Entrywise expression of the extended grading sign. -/
theorem entry_sign (i j : ι) (x : B ⊗[K] p.End) :
    p.entryB i j (p.algebra.s.toLinearMap.lTensor B x) =
      A.s.toLinearMap.lTensor B (p.entryB i j x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul b x =>
    rw [LinearMap.lTensor_tmul,entry_tmul,entry_tmul,LinearMap.lTensor_tmul]
    change b ⊗ₜ[K] p.inc (gradedSign p.degree x) i j = b ⊗ₜ[K] A.s (x.val i j)
    rw [p.inc_sign]
    exact congrArg (fun w : R => b ⊗ₜ[K] w) (A.matrix_sign ι x.val i j)

theorem entry_diff (i j : ι) (x : B ⊗[K] p.End) :
    p.entryB i j (p.D.lTensor B x) =
      A.D.lTensor B (p.entryB i j x) +
      (∑ r, ((1:B) ⊗ₜ[K] a i r) * p.entryB r j x) -
      ∑ r, A.s.toLinearMap.lTensor B (p.entryB i r x) * ((1:B) ⊗ₜ[K] a r j) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, hx, hy, mul_add, add_mul, Finset.sum_add_distrib]
    rw [sub_add_sub_comm, add_add_add_comm]
  | tmul b x =>
    simp only [LinearMap.lTensor_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
      mul_one]
    change b ⊗ₜ[K] ((A.matrices ι).covariant a x.val) i j = _
    rw [covariant_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,
      tmul_sub,tmul_add,TensorProduct.tmul_sum,TensorProduct.tmul_sum]
    change b ⊗ₜ[K] A.D (x.val i j) + _ -
      (∑ r, b ⊗ₜ[K] (gradedSign (A.matrixDegree ι) x.val i r * a r j)) = _
    simp only [A.matrix_sign ι]
    rfl

variable (I : A.DifferentialIdeal) (h : A.GradedComm)
  (hF : p.F.val ∈ (I.sub.matrix : Submodule K (Matrix ι ι R)))

theorem trace_sum (x : B ⊗[K] p.End) :
    (endomorphismTrace I ha p h hF).tr.lTensor B x = ∑ i, p.entryB i i x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,Finset.sum_add_distrib]
  | tmul b x =>
    rw [LinearMap.lTensor_tmul]
    change b ⊗ₜ[K] x.val.trace = _
    simp only [Matrix.trace,Matrix.diag_apply,TensorProduct.tmul_sum,entry_tmul]

end Parallel
end TruthMines.Core.Geometry.Hodge.Semiregularity.CurvedAlgebra
