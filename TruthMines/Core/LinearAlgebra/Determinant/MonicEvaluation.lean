/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Monic polynomial evaluation determinants -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Polynomial Matrix
open scoped BigOperators
namespace TruthMines.Core.LinearAlgebra

variable {N : ℕ}

/-- Any degree-ordered monic polynomial family has the native
Vandermonde evaluation determinant. -/
theorem det_monic_evaluation {R : Type*} [CommRing R] [Nontrivial R]
    (a : Fin N→R) (p : Fin N→R[X]) (hp : ∀ j,IsMonicOfDegree (p j) j.val) :
    (Matrix.of fun i j=>(p j).eval (a i)).det=(Matrix.vandermonde a).det := by
  let C : Matrix (Fin N) (Fin N) R := fun i j=>(p j).coeff i.val
  have hC : C.IsUpperTriangular := by
    intro i j hij
    change (p j).coeff i.val=0
    exact coeff_eq_zero_of_natDegree_lt (by rw [(hp j).natDegree_eq]; exact hij)
  have hd (j : Fin N) : C j j=1 := by
    change (p j).coeff j.val=1
    rw [← (hp j).natDegree_eq]
    exact (hp j).monic.coeff_natDegree
  have hdet : C.det=1 := by rw [Matrix.det_of_isUpperTriangular hC]; simp [hd]
  have hm : (Matrix.of fun i j=>(p j).eval (a i))=Matrix.vandermonde a*C := by
    ext i j
    change (p j).eval (a i)=(Matrix.vandermonde a*C) i j
    rw [Polynomial.eval_eq_sum_range' (p:=p j) (n:=N) (by rw [(hp j).natDegree_eq]; exact j.isLt)]
    change (∑ x ∈ range N,(p j).coeff x*a i^x)=∑ k : Fin N,a i^k.val*(p j).coeff k.val
    simp_rw [mul_comm ((p j).coeff _)]
    exact (Fin.sum_univ_eq_sum_range (fun t : ℕ=>a i^t*(p j).coeff t) N).symm
  rw [hm,Matrix.det_mul,hdet,mul_one]

end TruthMines.Core.LinearAlgebra
