-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanEvaluation4
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticNorm

/-! # Actual cyclic matrix representatives of regular elliptic quartic classes

The field centralizer action already implemented for rational cyclic norms
provides a basis on every nonzero rational vector. We specialize it to the
first coordinate vector and compare the resulting companion matrices. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module
open scoped Classical Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.EllipticCentralizer

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- The genuine first-coordinate cyclic frame is invertible whenever the
characteristic polynomial is irreducible over the coefficient field. This
uses the existing actual characteristic-field action. -/
theorem krylovFrame4_det_ne_zero_of_irreducible {F : Type*} [Field F]
    (A : Matrix (Fin 4) (Fin 4) F) (hA : Irreducible A.charpoly) :
    (krylovFrame4 A).det ≠ 0 := by
  let P := AdjoinRoot.powerBasis' A.charpoly_monic
  have hd : P.dim = 4 := by simp [P, Matrix.charpoly_natDegree_eq_dim]
  let v : Fin 4 → F := Pi.single 0 1
  have hv : v ≠ 0 := by intro h; have h0 := congrFun h 0; simp [v] at h0
  let L : AdjoinRoot A.charpoly ≃ₗ[F] (Fin 4 → F) :=
    LinearEquiv.ofBijective _ (evaluateAt_rational_bijective A hA v hv)
  let B : Basis (Fin 4) F (Fin 4 → F) := (P.basis.reindex (finCongr hd)).map L
  let e := Pi.basisFun F (Fin 4)
  let g : Matrix.GeneralLinearGroup (Fin 4) F := ⟨e.toMatrix B, B.toMatrix e,
    (e.toMatrix_mul_toMatrix B e).trans e.toMatrix_self,
    (B.toMatrix_mul_toMatrix e B).trans B.toMatrix_self⟩
  have hg : g.val = krylovFrame4 A := by
    ext i j
    change e.repr (B j) i = (A ^ j.val) i 0
    rw [show B j = L (P.basis ((finCongr hd).symm j)) from by simp [B]]
    rw [P.basis_eq_pow]
    change (rationalRep A (AdjoinRoot.root A.charpoly ^ j.val) *ᵥ v) i = _
    rw [map_pow,rationalRep_root]
    simp [v]
  exact hg ▸ g.det_ne_zero

/-- The native coefficients (with the signs of the Steinberg base) of a
quartic characteristic polynomial. -/
def matrixQuarticCoeff4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : Fin 3 → R :=
  ![-A.charpoly.coeff 3, A.charpoly.coeff 2, -A.charpoly.coeff 1]

theorem matrix_charpoly_eq_steinberg4 {F : Type*} [CommRing F] [Nontrivial F] (A : Matrix (Fin 4) (Fin 4) F) :
    A.charpoly = steinbergCharPoly 4 (matrixQuarticCoeff4 A) A.det := by
  have hd : A.charpoly.natDegree = 4 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have h0 : A.charpoly.coeff 0 = A.det := by
    have h := (Matrix.det_eq_sign_charpoly_coeff A).symm
    norm_num at h
    exact h
  have h4 : A.charpoly.coeff 4 = 1 := by simpa only [hd] using A.charpoly_monic.coeff_natDegree
  rw [steinbergCharPoly4_eq]
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ 4
  · interval_cases n <;> simp [matrixQuarticCoeff4,h0,h4,coeff_add,coeff_X_pow,
      C_mul_X_pow_eq_monomial, coeff_monomial]
  · have hlt : 4 < n := by omega
    have hlt' : A.charpoly.natDegree < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt']
    simp [coeff_add,coeff_X_pow,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_C,coeff_X,
      show n ≠ 0 by omega,show 1 ≠ n by omega,show 2 ≠ n by omega,show 3 ≠ n by omega,
      show n ≠ 4 by omega]

/-- A genuine cyclic matrix satisfies its companion recurrence; the last
column is derived directly from Cayley--Hamilton. -/
theorem mul_krylovFrame4_companion {F : Type*} [Field F] (A : Matrix (Fin 4) (Fin 4) F) :
    A * krylovFrame4 A = krylovFrame4 A *
      companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 A) A.det) := by
  let b := matrixQuarticCoeff4 A
  let c := A.det
  have hCH := Matrix.aeval_self_charpoly A
  rw [matrix_charpoly_eq_steinberg4,steinbergCharPoly4_eq] at hCH
  simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul] at hCH
  have hleft (i j : Fin 4) : (A * krylovFrame4 A) i j = (A ^ (j.val+1)) i 0 := by
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rfl
  ext i j
  rw [hleft]
  fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_four,krylovFrame4,companionMatrix4,
    quarticCompanionCoeff4]
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) F => M i 0) hCH
  change (A ^ 4) i 0 - b 0 * (A ^ 3) i 0 + b 1 * (A ^ 2) i 0 -
    b 2 * A i 0 + (c • (1 : Matrix (Fin 4) (Fin 4) F)) i 0 = 0 at hh
  rw [Matrix.smul_apply,smul_eq_mul] at hh
  dsimp only [b,c] at hh
  linear_combination hh

/-- Each regular elliptic rational GL(4) matrix is conjugate over ℚ to
the native companion of its characteristic polynomial. -/
theorem regularElliptic_conj_companion4 (g : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hg : IsRegularEllipticGL4Q g) :
    ∃ a : Matrix.GeneralLinearGroup (Fin 4) ℚ,
      (a⁻¹ * g * a).val = companionMatrix4
        (quarticCompanionCoeff4 (matrixQuarticCoeff4 g.val) g.val.det) := by
  let A := g.val
  have hK := krylovFrame4_det_ne_zero_of_irreducible A hg
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero (krylovFrame4 A) hK
  refine ⟨a,?_⟩
  change a.inv * A * krylovFrame4 A = _
  rw [Matrix.mul_assoc,mul_krylovFrame4_companion,← Matrix.mul_assoc]
  change (a.inv * a.val) * _ = _
  rw [a.inv_val,Matrix.one_mul]

end TruthMines.Results.GL4BeyondEndoscopy
