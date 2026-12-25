/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.WeylCharacterFormula
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.CauchySchur
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.List.OfFn

/-! # Schur functions of actual matrices

The monic characteristic remainder construction extends the ordinary
Schur polynomial to actual square matrices, with naturality under
coefficient ring maps and character multiplicities at eigenvalues.
The construction is polynomial even at multiple eigenvalues.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Polynomial Finset
open scoped Matrix Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {N : ℕ}

private theorem descentExponents_rev (i : Fin N) :
    descentExponents i = (Fin.revPerm i).val := by
  simp only [descentExponents, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- The Schur polynomial of a matrix, constructed from its actual
characteristic polynomial via monic remainder coefficient columns.
Both the coefficients and the exponents use descending order. -/
def matrixSchur {R : Type*} [CommRing R] (s : SchurPartition N)
    (A : Matrix (Fin N) (Fin N) R) : R :=
  (Matrix.of fun i j : Fin N =>
    (X^(s.val j + descentExponents j) %ₘ A.charpoly).coeff (descentExponents i)).det

theorem matrixSchur_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : SchurPartition N) (A : Matrix (Fin N) (Fin N) R) :
    f (matrixSchur s A) = matrixSchur s (A.map f) := by
  unfold matrixSchur
  rw [RingHom.map_det]
  congr 1
  ext i j
  change f ((X^(s.val j + descentExponents j) %ₘ A.charpoly).coeff (descentExponents i)) = _
  rw [← coeff_map, map_modByMonic _ A.charpoly_monic, Polynomial.map_pow, Polynomial.map_X,
    ← Matrix.charpoly_map]
  rfl

theorem matrixSchur_congr_charpoly {R : Type*} [CommRing R]
    (s : SchurPartition N) {A B : Matrix (Fin N) (Fin N) R} (h : A.charpoly=B.charpoly) :
    matrixSchur s A = matrixSchur s B := by
  simp only [matrixSchur,h]

private theorem matrixSchur_diagonal_alternant {R : Type*} [CommRing R] [Nontrivial R]
    (hN : 0<N) (s : SchurPartition N) (z : Fin N → R) :
    (Matrix.of fun i j : Fin N => z i ^ descentExponents j).det * matrixSchur s (diagonal z) =
      (Matrix.of fun i j : Fin N => z i ^ (s.val j + descentExponents j)).det := by
  rw [matrixSchur, ← Matrix.det_mul]
  congr 1
  ext i j
  have hroot : (diagonal z).charpoly.eval (z i)=0 := by
    rw [Matrix.charpoly_diagonal, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let k := s.val j + descentExponents j
  let p := (diagonal z).charpoly
  change (∑ a : Fin N, z i ^ descentExponents a * (X^k %ₘ p).coeff (descentExponents a)) =
    z i ^ k
  simp_rw [mul_comm (z i ^ _), descentExponents_rev]
  calc
    _ = ∑ a : Fin N, (X^k %ₘ p).coeff a.val * z i ^ a.val :=
      Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
    _ = _ := sum_monicRemainder_at_root hN p (Matrix.charpoly_monic (diagonal z))
      (by simp [p]) (z i) hroot k

/-- The symbolic diagonal evaluation is the canonical existing Schur
polynomial, not a second definition of the symmetric polynomial. -/
theorem matrixSchur_symbolic_diagonal (hN : 0<N) (s : SchurPartition N) :
    matrixSchur s (diagonal (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℂ)) =
      schurPolynomial s := by
  have h := matrixSchur_diagonal_alternant hN s
    (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℂ)
  have h' : polynomialAlternant (0 : Fin N → ℕ) *
      matrixSchur s (diagonal (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℂ)) =
      polynomialAlternant s.val := by
    simpa only [polynomialAlternant, Pi.zero_apply, zero_add] using h
  exact mul_left_cancel₀ polynomialAlternant_zero_ne_zero (h'.trans (schurPolynomial_bialternant s))

theorem matrixSchur_diagonal (hN : 0<N) (s : SchurPartition N) (z : Fin N → ℂ) :
    matrixSchur s (diagonal z) = MvPolynomial.eval z (schurPolynomial s) := by
  have h := matrixSchur_map (MvPolynomial.eval z) s
    (diagonal (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℂ))
  rw [matrixSchur_symbolic_diagonal hN s] at h
  have hm : (diagonal (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℂ)).map
      (MvPolynomial.eval z) = diagonal z := by
    ext i j
    by_cases h : i=j <;> simp [h,Matrix.diagonal]
  rw [hm] at h
  exact h.symm

/-- A characteristic spectrum with full algebraic multiplicity, without
assuming normality or diagonalizability of the matrix itself. -/
theorem exists_charpoly_diagonal (A : Matrix (Fin N) (Fin N) ℂ) :
    ∃ z : Fin N → ℂ, A.charpoly = (diagonal z).charpoly := by
  let l := A.charpoly.roots.toList
  have hl : l.length = N := by
    change A.charpoly.roots.toList.length = N
    rw [Multiset.length_toList, (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _))]
    simp
  let z : Fin N → ℂ := fun i => l.get (Fin.cast hl.symm i)
  have he : List.ofFn z = l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi1 hi2
      simp [z, List.get_eq_getElem]
  refine ⟨z, ?_⟩
  rw [Matrix.charpoly_diagonal, (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic]
  have hm : A.charpoly.roots = (l : Multiset ℂ) := (Multiset.coe_toList _).symm
  rw [hm, Multiset.map_coe, Multiset.prod_coe, ← he, List.map_ofFn, List.prod_ofFn]
  rfl

theorem matrixSchur_eq_eval_of_charpoly (hN : 0<N) (s : SchurPartition N)
    {A : Matrix (Fin N) (Fin N) ℂ} {z : Fin N → ℂ}
    (hz : A.charpoly = (diagonal z).charpoly) :
    matrixSchur s A = MvPolynomial.eval z (schurPolynomial s) :=
  (matrixSchur_congr_charpoly s hz).trans (matrixSchur_diagonal hN s z)

theorem trace_eq_sum_of_charpoly_diagonal
    {A : Matrix (Fin N) (Fin N) ℂ} {z : Fin N → ℂ}
    (hz : A.charpoly = (diagonal z).charpoly) :
    A.trace = ∑ i, z i := by
  rw [Matrix.trace_eq_sum_roots_charpoly, hz,
    ← Matrix.trace_eq_sum_roots_charpoly, Matrix.trace_diagonal]

open scoped Matrix.Norms.L2Operator in
theorem charpoly_diagonal_norm_le
    {A : Matrix (Fin N) (Fin N) ℂ} {z : Fin N → ℂ}
    (hz : A.charpoly = (diagonal z).charpoly) (i : Fin N) : ‖z i‖ ≤ ‖A‖ := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  apply spectrum.norm_le_norm_of_mem
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hz, Polynomial.IsRoot, Matrix.charpoly_diagonal,
    eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Matrix Schur functions are continuous on the whole space of matrices,
including all repeated-root configurations, by naturality in the ring
of continuous scalar functions. -/
theorem continuous_matrixSchur (s : SchurPartition N) :
    Continuous (matrixSchur s : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
  let M : Matrix (Fin N) (Fin N) C(Matrix (Fin N) (Fin N) ℂ,ℂ) :=
    Matrix.of fun i j => ⟨fun A => A i j, (continuous_apply j).comp (continuous_apply i)⟩
  let f := matrixSchur s M
  have he (A : Matrix (Fin N) (Fin N) ℂ) : f A = matrixSchur s A := by
    have h := matrixSchur_map (ContinuousMap.evalAlgHom ℂ ℂ A).toRingHom s M
    have hm : M.map (ContinuousMap.evalAlgHom ℂ ℂ A).toRingHom = A := by
      ext i j
      rfl
    rw [hm] at h
    exact h
  exact f.continuous.congr he

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
