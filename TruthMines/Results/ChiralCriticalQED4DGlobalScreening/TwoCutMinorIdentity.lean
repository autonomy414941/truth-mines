/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TwoCutDeterminantMinorsAndLinkReflection
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.Tactic.Ring

/-!
# Exact complementary two-cut minors

The Jacobi signs from the two opposite inverse minors appear together
and multiply to one. Polynomial evaluation removes the invertibility
assumptions without limiting arguments.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix
open TruthMines.Core.NumberTheory.Transcendence

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private theorem compound_cut_product (A B : Matrix ι ι K) (c d : ι → K)
    (k : ℕ) (I : Set.powersetCard ι k) :
    (B * Matrix.diagonal d * A * Matrix.diagonal c).compound k I I =
      ∑ J : Set.powersetCard ι k, B.compound k I J * (∏ j ∈ J.val, d j) *
        A.compound k J I * (∏ i ∈ I.val, c i) := by
  rw [Matrix.compound_mul, Matrix.compound_mul, Matrix.compound_mul,
    Matrix.compound_diagonal, Matrix.compound_diagonal, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_mul]
  simp only [Matrix.mul_diagonal]

private theorem jacobi_paired_sign {k l : ℕ} (h : l + k = Fintype.card ι)
    (A B : Matrix ι ι K) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (I J : Set.powersetCard ι k) :
    (A.det * B.det) * (B⁻¹).compound k I J * (A⁻¹).compound k J I =
      A.compound l (Set.powersetCard.compl h I) (Set.powersetCard.compl h J) *
        B.compound l (Set.powersetCard.compl h J) (Set.powersetCard.compl h I) := by
  let p : Equiv.Perm ι := (enumSubCompl h J).symm.trans (enumSubCompl h I)
  let s : K := (Equiv.Perm.sign p : ℤ)
  have hs : s * s = 1 := by
    change (((Equiv.Perm.sign p : ℤ) : K) * ((Equiv.Perm.sign p : ℤ) : K)) = 1
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hr : (enumSubCompl h I).symm.trans (enumSubCompl h J) = p.symm := rfl
  have h₁ : s * A.det * (A⁻¹).compound k J I =
      A.compound l (Set.powersetCard.compl h I) (Set.powersetCard.compl h J) :=
    Matrix.compound_inv_apply h hA J I
  have h₂ := Matrix.compound_inv_apply h hB I J
  rw [hr, Equiv.Perm.sign_symm] at h₂
  change s * B.det * (B⁻¹).compound k I J = _ at h₂
  calc
    _ = (s * A.det * (A⁻¹).compound k J I) * (s * B.det * (B⁻¹).compound k I J) := by
      calc
        _ = _ * (s * s) := by rw [hs, mul_one]
        _ = _ := by ring
    _ = _ := by rw [h₁, h₂]

/-- Two-cut determinant formula for invertible half blocks. All signs
from each crossing subset pair cancel. -/
theorem twoCutDeterminant_of_units (A B : Matrix ι ι K) (c d : ι → K)
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (Matrix.fromBlocks A (-Matrix.diagonal c) (Matrix.diagonal d) B).det =
      twoCutMinorSum A B c d := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.mul_neg, sub_neg_eq_add]
  have hfac : B + Matrix.diagonal d * A⁻¹ * Matrix.diagonal c =
      B * (1 + B⁻¹ * Matrix.diagonal d * A⁻¹ * Matrix.diagonal c) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.one_mul]
  rw [hfac, Matrix.det_mul, det_one_add_compound_sum, ← mul_assoc, Finset.mul_sum]
  unfold twoCutMinorSum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [compound_cut_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  calc
    _ = (∏ i ∈ I.val, c i) * (∏ j ∈ J.val, d j) *
      ((A.det * B.det) * (B⁻¹).compound k.val I J * (A⁻¹).compound k.val J I) := by ring
    _ = _ := by
      rw [jacobi_paired_sign (Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)) A B hA hB I J]
      ring

private theorem map_twoCutMinorSum {S R : Type*} [CommRing S] [CommRing R]
    (f : S →+* R) (A B : Matrix ι ι S) (c d : ι → S) :
    f (twoCutMinorSum A B c d) =
      twoCutMinorSum (A.map f) (B.map f) (f ∘ c) (f ∘ d) := by
  unfold twoCutMinorSum
  simp only [map_sum, map_mul, map_prod, Matrix.compound_map, Matrix.map_apply,
    Function.comp_apply]

private theorem map_twoCutDet {S R : Type*} [CommRing S] [CommRing R]
    (f : S →+* R) (A B : Matrix ι ι S) (c d : ι → S) :
    f (Matrix.fromBlocks A (-Matrix.diagonal c) (Matrix.diagonal d) B).det =
      (Matrix.fromBlocks (A.map f) (-Matrix.diagonal (f ∘ c))
        (Matrix.diagonal (f ∘ d)) (B.map f)).det := by
  rw [RingHom.map_det]
  congr 1
  ext (i | i) (j | j) <;> by_cases h : i = j <;>
    simp [Matrix.fromBlocks, Matrix.map_apply, h]

private theorem twoCutDeterminant_left [Infinite K] (B : Matrix ι ι K)
    (c d : ι → K) (hB : IsUnit B.det) (A : Matrix ι ι K) :
    (Matrix.fromBlocks A (-Matrix.diagonal c) (Matrix.diagonal d) B).det =
      twoCutMinorSum A B c d := by
  let U := Matrix.mvPolynomialX ι ι K
  let V := B.map (MvPolynomial.C : K →+* MvPolynomial (ι × ι) K)
  let C₀ := (MvPolynomial.C : K →+* MvPolynomial (ι × ι) K) ∘ c
  let D₀ := (MvPolynomial.C : K →+* MvPolynomial (ι × ι) K) ∘ d
  let p := (Matrix.fromBlocks U (-Matrix.diagonal C₀) (Matrix.diagonal D₀) V).det
  let q := twoCutMinorSum U V C₀ D₀
  have hp (X : Matrix ι ι K) :
      (MvPolynomial.eval fun ij : ι × ι ↦ X ij.1 ij.2) p =
        (Matrix.fromBlocks X (-Matrix.diagonal c) (Matrix.diagonal d) B).det := by
    unfold p
    rw [map_twoCutDet]
    have hU : U.map (MvPolynomial.eval fun ij : ι × ι ↦ X ij.1 ij.2) = X :=
      Matrix.mvPolynomialX_mapMatrix_eval X
    rw [hU]
    simp [V, C₀, D₀, Matrix.map_map, Function.comp_def]
  have hq (X : Matrix ι ι K) :
      (MvPolynomial.eval fun ij : ι × ι ↦ X ij.1 ij.2) q = twoCutMinorSum X B c d := by
    unfold q
    rw [map_twoCutMinorSum]
    have hU : U.map (MvPolynomial.eval fun ij : ι × ι ↦ X ij.1 ij.2) = X :=
      Matrix.mvPolynomialX_mapMatrix_eval X
    rw [hU]
    simp [V, C₀, D₀, Matrix.map_map, Function.comp_def]
  have hpq : p = q := by
    apply MvPolynomial.eq_of_eval_eq_on_gl
    intro g
    rw [hp, hq]
    exact twoCutDeterminant_of_units _ _ c d
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) hB
  exact (hp A).symm.trans ((congrArg (MvPolynomial.eval fun ij : ι × ι ↦ A ij.1 ij.2)
    hpq).trans (hq A))

/-- The actual two-cut determinant identity, without any invertibility
assumption on either half block. -/
theorem twoCutDeterminant [Infinite K] (A B : Matrix ι ι K) (c d : ι → K) :
    (Matrix.fromBlocks A (-Matrix.diagonal c) (Matrix.diagonal d) B).det =
      twoCutMinorSum A B c d := by
  let U := A.map (MvPolynomial.C : K →+* MvPolynomial (ι × ι) K)
  let V := Matrix.mvPolynomialX ι ι K
  let C₀ := (MvPolynomial.C : K →+* MvPolynomial (ι × ι) K) ∘ c
  let D₀ := (MvPolynomial.C : K →+* MvPolynomial (ι × ι) K) ∘ d
  let p := (Matrix.fromBlocks U (-Matrix.diagonal C₀) (Matrix.diagonal D₀) V).det
  let q := twoCutMinorSum U V C₀ D₀
  have hp (X : Matrix ι ι K) :
      (MvPolynomial.eval fun ij : ι × ι ↦ X ij.1 ij.2) p =
        (Matrix.fromBlocks A (-Matrix.diagonal c) (Matrix.diagonal d) X).det := by
    unfold p
    rw [map_twoCutDet]
    have hV : V.map (MvPolynomial.eval fun ij : ι × ι ↦ X ij.1 ij.2) = X :=
      Matrix.mvPolynomialX_mapMatrix_eval X
    rw [hV]
    simp [U, C₀, D₀, Matrix.map_map, Function.comp_def]
  have hq (X : Matrix ι ι K) :
      (MvPolynomial.eval fun ij : ι × ι ↦ X ij.1 ij.2) q = twoCutMinorSum A X c d := by
    unfold q
    rw [map_twoCutMinorSum]
    have hV : V.map (MvPolynomial.eval fun ij : ι × ι ↦ X ij.1 ij.2) = X :=
      Matrix.mvPolynomialX_mapMatrix_eval X
    rw [hV]
    simp [U, C₀, D₀, Matrix.map_map, Function.comp_def]
  have hpq : p = q := by
    apply MvPolynomial.eq_of_eval_eq_on_gl
    intro g
    rw [hp, hq]
    exact twoCutDeterminant_left _ c d ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) A
  exact (hp B).symm.trans ((congrArg (MvPolynomial.eval fun ij : ι × ι ↦ B ij.1 ij.2)
    hpq).trans (hq B))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
