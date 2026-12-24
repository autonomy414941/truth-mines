/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Adapted from cslib-community/cslib-frontier, revision
7c25159ebb6c524deab1ccb0128ec99b9b4c1baf.
Released under the Apache License 2.0; see TruthMines/Core/LICENSE-APACHE.
This port retains only the constructions needed for rational cyclic norm descent,
with imports, namespace, and compatibility changes for the current Core.
-/
module

public import TruthMines.Core.LinearAlgebra.Matrix.SmithDivisors
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# Frobenius rational canonical form

Existence and uniqueness of monic ordered invariant factors of matrices
over every field, using polynomial Smith normal form. This is the
rational-conjugacy input for the cyclic norm map.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.LinearAlgebra.FrobeniusRCF

open scoped BigOperators
open TruthMines.Core.LinearAlgebra.MatrixNormalForm

universe u v

private theorem diagonal_unit_scale {R : Type u} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} {s : Fin (min d d) → R} {w : Fin d → R}
    (hP : IsUnit P.det) (hPMQ : P * M * Q = smithDiagMatrix d d (min d d) s)
    (u : Fin d → Rˣ)
    (hu : ∀ i : Fin d, (u i : R) * s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩ = w i) :
    ∃ P' : Matrix (Fin d) (Fin d) R, IsUnit P'.det ∧ P' * M * Q = Matrix.diagonal w := by
  let D : Matrix (Fin d) (Fin d) R := Matrix.diagonal fun i => (u i : R)
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_iff.mpr fun i _ => (u i).isUnit
  refine ⟨D * P, by rw [Matrix.det_mul]; exact hD.mul hP, ?_⟩
  rw [Matrix.mul_assoc D P M, Matrix.mul_assoc D (P * M) Q, hPMQ]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [D, Matrix.diagonal_mul, smithDiagMatrix_min_apply, ↓reduceDIte,
      Matrix.diagonal_apply_eq]
    exact hu i
  · simp only [D, Matrix.diagonal_mul, smithDiagMatrix_min_apply, Fin.val_ne_of_ne hij,
      ↓reduceDIte, mul_zero, Matrix.diagonal_apply_ne _ hij]

private theorem det_blockDiagonal' {o : Type*} [Fintype o] [LinearOrder o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {R : Type*} [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun k _ => ?_
  let e : { p : (i : o) × m i // p.fst = k } ≃ m k :=
    { toFun := fun p => p.property ▸ p.val.snd
      invFun := fun x => ⟨⟨k, x⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ => by subst h; rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply,
    Matrix.blockDiagonal'_apply_eq, e, Equiv.coe_fn_symm_mk]

private theorem charmatrix_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {R : Type*} [CommRing R]
    (M : ∀ i, Matrix (m i) (m i) R) :
    Matrix.charmatrix (Matrix.blockDiagonal' M) =
      Matrix.blockDiagonal' fun i => Matrix.charmatrix (M i) := by
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  by_cases hk : k₁ = k₂
  · subst hk
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, Matrix.blockDiagonal'_apply_eq]
    · have hne : (⟨k₁, i⟩ : Σ k, m k) ≠ ⟨k₁, j⟩ := fun h => hij (eq_of_heq (Sigma.mk.inj h).2)
      simp only [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ hij]
  · have hne : (⟨k₁, i⟩ : Σ k, m k) ≠ ⟨k₂, j⟩ := fun h => hk (congrArg Sigma.fst h)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hk,
      map_zero, neg_zero]

/-- Frobenius companion matrix of a polynomial `f` of size `d × d`, with subdiagonal `1`s and last
column `-f.coeff i`. -/
noncomputable def companionMat {F : Type u} [CommRing F] (d : ℕ)
    (f : Polynomial F) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j =>
    (if j.val + 1 = i.val then (1 : F) else 0) +
    (if j.val = d - 1 then -f.coeff i.val else 0)

private theorem companionMat_mulVec_single_lt {F : Type u} [CommRing F] {d : ℕ}
    (f : Polynomial F) (k : ℕ) (hk : k + 1 < d) :
    (companionMat d f).mulVec (Pi.single (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k + 1, hk⟩ : Fin d) (1 : F) := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, companionMat, Matrix.of_apply, show k ≠ d - 1 by omega, ↓reduceIte,
    add_zero]
  by_cases hi : k + 1 = i.val
  · have heq : i = ⟨k + 1, hk⟩ := Fin.ext hi.symm
    subst heq
    simp only [↓reduceIte, Pi.single_eq_same]
  · have hne : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congrArg Fin.val h).symm
    simp only [hi, ↓reduceIte, Pi.single_eq_of_ne hne]

private theorem companionMat_pow_mulVec_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) (k : ℕ) (hk : k < d) :
    ((companionMat d f) ^ k).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k, hk⟩ : Fin d) (1 : F) := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk)]
    exact companionMat_mulVec_single_lt f k hk

private theorem companionMat_mulVec_last {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) :
    (companionMat d f).mulVec (Pi.single (⟨d - 1, by omega⟩ : Fin d) (1 : F)) =
      fun i : Fin d => -f.coeff i.val := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, companionMat, Matrix.of_apply, show d - 1 + 1 ≠ i.val by omega,
    ↓reduceIte, zero_add]

private theorem monic_eq_X_pow_add_sum {F : Type u} [CommRing F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    f = Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg, Finset.sum_range_succ, add_comm]
  rw [← hdeg, Polynomial.coeff_natDegree, hf.leadingCoeff, map_one, one_mul, hdeg]

/-- For any polynomial `g ∈ Polynomial.degreeLT F d` (i.e., `g.degree < d`), applying
`Polynomial.aeval (companionMat d f) g` to the first standard basis vector yields the coefficient
vector of `g`. -/
theorem aeval_companionMat_mulVec_single_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) {g : Polynomial F} (hg : g ∈ Polynomial.degreeLT F d) :
    (Polynomial.aeval (companionMat d f) g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      fun i : Fin d => g.coeff i.val := by
  have hsum : g = ∑ k ∈ Finset.range d, Polynomial.C (g.coeff k) * Polynomial.X ^ k := by
    by_cases hg0 : g = 0
    · subst hg0
      simp only [Polynomial.coeff_zero, map_zero, zero_mul, Finset.sum_const_zero]
    · exact g.as_sum_range_C_mul_X_pow'
        ((Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg))
  conv_lhs => rw [hsum]
  rw [map_sum]
  ext i
  simp only [Matrix.sum_mulVec, Finset.sum_apply, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)]
  · rw [companionMat_pow_mulVec_zero hd f i.val i.isLt, Pi.single_eq_same, mul_one]
  · intro k hk hki
    rw [companionMat_pow_mulVec_zero hd f k (Finset.mem_range.mp hk),
      Pi.single_eq_of_ne (fun h => hki (congrArg Fin.val h).symm), mul_zero]

private theorem aeval_companionMat_eq_zero_of_mulVec_zero {F : Type u} [CommRing F] {d : ℕ}
    (hd : 1 ≤ d) (f g : Polynomial F)
    (hkill0 : (Polynomial.aeval (companionMat d f) g).mulVec
      (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) = 0) :
    Polynomial.aeval (companionMat d f) g = 0 := by
  set C := companionMat d f
  ext i j
  have hcomm : Polynomial.aeval C g * C ^ j.val = C ^ j.val * Polynomial.aeval C g := by
    rw [show C ^ j.val = Polynomial.aeval C ((Polynomial.X : Polynomial F) ^ j.val) by
      rw [map_pow, Polynomial.aeval_X], ← map_mul, mul_comm, map_mul]
  have hj := congrFun (by
    rw [← companionMat_pow_mulVec_zero hd f j.val j.isLt, Matrix.mulVec_mulVec, hcomm,
      ← Matrix.mulVec_mulVec, hkill0, Matrix.mulVec_zero] :
      (Polynomial.aeval C g).mulVec (Pi.single j (1 : F)) = 0) i
  rwa [Matrix.mulVec_single_one] at hj

private theorem aeval_companionMat_self {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    Polynomial.aeval (companionMat d f) f = 0 := by
  apply aeval_companionMat_eq_zero_of_mulVec_zero hd f f
  set C := companionMat d f
  let g : Polynomial F := ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k
  have hg : g ∈ Polynomial.degreeLT F d :=
    Submodule.sum_mem _ fun k hk => by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
      exact Polynomial.monomial_coe_mem_degreeLT ⟨k, Finset.mem_range.mp hk⟩ (f.coeff k)
  conv_lhs => rw [monic_eq_X_pow_add_sum hf hdeg]
  rw [map_add, map_pow, Polynomial.aeval_X, Matrix.add_mulVec,
    show C ^ d = C * C ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd],
    ← Matrix.mulVec_mulVec, companionMat_pow_mulVec_zero hd f (d - 1) (by omega),
    companionMat_mulVec_last hd f, aeval_companionMat_mulVec_single_zero hd f hg]
  ext i
  simp only [g, Pi.add_apply, Pi.zero_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    i.isLt, ↓reduceIte, neg_add_cancel]

/-- Exact characteristic polynomial and minimal polynomial of a Frobenius companion matrix
[Frobenius1878] (valid for every `d : ℕ`, including `d = 0` where `f = 1`). -/
theorem charpoly_and_minpoly_companionMat {F : Type u} [Field F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    (companionMat d f).charpoly = f ∧ minpoly F (companionMat d f) = f := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg
    subst hf1
    exact ⟨Matrix.charpoly_isEmpty, minpoly.subsingleton F _⟩
  · have hmin : minpoly F (companionMat d f) = f := by
      symm
      refine minpoly.unique' F (companionMat d f) hf (aeval_companionMat_self hd hf hdeg)
        fun q hq => or_iff_not_imp_left.mpr fun hq0 haeval => ?_
      have hqmem : q ∈ Polynomial.degreeLT F d :=
        Polynomial.mem_degreeLT.mpr (by rwa [← hdeg, ← Polynomial.degree_eq_natDegree hf.ne_zero])
      have hv := aeval_companionMat_mulVec_single_zero hd f hqmem
      rw [haeval, Matrix.zero_mulVec] at hv
      have hq_eq : Polynomial.degreeLTEquiv F d ⟨q, hqmem⟩ = 0 :=
        funext fun i => (congrFun hv i).symm
      exact hq0 ((Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero hqmem).mp hq_eq)
    exact ⟨Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf (Matrix.charpoly_monic _)
      (by have h := Matrix.minpoly_dvd_charpoly (companionMat d f); rwa [hmin] at h)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hdeg]), hmin⟩

private theorem fin_sum_natDegree_eq_sum_map {F : Type u} [Semiring F] (fs : List (Polynomial F)) :
    ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree = (fs.map Polynomial.natDegree).sum := by
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]

/-- Block-diagonal direct sum of Frobenius companion matrices for a list `fs` of polynomials,
assembled via `Matrix.blockDiagonal'` and `finSigmaFinEquiv`. -/
noncomputable def companionBlockDiag {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) :
    Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F :=
  let hsum : ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree =
      (fs.map Polynomial.natDegree).sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
  (Matrix.blockDiagonal' fun k : Fin fs.length =>
    companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))).reindex
    (finSigmaFinEquiv.trans (finCongr hsum))
    (finSigmaFinEquiv.trans (finCongr hsum))

/-- Predicate that `fs` is a valid Frobenius rational-canonical-form invariant-factor list for `A`
(monic, positive-degree, divisibility-chained `f₀ ∣ f₁ ∣ ⋯`, degree sum `n`, similar via `IsConj`
to `A`). -/
def IsRCFList {F : Type u} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (fs : List (Polynomial F)) : Prop :=
  (∀ f ∈ fs, f.Monic) ∧
  (∀ f ∈ fs, 1 ≤ f.natDegree) ∧
  ∃ hsum : (fs.map Polynomial.natDegree).sum = n,
    fs.IsChain (· ∣ ·) ∧
    IsConj A
      ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm))

private theorem unimodular_equiv_of_eq {R : Type u} [CommRing R] {n : ℕ}
    {A B PA QA PB QB : Matrix (Fin n) (Fin n) R}
    (hPA : IsUnit PA.det) (hQA : IsUnit QA.det) (hPB : IsUnit PB.det) (hQB : IsUnit QB.det)
    (heq : PA * A * QA = PB * B * QB) :
    ∃ (P Q : Matrix (Fin n) (Fin n) R), IsUnit P.det ∧ IsUnit Q.det ∧ P * A * Q = B := by
  obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det PB).mpr hPB
  obtain ⟨uQ, huQ⟩ := (Matrix.isUnit_iff_isUnit_det QB).mpr hQB
  refine ⟨uP⁻¹.val * PA, QA * uQ⁻¹.val,
    (Matrix.det_mul _ PA).symm ▸ ((Matrix.isUnit_iff_isUnit_det _).mp uP⁻¹.isUnit).mul hPA,
    (Matrix.det_mul QA _).symm ▸ hQA.mul ((Matrix.isUnit_iff_isUnit_det _).mp uQ⁻¹.isUnit), ?_⟩
  calc uP⁻¹.val * PA * A * (QA * uQ⁻¹.val)
      = uP⁻¹.val * (PA * A * QA) * uQ⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = (uP⁻¹.val * uP.val) * B * (uQ.val * uQ⁻¹.val) := by
        rw [heq, ← huP, ← huQ]; simp only [Matrix.mul_assoc]
    _ = B := by rw [Units.inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

private theorem isConj_iff_charmatrix_equiv {F : Type u} [CommRing F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsConj A B ↔
      ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
        IsUnit P.det ∧ IsUnit Q.det ∧ P * Matrix.charmatrix A * Q = Matrix.charmatrix B := by
  constructor
  · rintro ⟨c, hc⟩
    have hunit : ∀ u : (Matrix (Fin n) (Fin n) F)ˣ, IsUnit (u.val.map Polynomial.C).det :=
      fun u => (show (u.val.map Polynomial.C).det = Polynomial.C u.val.det from
        (RingHom.map_det Polynomial.C u.val).symm) ▸
        ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit).map Polynomial.C
    refine ⟨c.val.map Polynomial.C, c⁻¹.val.map Polynomial.C, hunit c, hunit c⁻¹, ?_⟩
    rw [(Matrix.charmatrix_mul_map_C_of_mul_eq_mul hc.eq.symm).symm, Matrix.mul_assoc,
      ← Matrix.map_mul, Units.mul_inv, Matrix.map_one Polynomial.C (map_zero _) (map_one _),
      Matrix.mul_one]
  · rintro ⟨P, Q, hP, hQ, hPAQ⟩
    obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
    obtain ⟨uQ, huQ⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
    set p := matPolyEquiv P
    set p' := matPolyEquiv uP⁻¹.val
    set q' := matPolyEquiv uQ⁻¹.val
    have hm1 : p * (Polynomial.X - Polynomial.C A) = (Polynomial.X - Polynomial.C B) * q' := by
      have h1 : P * Matrix.charmatrix A = Matrix.charmatrix B * uQ⁻¹.val := by
        rw [← hPAQ, Matrix.mul_assoc, Matrix.mul_assoc, ← huQ, uQ.mul_inv, Matrix.mul_one]
      simpa only [map_mul, Matrix.matPolyEquiv_charmatrix] using congrArg matPolyEquiv h1
    have hpp' : p * p' = 1 := by rw [← map_mul, ← huP, uP.mul_inv, map_one]
    have hdiv : ∀ (M : Matrix (Fin n) (Fin n) F) (f : Polynomial (Matrix (Fin n) (Fin n) F)),
        ∃ (w : Polynomial (Matrix (Fin n) (Fin n) F)) (r : Matrix (Fin n) (Fin n) F),
          f = (Polynomial.X - Polynomial.C M) * w + Polynomial.C r := fun M f =>
      ⟨f /ₘ (Polynomial.X - Polynomial.C M), (f %ₘ (Polynomial.X - Polynomial.C M)).coeff 0, by
        have hrem := Polynomial.sum_modByMonic_coeff (p := f) (Polynomial.monic_X_sub_C M)
          (n := 1) (Polynomial.degree_X_sub_C_le M)
        simp only [Fin.sum_univ_one, Fin.val_zero, Polynomial.monomial_zero_left] at hrem
        rw [hrem, add_comm, Polynomial.modByMonic_add_div]⟩
    have hrem_zero : ∀ (w : Polynomial (Matrix (Fin n) (Fin n) F)) (r : Matrix (Fin n) (Fin n) F),
        (Polynomial.X - Polynomial.C B) * w + Polynomial.C r = 0 → r = 0 := fun w r h => by
      nontriviality Matrix (Fin n) (Fin n) F
      have hrem := (Polynomial.div_modByMonic_unique w (Polynomial.C r) (Polynomial.monic_X_sub_C B)
        ⟨by rw [add_comm, h], by compute_degree!⟩).2
      exact Polynomial.C_eq_zero.mp
        (Polynomial.zero_modByMonic (Polynomial.X - Polynomial.C B) ▸ hrem.symm)
    obtain ⟨u, P₀, hp⟩ := hdiv B p
    obtain ⟨v, R₀, hp'⟩ := hdiv A p'
    have hcomm_CP₀ : Polynomial.C P₀ * (Polynomial.X - Polynomial.C A) =
        (Polynomial.X - Polynomial.C B) * Polynomial.C P₀ + Polynomial.C (B * P₀ - P₀ * A) := by
      rw [mul_sub, sub_mul, (Polynomial.commute_X (Polynomial.C P₀)).symm, ← map_mul, ← map_mul,
        map_sub]
      abel
    have hPA : P₀ * A = B * P₀ := by
      refine (sub_eq_zero.mp (hrem_zero (u * (Polynomial.X - Polynomial.C A) + Polynomial.C P₀ - q')
        (B * P₀ - P₀ * A) ?_)).symm
      rw [← sub_eq_zero.mpr hm1, hp, add_mul, hcomm_CP₀, mul_sub, mul_add, mul_assoc]
      abel
    have hP₀R₀ : P₀ * R₀ = 1 := by
      refine sub_eq_zero.mp (hrem_zero (q' * v + u * Polynomial.C R₀) (P₀ * R₀ - 1) ?_)
      have hcancel : p * p' - 1 = 0 := by rw [hpp', sub_self]
      rw [← hcancel, hp', mul_add, mul_add, ← mul_assoc (Polynomial.X - Polynomial.C B),
        ← mul_assoc p, hm1, hp, add_mul, mul_assoc, mul_assoc, map_sub, map_mul, map_one]
      abel
    obtain ⟨c, hc⟩ :=
      (Matrix.isUnit_iff_isUnit_det P₀).mpr (Matrix.isUnit_det_of_right_inverse hP₀R₀)
    exact ⟨c, hc.symm ▸ hPA⟩

private theorem associated_prod_snf_det {R : Type u} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} {s : Fin (min d d) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPMQ : P * M * Q = smithDiagMatrix d d (min d d) s) :
    Associated (∏ i : Fin d, s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩) M.det := by
  let s' : Fin d → R := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have h1 := congrArg Matrix.det hPMQ
  rw [Matrix.det_mul, Matrix.det_mul, show smithDiagMatrix d d (min d d) s = Matrix.diagonal s' from
    Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp only [smithDiagMatrix_min_apply, ↓reduceDIte, Matrix.diagonal_apply_eq, s']
      · simp only [smithDiagMatrix_min_apply, Fin.val_ne_of_ne hij, ↓reduceDIte,
          Matrix.diagonal_apply_ne _ hij],
    Matrix.det_diagonal] at h1
  obtain ⟨u, hu⟩ := hP.mul hQ
  refine ⟨u⁻¹, ?_⟩
  calc (∏ i : Fin d, s' i) * (u⁻¹ : Rˣ) = (P.det * M.det * Q.det) * (u⁻¹ : Rˣ) := by rw [← h1]
    _ = M.det * ((P.det * Q.det) * (u⁻¹ : Rˣ)) := by ring
    _ = M.det := by rw [← hu, Units.mul_inv, mul_one]

private theorem charmatrix_companionMat_snf {F : Type u} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    ∃ (P Q : Matrix (Fin d) (Fin d) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionMat d f) * Q =
        Matrix.diagonal fun i : Fin d => if i.val = d - 1 then f else 1 := by
  set M := Matrix.charmatrix (companionMat d f)
  obtain ⟨P, Q, s, hP, hQ, hPMQ, hdvd⟩ := exists_smithNormalForm M
  let s' : Fin d → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_unit : IsUnit (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) := by
    let f_emb : Fin (d - 1) ↪o Fin d :=
      OrderEmbedding.ofStrictMono (fun r => ⟨r.val + 1, by omega⟩)
        (fun _ _ h => Nat.add_lt_add_right h 1)
    let g_emb : Fin (d - 1) ↪o Fin d :=
      OrderEmbedding.ofStrictMono (fun c => ⟨c.val, by omega⟩) (fun _ _ h => h)
    let N : Matrix (Fin (d - 1)) (Fin (d - 1)) (Polynomial F) := M.submatrix f_emb g_emb
    have hf_val : ∀ r : Fin (d - 1), (f_emb r).val = r.val + 1 := fun _ => rfl
    have hg_val : ∀ c : Fin (d - 1), (g_emb c).val = c.val := fun _ => rfl
    have hne_fg : ∀ (r c : Fin (d - 1)), c.val ≤ r.val → f_emb r ≠ g_emb c := fun r c hcr h => by
      have : r.val + 1 = c.val := congrArg Fin.val h
      omega
    have hN_tri : N.IsUpperTriangular := fun r c hcr => by
      have hcr' : c.val < r.val := hcr
      simp only [N, Matrix.submatrix_apply, M, Matrix.charmatrix_apply_ne _ _ _
        (hne_fg r c (le_of_lt hcr')), companionMat, Matrix.of_apply, hf_val, hg_val,
        show c.val + 1 ≠ r.val + 1 by omega, show c.val ≠ d - 1 by omega, ↓reduceIte, add_zero,
        map_zero, neg_zero]
    have hN_diag : ∀ r : Fin (d - 1), N r r = -1 := fun r => by
      simp only [N, Matrix.submatrix_apply, M, Matrix.charmatrix_apply_ne _ _ _
        (hne_fg r r le_rfl), companionMat, Matrix.of_apply, hf_val, hg_val, ↓reduceIte,
        show r.val ≠ d - 1 by omega, add_zero, map_one]
    have hN_unit : IsUnit N.det := by
      rw [Matrix.det_of_isUpperTriangular hN_tri]
      simp only [hN_diag, Finset.prod_const, Finset.card_fin]
      exact isUnit_one.neg.pow (d - 1)
    have hmem : N.det ∈ detDivisorIdeal M (d - 1) := Ideal.subset_span ⟨f_emb, g_emb, rfl⟩
    rw [detDivisorIdeal_eq_span_prod hP hQ hPMQ hdvd (k := d - 1) (by omega),
      Ideal.mem_span_singleton] at hmem
    exact isUnit_of_dvd_unit hmem hN_unit
  have hs_unit : ∀ i : Fin d, i.val < d - 1 → IsUnit (s' i) := fun i hi =>
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun r : Fin (d - 1) => s ⟨r.val, by omega⟩)
      (Finset.mem_univ ⟨i.val, hi⟩)) hprod_unit
  have hlast_assoc : Associated (s' ⟨d - 1, by omega⟩) f := by
    have hdet_assoc : Associated (∏ i : Fin d, s' i) f :=
      (charpoly_and_minpoly_companionMat hf hdeg).left ▸ associated_prod_snf_det hP hQ hPMQ
    have hsplit : (∏ i : Fin d, s' i) =
        (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) * s' ⟨d - 1, by omega⟩ := by
      rw [← Fintype.prod_equiv (finCongr (Nat.sub_add_cancel hd).symm).symm
        (fun j : Fin ((d - 1) + 1) => s' ⟨j.val, by omega⟩) s' (fun _ => by congr 1),
        Fin.prod_univ_castSucc]
      rfl
    obtain ⟨u, hu⟩ := hprod_unit
    exact Associated.trans ⟨u, by ring⟩ (hu ▸ hsplit ▸ hdet_assoc)
  have hscale : ∀ i : Fin d, ∃ u : (Polynomial F)ˣ,
      (u : Polynomial F) * s' i = if i.val = d - 1 then f else 1 := fun i => by
    by_cases hi : i.val = d - 1
    · obtain ⟨u, hu⟩ := hlast_assoc
      refine ⟨u, ?_⟩
      simp only [hi, ↓reduceIte]
      rw [show i = ⟨d - 1, by omega⟩ from Fin.ext hi, mul_comm, hu]
    · obtain ⟨u, hu⟩ := hs_unit i (by omega)
      exact ⟨u⁻¹, by simp only [hi, ↓reduceIte, ← hu, Units.inv_mul]⟩
  choose u hu using hscale
  obtain ⟨P', hP', hP'eq⟩ := diagonal_unit_scale hP hPMQ u hu
  exact ⟨P', Q, hP', hQ, hP'eq⟩

private theorem length_le_sum_natDegree {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    fs.length ≤ (fs.map Polynomial.natDegree).sum := by
  induction fs with
  | nil => simp only [List.length_nil, List.map_nil, List.sum_nil, le_refl]
  | cons f rest ih =>
    have hf := hdeg f (List.mem_cons_self ..)
    have hrest := ih fun g hg => hdeg g (List.mem_cons_of_mem f hg)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem isChain_dvd_getElem {R : Type*} [CommRing R] {fs : List R}
    (hchain : fs.IsChain (· ∣ ·)) {i j : ℕ} (hij : i ≤ j) (hj : j < fs.length) :
    fs[i]'(lt_of_le_of_lt hij hj) ∣ fs[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact dvd_refl _
  · exact (List.pairwise_iff_getElem.mp hchain.pairwise) i j (lt_of_lt_of_le hlt (le_of_lt hj))
      hj hlt

private theorem charmatrix_companionBlockDiag_snf {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    ∃ (P Q : Matrix (Fin (fs.map Polynomial.natDegree).sum)
        (Fin (fs.map Polynomial.natDegree).sum) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionBlockDiag fs) * Q =
        Matrix.diagonal fun i : Fin (fs.map Polynomial.natDegree).sum =>
          (List.replicate ((fs.map Polynomial.natDegree).sum - fs.length) 1 ++
            fs)[i.val]?.getD 1 := by
  let s := fs.length
  let d : Fin s → ℕ := fun k => (fs[k.val]'(k.isLt)).natDegree
  let N := (fs.map Polynomial.natDegree).sum
  let ι := (k : Fin s) × Fin (d k)
  let e : ι ≃ Fin N := finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))
  have hsN : s ≤ N := length_le_sum_natDegree fs hdeg
  choose Pk Qk hPk hQk hSNFk using fun k : Fin s =>
    charmatrix_companionMat_snf (hdeg _ (List.getElem_mem k.isLt))
      (hmonic _ (List.getElem_mem k.isLt)) rfl
  let P := Matrix.blockDiagonal' Pk
  let Q := Matrix.blockDiagonal' Qk
  have hP : IsUnit P.det := det_blockDiagonal' Pk ▸ IsUnit.prod_iff.mpr fun k _ => hPk k
  have hQ : IsUnit Q.det := det_blockDiagonal' Qk ▸ IsUnit.prod_iff.mpr fun k _ => hQk k
  have hblk : P * Matrix.charmatrix (Matrix.blockDiagonal' fun k : Fin s =>
      companionMat (d k) (fs[k.val]'(k.isLt))) * Q =
      Matrix.diagonal fun p : ι => if p.2.val = d p.1 - 1 then fs[p.1.val]'(p.1.isLt) else 1 := by
    rw [charmatrix_blockDiagonal', ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    dsimp only [d]
    simp_rw [hSNFk]
    exact Matrix.blockDiagonal'_diagonal _
  let isLast : ι → Prop := fun p => p.2.val = d p.1 - 1
  let eLast : Fin s ≃ { p : ι // isLast p } :=
    { toFun := fun k =>
        ⟨⟨k, ⟨d k - 1, Nat.sub_lt (hdeg _ (List.getElem_mem k.isLt)) Nat.zero_lt_one⟩⟩, rfl⟩
      invFun := fun p => p.val.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨k, i⟩, hi⟩ => Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))) }
  have hcard_notLast : Fintype.card (Fin (N - s)) = Fintype.card { p : ι // ¬ isLast p } := by
    have hsum := Fintype.card_subtype_compl isLast
    rw [Fintype.card_congr e, ← Fintype.card_congr eLast,
      Fintype.card_fin, Fintype.card_fin] at hsum
    rw [Fintype.card_fin]
    omega
  let σ : Fin N ≃ ι :=
    ((finCongr (Nat.sub_add_cancel hsN).symm).trans finSumFinEquiv.symm).trans
      (((Fintype.equivOfCardEq hcard_notLast).sumCongr eLast).trans
        (Equiv.sumComm _ _ |>.trans (Equiv.sumCompl isLast)))
  let π : Equiv.Perm (Fin N) := σ.trans e
  have hdet_perm : ∀ M : Matrix ι ι (Polynomial F), IsUnit M.det →
      IsUnit (M.submatrix σ e.symm).det := fun M hM => by
    rw [show M.submatrix σ e.symm = (M.submatrix e.symm e.symm).submatrix π id from
        Matrix.ext fun i j => by simp only [Matrix.submatrix_apply, π, Equiv.trans_apply,
          Equiv.symm_apply_apply, id_eq],
      Matrix.det_permute, Matrix.det_submatrix_equiv_self]
    exact ((Equiv.Perm.sign π).map (Int.castRingHom (Polynomial F)).toMonoidHom).isUnit.mul hM
  refine ⟨P.submatrix σ e.symm, Q.submatrix e.symm σ, hdet_perm P hP,
    Matrix.det_transpose (Q.submatrix e.symm σ) ▸
      hdet_perm Q.transpose (Matrix.det_transpose Q ▸ hQ), ?_⟩
  rw [companionBlockDiag, Matrix.charmatrix_reindex, Matrix.reindex_apply,
    ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
    ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, hblk]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    have hlen_pad : (List.replicate (N - s) (1 : Polynomial F) ++ fs).length = N := by
      simp only [List.length_append, List.length_replicate, s]; omega
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
    rw [List.getElem?_eq_getElem (hlen_pad.symm ▸ i.isLt), Option.getD_some, List.getElem_append]
    by_cases hi : i.val < N - s
    · have hnot : ¬ isLast (σ i) := by
        simp only [σ, Equiv.trans_apply,
          show finCongr (Nat.sub_add_cancel hsN).symm i = Fin.castAdd s ⟨i.val, hi⟩ from
            Fin.ext rfl,
          finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.sumComm_apply, Sum.swap_inl, Equiv.sumCompl_apply_inr]
        exact ((Fintype.equivOfCardEq hcard_notLast) ⟨i.val, hi⟩).property
      simp only [show ¬ (σ i).2.val = d (σ i).1 - 1 from hnot, List.length_replicate,
        show i.val < (fs.map Polynomial.natDegree).sum - fs.length from hi,
        ↓reduceIte, ↓reduceDIte, List.getElem_replicate]
    · have hσ : σ i = (eLast ⟨i.val - (N - s), by omega⟩).val := by
        simp only [σ, Equiv.trans_apply,
          show finCongr (Nat.sub_add_cancel hsN).symm i =
            Fin.natAdd (N - s) ⟨i.val - (N - s), by omega⟩ from
            Fin.ext (Nat.add_sub_of_le (not_lt.mp hi)).symm,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.sumComm_apply, Sum.swap_inr, Equiv.sumCompl_apply_inl]
      rw [hσ]
      simp only [eLast, Equiv.coe_fn_mk, List.length_replicate,
        show ¬ i.val < (fs.map Polynomial.natDegree).sum - fs.length from hi,
        ↓reduceIte, ↓reduceDIte]
      rfl
  · simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (σ.injective.ne hij),
      Matrix.diagonal_apply_ne _ hij]

private theorem isRCFList_charmatrix_snf {F : Type u} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} {fs : List (Polynomial F)} (hrcf : IsRCFList A fs) :
    let d : Fin (min n n) → Polynomial F :=
      fun i => (List.replicate (n - fs.length) 1 ++ fs)[i.val]?.getD 1
    ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix A * Q = smithDiagMatrix n n (min n n) d ∧
      (∀ i j : Fin (min n n), i ≤ j → d i ∣ d j) ∧
      (∀ i : Fin (min n n), (d i).Monic) := by
  rcases hrcf with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
  have hlen : fs.length ≤ n := hsum ▸ length_le_sum_natDegree fs hdeg
  have hpad_len : (List.replicate (n - fs.length) (1 : Polynomial F) ++ fs).length = n := by
    simp only [List.length_append, List.length_replicate]; omega
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hPAQ₀⟩ := (isConj_iff_charmatrix_equiv _ _).mp hsim
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hSNF₁⟩ := charmatrix_companionBlockDiag_snf fs hmonic hdeg
  let e : Fin (fs.map Polynomial.natDegree).sum ≃ Fin n := finCongr hsum
  let P₁' := P₁.submatrix e.symm e.symm
  let Q₁' := Q₁.submatrix e.symm e.symm
  refine ⟨P₁' * P₀, Q₀ * Q₁',
    by rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self]; exact hP₁.mul hP₀,
    by rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self]; exact hQ₀.mul hQ₁, ?_, ?_, ?_⟩
  · have hcm_sub : Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) =
        (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm := by
      simpa only [Matrix.reindex_apply, e, finCongr_symm] using
        Matrix.charmatrix_reindex e (M := companionBlockDiag fs)
    rw [show (P₁' * P₀) * Matrix.charmatrix A * (Q₀ * Q₁') =
        P₁' * (P₀ * Matrix.charmatrix A * Q₀) * Q₁' by simp only [Matrix.mul_assoc],
      hPAQ₀, hcm_sub,
      show P₁' * (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm * Q₁' =
        (P₁ * Matrix.charmatrix (companionBlockDiag fs) * Q₁).submatrix e.symm e.symm by
        simp only [P₁', Q₁', ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm],
      hSNF₁]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, smithDiagMatrix_min_apply,
        ↓reduceDIte, e, finCongr_symm, finCongr_apply, Fin.val_cast, hsum]
    · simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (e.symm.injective.ne hij),
        smithDiagMatrix_min_apply, Fin.val_ne_of_ne hij, ↓reduceDIte]
  · intro i j hij
    have hi : i.val < (List.replicate (n - fs.length) (1 : Polynomial F) ++ fs).length :=
      hpad_len.symm ▸ Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left n n)
    have hj : j.val < (List.replicate (n - fs.length) (1 : Polynomial F) ++ fs).length :=
      hpad_len.symm ▸ Nat.lt_of_lt_of_le j.isLt (Nat.min_le_left n n)
    dsimp only
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
      Option.getD_some, List.getElem_append, List.getElem_append]
    split_ifs with h1 h2 h2
    · rw [List.getElem_replicate, List.getElem_replicate]
    · rw [List.getElem_replicate]; exact one_dvd _
    · simp only [List.length_replicate] at h1 h2; have : i.val ≤ j.val := hij; omega
    · simp only [List.length_replicate] at h1 h2 ⊢
      exact isChain_dvd_getElem hchain (by have : i.val ≤ j.val := hij; omega) _
  · intro i
    have hi : i.val < (List.replicate (n - fs.length) (1 : Polynomial F) ++ fs).length :=
      hpad_len.symm ▸ Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left n n)
    dsimp only
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    rcases List.mem_append.mp (List.getElem_mem hi) with h1 | h2
    · exact (List.eq_of_mem_replicate h1).symm ▸ Polynomial.monic_one
    · exact hmonic _ h2

private theorem rcfList_unique {F : Type u} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    {fs gs : List (Polynomial F)} (hfs : IsRCFList A fs) (hgs : IsRCFList A gs) : gs = fs := by
  classical
  obtain ⟨Pa, Qa, hPa, hQa, hSNFa, hdvda, hmona⟩ := isRCFList_charmatrix_snf hgs
  obtain ⟨Pb, Qb, hPb, hQb, hSNFb, hdvdb, hmonb⟩ := isRCFList_charmatrix_snf hfs
  have hassoc := smithNormalForm_associated_unique hPa hQa hSNFa hdvda hPb hQb hSNFb hdvdb
  have hpad_len : ∀ l : List (Polynomial F), IsRCFList A l →
      (List.replicate (n - l.length) (1 : Polynomial F) ++ l).length = n :=
    fun l ⟨_, hdeg, hsum, _, _⟩ => by
      rw [List.length_append, List.length_replicate]
      exact Nat.sub_add_cancel (hsum ▸ length_le_sum_natDegree l hdeg)
  have hpad_eq : List.replicate (n - gs.length) (1 : Polynomial F) ++ gs =
      List.replicate (n - fs.length) (1 : Polynomial F) ++ fs := by
    refine List.ext_getElem ((hpad_len gs hgs).trans (hpad_len fs hfs).symm) fun i hgi hfi => ?_
    have hi : i < min n n := Nat.lt_min.mpr ⟨(hpad_len gs hgs) ▸ hgi, (hpad_len gs hgs) ▸ hgi⟩
    simpa only [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hfi, Option.getD_some] using
      Polynomial.eq_of_monic_of_associated (hmona ⟨i, hi⟩) (hmonb ⟨i, hi⟩) (hassoc ⟨i, hi⟩)
  have hfilter : ∀ l : List (Polynomial F), (∀ f ∈ l, 1 ≤ f.natDegree) →
      (List.replicate (n - l.length) (1 : Polynomial F) ++ l).filter
        (fun p => decide (p ≠ 1)) = l := fun l hl => by
    simp only [List.filter_append, List.filter_replicate, decide_eq_false (not_not.mpr rfl),
      Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact List.filter_eq_self.mpr fun p hp => decide_eq_true fun hp1 =>
      Nat.not_lt.mpr (hl p hp) (hp1 ▸ (Polynomial.natDegree_one (R := F)).symm ▸ Nat.zero_lt_one)
  rw [← hfilter gs hgs.2.1, ← hfilter fs hfs.2.1, hpad_eq]

/-- Existence and uniqueness of Frobenius's rational canonical form over every field `F`
[Frobenius1878; Frobenius1879] (including `n = 0` with unique `fs = []`). -/
theorem existsUnique_rcfList (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃! fs : List (Polynomial F), IsRCFList A fs := by
  classical
  obtain ⟨P, Q, s, hP, hQ, hPAQ, hdvd⟩ := exists_smithNormalForm (Matrix.charmatrix A)
  let s' : Fin n → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_assoc := associated_prod_snf_det hP hQ hPAQ
  have hs_ne : ∀ i : Fin n, s' i ≠ 0 := fun i hi =>
    (Matrix.charpoly_monic A).ne_zero ((associated_zero_iff_eq_zero _).mp
      ((Finset.prod_eq_zero (Finset.mem_univ i) hi ▸ hprod_assoc).symm))
  let u : Fin n → (Polynomial F)ˣ := fun i => (Polynomial.isUnit_C.mpr
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i))).isUnit).unit
  let d' : Fin n → Polynomial F := fun i => (u i : Polynomial F) * s' i
  have hd'_monic : ∀ i : Fin n, (d' i).Monic := fun i => by
    simp only [d', u, IsUnit.unit_spec, Polynomial.Monic, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i))]
  have hd'_assoc : ∀ i : Fin n, Associated (s' i) (d' i) := fun i => ⟨u i, mul_comm _ _⟩
  have hd'_dvd : ∀ i j : Fin n, i ≤ j → d' i ∣ d' j := fun i j hij =>
    (hd'_assoc i).symm.dvd.trans ((hdvd _ _ hij).trans (hd'_assoc j).dvd)
  have hsum_d' : ∑ i : Fin n, (d' i).natDegree = n := by
    simpa only [Polynomial.natDegree_prod _ _ (fun i _ => (hd'_monic i).ne_zero),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      congrArg Polynomial.natDegree <| Polynomial.eq_of_monic_of_associated
        (Polynomial.monic_prod_of_monic _ _ fun i _ => hd'_monic i) (Matrix.charpoly_monic A)
        ((Associated.prod Finset.univ d' s' fun i _ => (hd'_assoc i).symm).trans hprod_assoc)
  let l : List (Polynomial F) := List.ofFn d'
  let pref := l.takeWhile (fun p => decide (p = 1))
  let fs := l.dropWhile (fun p => decide (p = 1))
  have hl_split : pref ++ fs = l := List.takeWhile_append_dropWhile
  have hpref_rep : List.replicate (n - fs.length) (1 : Polynomial F) ++ fs = l := by
    have hlen_split : pref.length + fs.length = n := by
      simpa only [l, List.length_append, List.length_ofFn] using congrArg List.length hl_split
    rwa [show List.replicate (n - fs.length) (1 : Polynomial F) = pref from
      (List.eq_replicate_iff.mpr ⟨show pref.length = n - fs.length by omega, fun p hp =>
        of_decide_eq_true (List.mem_takeWhile_imp
          (p := fun q : Polynomial F => decide (q = 1)) hp)⟩).symm]
  have hfs_chain : fs.IsChain (· ∣ ·) :=
    (List.isChain_iff_getElem.mpr fun i _ => by
      simp only [l, List.getElem_ofFn]; exact hd'_dvd _ _ (Nat.le_succ i)).suffix
      (hl_split ▸ List.suffix_append pref fs)
  have hfs_monic : ∀ f ∈ fs, f.Monic := fun f hf =>
    let ⟨j, hj⟩ := List.mem_ofFn.mp (hl_split ▸ List.mem_append_right pref hf)
    hj ▸ hd'_monic j
  have hfs_deg : ∀ f ∈ fs, 1 ≤ f.natDegree := fun f hf => by
    by_contra h0
    obtain ⟨f₀, rest, hfs_eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hf)
    have hf₀_ne : f₀ ≠ 1 := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using
        List.find?_some ((List.find?_not_eq_head?_dropWhile _ l).trans (congrArg List.head? hfs_eq))
    have hdvd1 : f₀ ∣ 1 :=
      (Polynomial.eq_one_of_monic_natDegree_zero (hfs_monic f hf) (by omega)) ▸
        (List.mem_cons.mp (hfs_eq ▸ hf)).elim (fun h : f = f₀ => h ▸ dvd_refl f)
          ((List.pairwise_cons.mp (hfs_eq ▸ hfs_chain).pairwise).1 f)
    exact hf₀_ne (Polynomial.eq_one_of_monic_natDegree_zero
      (hfs_monic f₀ (hfs_eq ▸ List.mem_cons_self ..))
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1)))
  have hfs_sum : (fs.map Polynomial.natDegree).sum = n := by
    simpa only [List.map_append, List.map_replicate, Polynomial.natDegree_one, List.sum_append,
      List.sum_replicate, smul_zero, zero_add, l, List.map_ofFn, Function.comp_apply,
      List.sum_ofFn, hsum_d'] using
      congrArg (fun xs => (xs.map Polynomial.natDegree).sum) hpref_rep
  have hsim : IsConj A
      ((companionBlockDiag fs).submatrix (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) := by
    rw [isConj_iff_charmatrix_equiv]
    obtain ⟨P₁, hP₁, h1⟩ := diagonal_unit_scale hP hPAQ u fun _ => rfl
    obtain ⟨P₂, Q₂, hP₂, hQ₂, h2⟩ := charmatrix_companionBlockDiag_snf fs hfs_monic hfs_deg
    let e := finCongr hfs_sum
    have h2' : (P₂.reindex e e) * Matrix.charmatrix ((companionBlockDiag fs).reindex e e) *
        (Q₂.reindex e e) = Matrix.diagonal d' := by
      rw [Matrix.charmatrix_reindex]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm, h2,
        Matrix.submatrix_diagonal_equiv]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      simp only [Function.comp_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast,
        hfs_sum, hpref_rep, l, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    exact unimodular_equiv_of_eq hP₁ hQ ((Matrix.det_reindex_self e P₂).symm ▸ hP₂)
      ((Matrix.det_reindex_self e Q₂).symm ▸ hQ₂) (h1.trans h2'.symm)

  exact ⟨fs, ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩,
    fun gs hgs => rcfList_unique ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩ hgs⟩


private theorem map_smith_diagonal {F K : Type*} [Field F] [Field K]
    (f : F →+* K) {n : ℕ} {M P Q : Matrix (Fin n) (Fin n) (Polynomial F)}
    {d : Fin (min n n) → Polynomial F}
    (h : P * M * Q = smithDiagMatrix n n (min n n) d) :
    P.map (Polynomial.mapRingHom f) * M.map (Polynomial.mapRingHom f) *
      Q.map (Polynomial.mapRingHom f) =
      smithDiagMatrix n n (min n n) (fun i => (d i).map f) := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]
  ext i j
  by_cases hij : i.val = j.val
  · simp only [Matrix.map_apply, smithDiagMatrix_min_apply, hij, ↓reduceDIte,
      Polynomial.coe_mapRingHom]
  · simp only [Matrix.map_apply, smithDiagMatrix_min_apply, hij, ↓reduceDIte, map_zero]

private theorem unit_det_map {F K : Type*} [Field F] [Field K] (f : F →+* K)
    {n : ℕ} {P : Matrix (Fin n) (Fin n) (Polynomial F)} (h : IsUnit P.det) :
    IsUnit (P.map (Polynomial.mapRingHom f)).det := by
  rw [show (P.map (Polynomial.mapRingHom f)).det = (Polynomial.mapRingHom f) P.det from
      (RingHom.map_det (Polynomial.mapRingHom f) P).symm]
  exact h.map (Polynomial.mapRingHom f)

private theorem padded_factors_map {F K : Type*} [Field F] [Field K] (f : F →+* K)
    (fs : List (Polynomial F)) (n i : ℕ) :
    ((List.replicate (n - (fs.map (Polynomial.map f)).length) 1 ++
      fs.map (Polynomial.map f))[i]?.getD 1) =
    ((List.replicate (n - fs.length) 1 ++ fs)[i]?.getD 1).map f := by
  rw [List.length_map, ← Polynomial.map_one f, ← List.map_replicate, ← List.map_append,
    List.getElem?_map, Option.getD_map]

private theorem IsRCFList.congr {F : Type*} [Field F]
    {n : ℕ} {A B : Matrix (Fin n) (Fin n) F} {fs : List (Polynomial F)}
    (h : IsRCFList A fs) (hab : IsConj A B) : IsRCFList B fs := by
  obtain ⟨hm, hd, hs, hc, h⟩ := h
  exact ⟨hm, hd, hs, hc, hab.symm.trans h⟩

private theorem isConj_of_same_rcf {F : Type*} [Field F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} {fs : List (Polynomial F)}
    (ha : IsRCFList A fs) (hb : IsRCFList B fs) : IsConj A B := by
  obtain ⟨_, _, hs, _, ha⟩ := ha
  obtain ⟨_, _, ht, _, hb⟩ := hb
  exact ha.trans hb.symm

/-- Frobenius invariant factors commute with any extension of scalars. -/
theorem IsRCFList.map {F K : Type*} [Field F] [Field K] (f : F →+* K)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {fs : List (Polynomial F)}
    (h : IsRCFList A fs) : IsRCFList (A.map f) (fs.map (Polynomial.map f)) := by
  classical
  let gs := fs.map (Polynomial.map f)
  obtain ⟨hm, hd, hs, hc, ha⟩ := h
  have gm : ∀ p ∈ gs, p.Monic := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (hm q hq).map f
  have gd : ∀ p ∈ gs, 1 ≤ p.natDegree := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa only [Polynomial.natDegree_map f] using hd q hq
  have gc : gs.IsChain (· ∣ ·) :=
    List.isChain_map_of_isChain (Polynomial.map f)
      (fun _ _ hp => Polynomial.map_dvd f hp) hc
  have gt : (gs.map Polynomial.natDegree).sum = n := by
    simp only [gs, List.map_map, Function.comp_def, Polynomial.natDegree_map, hs]
  let C := (companionBlockDiag gs).submatrix (finCongr gt.symm) (finCongr gt.symm)
  have hC : IsRCFList C gs := ⟨gm, gd, gt, gc, IsConj.refl _⟩
  obtain ⟨P,Q,hP,hQ,hPQ,_,_⟩ := isRCFList_charmatrix_snf
    (show IsRCFList A fs from ⟨hm,hd,hs,hc,ha⟩)
  obtain ⟨U,V,hU,hV,hUV,_,_⟩ := isRCFList_charmatrix_snf hC
  have hmap := map_smith_diagonal f hPQ
  rw [show A.charmatrix.map (Polynomial.mapRingHom f) = (A.map f).charmatrix from
    (Matrix.charmatrix_map A f).symm] at hmap
  have heq : (fun i : Fin (min n n) =>
      ((List.replicate (n - fs.length) 1 ++ fs)[i.val]?.getD 1).map f) =
      (fun i : Fin (min n n) => (List.replicate (n - gs.length) 1 ++ gs)[i.val]?.getD 1) :=
    funext fun i => (padded_factors_map f fs n i.val).symm
  rw [heq, ← hUV] at hmap
  exact ⟨gm,gd,gt,gc,(isConj_iff_charmatrix_equiv _ _).mpr
    (unimodular_equiv_of_eq (unit_det_map f hP) (unit_det_map f hQ) hU hV hmap)⟩

/-- Noether–Deuring for similarity of matrices over any field extension. -/
theorem isConj_map_iff {F K : Type*} [Field F] [Field K] (f : F →+* K)
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    IsConj (A.map f) (B.map f) ↔ IsConj A B := by
  refine ⟨fun hab => ?_, fun hab => (RingHom.mapMatrix f).toMonoidHom.map_isConj hab⟩
  obtain ⟨fs,hfs,_⟩ := existsUnique_rcfList F A
  obtain ⟨gs,hgs,_⟩ := existsUnique_rcfList F B
  have heq := rcfList_unique ((hfs.map f).congr hab) (hgs.map f)
  have heq' : gs = fs :=
    List.map_injective_iff.mpr (Polynomial.map_injective f f.injective) heq
  subst gs
  exact isConj_of_same_rcf hfs hgs

private theorem exists_list_lift {α β : Type*} (f : α → β) (xs : List β)
    (h : ∀ x ∈ xs, x ∈ Set.range f) : ∃ ys : List α, ys.map f = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys,hys⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, by simp [hy,hys]⟩

/-- A conjugacy class invariant under a coefficient automorphism descends to
the field of fixed coefficients. No separability of the matrix polynomial
or semisimplicity is required. -/
theorem exists_conj_of_invariant_class {F K : Type*} [Field F] [Field K]
    (f : F →+* K) (σ : K →+* K) (hfixed : ∀ x, σ x = x → x ∈ Set.range f)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (ha : IsConj A (A.map σ)) :
    ∃ B : Matrix (Fin n) (Fin n) F, IsConj A (B.map f) := by
  classical
  obtain ⟨fs,hfs,_⟩ := existsUnique_rcfList K A
  have hf := rcfList_unique hfs (((hfs.map σ).congr ha.symm))
  have hf' : ∀ p ∈ fs, p.map σ = p := by
    intro p hp
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    have h := List.ext_getElem_iff.mp hf |>.2 i (by simpa using hi) hi
    simpa only [List.getElem_map, he] using h
  have hcoeff : ∀ p ∈ fs, p ∈ Set.range (Polynomial.map f) := by
    intro p hp
    apply (Polynomial.mem_map_range f).mpr
    intro k
    exact hfixed _ (by simpa only [Polynomial.coeff_map] using
      (congrArg (fun q : Polynomial K => q.coeff k) (hf' p hp)))
  obtain ⟨rs,hrs⟩ := exists_list_lift (Polynomial.map f) fs hcoeff
  obtain ⟨hm,hd,hs,hc,ha⟩ := hfs
  have rm : ∀ p ∈ rs, p.Monic := fun p hp =>
    Polynomial.monic_map_iff.mp (hm _ (hrs ▸ List.mem_map_of_mem hp))
  have rd : ∀ p ∈ rs, 1 ≤ p.natDegree := fun p hp => by
    have hp' : p.map f ∈ fs := hrs ▸ List.mem_map_of_mem hp
    have h := hd (p.map f) hp'
    rwa [Polynomial.natDegree_map f] at h
  have rc : rs.IsChain (· ∣ ·) :=
    List.isChain_of_isChain_map (Polynomial.map f)
      (fun _ _ h => (Polynomial.map_dvd_map' f).mp h) (hrs.symm ▸ hc)
  have rt : (rs.map Polynomial.natDegree).sum = n := by
    have hs' := hs
    rw [← hrs,List.map_map] at hs'
    simpa only [Function.comp_def,Polynomial.natDegree_map f] using hs'
  let B := (companionBlockDiag rs).submatrix (finCongr rt.symm) (finCongr rt.symm)
  have hB : IsRCFList B rs := ⟨rm,rd,rt,rc,IsConj.refl _⟩
  have hmap := hB.map f
  rw [hrs] at hmap
  exact ⟨B,isConj_of_same_rcf ⟨hm,hd,hs,hc,ha⟩ hmap⟩

end TruthMines.Core.LinearAlgebra.FrobeniusRCF
