/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.NonNormalPrimeAutomorphicInduction.GlobalRankinSelberg
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanShalika
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.EqualRankLFactor
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaQuotientIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CofiniteParameter
public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
import TruthMines.Core.NumberTheory.Arith.Thesis.FourierSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Global Cuspidal Whittaker Unfolding, Unramified Equal-Rank JPSS `L`-Factors, and Strong Multiplicity One

Connects `GlobalRankinSelberg` and Core's local Whittaker / Satake / Iwasawa libraries:

1. **Cauchy–Schur Bialternant Series Identity**: proves Cauchy's determinant formula, finite
   Cauchy–Binet power-alternant expansion, polydisk maximum-modulus decay of Schur polynomials,
   and absolute convergence of `∑_{λ : SchurPartition n} s_λ(x) s_λ(y) = ∏_{i, j} (1 - x_i y_j)⁻¹`
   across the full region `∀ i j, ‖x_i y_j‖ < 1` (including repeated eigenvalues and non-Ramanujan
   parameters via homogeneity rescaling).
2. **All-Rank Unramified Spherical Equal-Rank JPSS Local `L`-Factor**: evaluates `equalRankZeta`
   on `LeftUnipotentQuotient (m + 1) v` for unramified spherical Whittaker functionals against the
   unit-cube row indicator to `((A.tensor B).eulerDen v s)⁻¹` at every conductor-zero finite place.
3. **Compact Tuple Parseval & All-Rank Cuspidal Mirabolic-to-Whittaker Unfolding**: establishes
   Parseval's identity on `(Fin r → K) \ (Fin r → 𝔸_K)` without pointwise Fourier-series
   summability hypotheses and unfolds `mirabolicUnfoldedInner` and `globalRankinSelberg` for
   cuspidal forms onto `N_{m+1}(𝔸_K) \ G¹`.
4. **Factorizable Whittaker Euler Realization & Strong Multiplicity One**: builds
   `GlobalSelfRSEulerRealization` (hence `CompletedSelfRSData`) from factorizable global
   Rankin–Selberg Whittaker spans and deduces Jacquet–Shalika orthogonality contradiction /
   Strong Multiplicity One from the `s = 1` pole vs. orthogonality entirety dichotomy.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise InnerProductSpace

namespace TruthMines.NonNormalPrimeAutomorphicInduction

section CauchySchurBialternantIdentity

private lemma vandermonde_det_succ_last {m : ℕ} (v : Fin (m + 1) → ℂ) :
    (Matrix.vandermonde v).det =
      (Matrix.vandermonde (v ∘ Fin.castSucc)).det *
        ∏ i : Fin m, (v (Fin.last m) - v i.castSucc) := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
  have hlast_empty : (Finset.Ioi (Fin.last m) : Finset (Fin (m + 1))) = ∅ := by
    ext j
    simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.le_last j
  rw [hlast_empty, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsplit : (Finset.Ioi i.castSucc : Finset (Fin (m + 1))) =
      insert (Fin.last m) ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [Fin.castSucc_lt_last]
    · simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last j).ne]
  have hnotMem : Fin.last m ∉ (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
    simp [(Fin.castSucc_lt_last _).ne]
  rw [hsplit, Finset.prod_insert hnotMem, Finset.prod_map, mul_comm]
  rfl

/-- Cauchy's determinant identity cleared of denominators:
`(∏_{i, j} (1 - x_i y_j)) * det ((1 - x_i y_j)⁻¹) = det(vandermonde x) * det(vandermonde y)`
whenever `1 - x_i y_j ≠ 0` for all `i, j : Fin n`. -/
theorem prod_mul_det_cauchy_eq_vandermonde {n : ℕ} (x y : Fin n → ℂ)
    (hne : ∀ i j : Fin n, 1 - x i * y j ≠ 0) :
    (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) *
      (Matrix.of fun i j : Fin n => (1 - x i * y j)⁻¹).det =
    (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
  induction n with
  | zero =>
    simp [Matrix.det_vandermonde]
  | succ m ih =>
    let last : Fin (m + 1) := Fin.last m
    let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun i j => (1 - x i * y j)⁻¹
    let L_row : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun i k =>
        if i = last then (if k = last then 1 else 0)
        else if k = i then 1 else if k = last then -1 else 0
    have hL_row_upper : L_row.IsUpperTriangular := by
      intro i k hik
      change k < i at hik
      by_cases hi : i = last
      · have hk_ne : k ≠ last := by subst hi; exact hik.ne
        simp [L_row, hi, hk_ne]
      · have hk_ne_i : k ≠ i := hik.ne
        have hk_ne_last : k ≠ last := fun h => by
          subst h; exact (Fin.le_last i).not_gt hik
        simp [L_row, hi, hk_ne_i, hk_ne_last]
    have hL_row_det : L_row.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hL_row_upper]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i = last <;> simp [L_row, hi]
    let R_col : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun k j =>
        if j = last then (if k = last then 1 else 0)
        else if k = j then 1
        else if k = last then -((1 - x last * y last) / (1 - x last * y j))
        else 0
    have hR_col_lower : R_col.IsLowerTriangular := by
      intro k j hkj
      change k < j at hkj
      by_cases hj : j = last
      · have hk_ne : k ≠ last := by subst hj; exact hkj.ne
        simp [R_col, hj, hk_ne]
      · have hk_ne_j : k ≠ j := hkj.ne
        have hk_ne_last : k ≠ last := fun h => by
          subst h; exact (Fin.le_last j).not_gt hkj
        simp [R_col, hj, hk_ne_j, hk_ne_last]
    have hR_col_det : R_col.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular R_col hR_col_lower]
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = last <;> simp [R_col, hj]
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := L_row * C * R_col
    have hB_det_eq : B.det = C.det := by
      dsimp only [B]
      rw [Matrix.det_mul, Matrix.det_mul, hL_row_det, hR_col_det, one_mul, mul_one]
    have hLC_apply : ∀ (i j : Fin (m + 1)),
        (L_row * C) i j =
          if i = last then (1 - x last * y j)⁻¹
          else (1 - x i * y j)⁻¹ - (1 - x last * y j)⁻¹ := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hi : i = last
      · rw [ite_eq_left hi]
        rw [Finset.sum_eq_single last]
        · simp [L_row, C, hi]
        · intro k _ hk; simp [L_row, hi, hk]
        · intro h; exact (h (Finset.mem_univ last)).elim
      · rw [ite_eq_right hi, Fin.sum_univ_castSucc]
        obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        have hsum_init :
            (∑ k : Fin m, L_row i₀.castSucc k.castSucc * C k.castSucc j) = C i₀.castSucc j := by
          rw [Finset.sum_eq_single i₀]
          · simp [L_row, hi]
          · intro k _ hki
            have hkc : k.castSucc ≠ i₀.castSucc :=
              fun h => hki (Fin.castSucc_injective m h)
            have hkl : k.castSucc ≠ last := (Fin.castSucc_lt_last k).ne
            simp [L_row, hi, hkc, hkl]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        rw [hsum_init]
        have hlast_term : L_row i₀.castSucc last * C last j = -C last j := by
          simp [L_row, hi, Ne.symm hi]
        rw [hlast_term, ← sub_eq_add_neg]
        rfl
    have hB_bottom_zero : ∀ j : Fin m, B last j.castSucc = 0 := by
      intro j
      have hj_ne : j.castSucc ≠ last := (Fin.castSucc_lt_last j).ne
      dsimp only [B]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum_init :
          (∑ k : Fin m, (L_row * C) last k.castSucc * R_col k.castSucc j.castSucc) =
            (1 - x last * y j.castSucc)⁻¹ := by
        rw [Finset.sum_eq_single j]
        · simp [hLC_apply, R_col, hj_ne]
        · intro k _ hkj
          have hkc : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_injective m h)
          have hkl : k.castSucc ≠ last := (Fin.castSucc_lt_last k).ne
          simp [R_col, hj_ne, hkc, hkl]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hsum_init]
      have hlast_term :
          (L_row * C) last last * R_col last j.castSucc =
            -(1 - x last * y last)⁻¹ * ((1 - x last * y last) / (1 - x last * y j.castSucc)) := by
        simp [hLC_apply, R_col, hj_ne, Ne.symm hj_ne]
      rw [hlast_term]
      have h1 : 1 - x last * y last ≠ 0 := hne last last
      have h2 : 1 - x last * y j.castSucc ≠ 0 := hne last j.castSucc
      field_simp [h1, h2]
      ring
    have hB_bottom_last : B last last = (1 - x last * y last)⁻¹ := by
      dsimp only [B]
      rw [Matrix.mul_apply, Finset.sum_eq_single last]
      · simp [hLC_apply, R_col]
      · intro k _ hk; simp [R_col, hk]
      · intro h; exact (h (Finset.mem_univ last)).elim
    have hB_topLeft : ∀ i j : Fin m,
        B i.castSucc j.castSucc =
          ((x last - x i.castSucc) / (1 - x i.castSucc * y last)) *
            ((y last - y j.castSucc) / (1 - x last * y j.castSucc)) *
            (1 - x i.castSucc * y j.castSucc)⁻¹ := by
      intro i j
      have hi_ne : i.castSucc ≠ last := (Fin.castSucc_lt_last i).ne
      have hj_ne : j.castSucc ≠ last := (Fin.castSucc_lt_last j).ne
      dsimp only [B]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum_init :
          (∑ k : Fin m, (L_row * C) i.castSucc k.castSucc * R_col k.castSucc j.castSucc) =
            (1 - x i.castSucc * y j.castSucc)⁻¹ - (1 - x last * y j.castSucc)⁻¹ := by
        rw [Finset.sum_eq_single j]
        · simp [hLC_apply, hi_ne, R_col, hj_ne]
        · intro k _ hkj
          have hkc : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_injective m h)
          have hkl : k.castSucc ≠ last := (Fin.castSucc_lt_last k).ne
          simp [R_col, hj_ne, hkc, hkl]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hsum_init]
      have hlast_term :
          (L_row * C) i.castSucc last * R_col last j.castSucc =
            ((1 - x i.castSucc * y last)⁻¹ - (1 - x last * y last)⁻¹) *
              (-((1 - x last * y last) / (1 - x last * y j.castSucc))) := by
        simp [hLC_apply, hi_ne, R_col, hj_ne, Ne.symm hj_ne]
      rw [hlast_term]
      have h_ij : 1 - x i.castSucc * y j.castSucc ≠ 0 := hne i.castSucc j.castSucc
      have h_il : 1 - x i.castSucc * y last ≠ 0 := hne i.castSucc last
      have h_lj : 1 - x last * y j.castSucc ≠ 0 := hne last j.castSucc
      have h_lj' : 1 - y j.castSucc * x last ≠ 0 := by rw [mul_comm]; exact h_lj
      have h_ll : 1 - x last * y last ≠ 0 := hne last last
      field_simp [h_ij, h_il, h_lj, h_lj', h_ll]
      ring
    have hB_expand :
        B.det = B last last * (B.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [Matrix.det_succ_row B last, Fin.sum_univ_castSucc]
      have hinit_zero :
          (∑ j : Fin m,
            (-1 : ℂ) ^ (last.val + j.castSucc.val) * B last j.castSucc *
              (B.submatrix last.succAbove j.castSucc.succAbove).det) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hB_bottom_zero j, mul_zero, zero_mul]
      rw [hinit_zero, zero_add]
      have hsign : (-1 : ℂ) ^ (last.val + last.val) = 1 := by
        dsimp only [last]
        rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsucc : last.succAbove = Fin.castSucc := Fin.succAbove_last
      rw [hsign, one_mul, hsucc]
    let C₀ : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i j => (1 - x i.castSucc * y j.castSucc)⁻¹
    let rFac : Fin m → ℂ := fun i => (x last - x i.castSucc) / (1 - x i.castSucc * y last)
    let cFac : Fin m → ℂ := fun j => (y last - y j.castSucc) / (1 - x last * y j.castSucc)
    have hsub_eq :
        B.submatrix Fin.castSucc Fin.castSucc =
          Matrix.diagonal rFac * C₀ * Matrix.diagonal cFac := by
      ext i j
      rw [Matrix.submatrix_apply, hB_topLeft, Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp only [Matrix.diagonal_apply_eq, C₀, Matrix.of_apply]
          ring
        · intro k _ hki
          rw [Matrix.diagonal_apply_ne _ (Ne.symm hki), zero_mul]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro k _ hkj
        rw [Matrix.diagonal_apply_ne _ hkj, mul_zero]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hsub_det :
        (B.submatrix Fin.castSucc Fin.castSucc).det =
          (∏ i : Fin m, rFac i) * C₀.det * (∏ j : Fin m, cFac j) := by
      rw [hsub_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod_split :
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x i * y j)) =
          (1 - x last * y last) *
            (∏ i : Fin m, (1 - x i.castSucc * y last)) *
            (∏ j : Fin m, (1 - x last * y j.castSucc)) *
            (∏ i : Fin m, ∏ j : Fin m, (1 - x i.castSucc * y j.castSucc)) := by
      rw [Fin.prod_univ_castSucc]
      simp_rw [Fin.prod_univ_castSucc]
      rw [Finset.prod_mul_distrib]
      change ((∏ i : Fin m, ∏ j : Fin m, (1 - x i.castSucc * y j.castSucc)) *
          ∏ i : Fin m, (1 - x i.castSucc * y last)) *
        ((∏ j : Fin m, (1 - x last * y j.castSucc)) * (1 - x last * y last)) = _
      ring
    have hr_cancel :
        (∏ i : Fin m, (1 - x i.castSucc * y last)) * (∏ i : Fin m, rFac i) =
          ∏ i : Fin m, (x last - x i.castSucc) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [rFac]
      exact mul_div_cancel₀ _ (hne i.castSucc last)
    have hc_cancel :
        (∏ j : Fin m, (1 - x last * y j.castSucc)) * (∏ j : Fin m, cFac j) =
          ∏ j : Fin m, (y last - y j.castSucc) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [cFac]
      exact mul_div_cancel₀ _ (hne last j.castSucc)
    have hll_cancel : (1 - x last * y last) * (1 - x last * y last)⁻¹ = 1 :=
      mul_inv_cancel₀ (hne last last)
    have hih := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      (fun i j => hne i.castSucc j.castSucc)
    change (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x i * y j)) * C.det = _
    rw [← hB_det_eq, hB_expand, hB_bottom_last, hsub_det, hprod_split]
    calc ((1 - x last * y last) *
            (∏ i : Fin m, (1 - x i.castSucc * y last)) *
            (∏ j : Fin m, (1 - x last * y j.castSucc)) *
            (∏ i : Fin m, ∏ j : Fin m, (1 - x i.castSucc * y j.castSucc))) *
            ((1 - x last * y last)⁻¹ *
              ((∏ i : Fin m, rFac i) * C₀.det * (∏ j : Fin m, cFac j)))
        = ((1 - x last * y last) * (1 - x last * y last)⁻¹) *
            ((∏ i : Fin m, (1 - x i.castSucc * y last)) * (∏ i : Fin m, rFac i)) *
            ((∏ j : Fin m, (1 - x last * y j.castSucc)) * (∏ j : Fin m, cFac j)) *
            ((∏ i : Fin m, ∏ j : Fin m, (1 - x i.castSucc * y j.castSucc)) * C₀.det) := by ring
      _ = 1 * (∏ i : Fin m, (x last - x i.castSucc)) *
            (∏ j : Fin m, (y last - y j.castSucc)) *
            ((Matrix.vandermonde (x ∘ Fin.castSucc)).det *
              (Matrix.vandermonde (y ∘ Fin.castSucc)).det) := by
          rw [hll_cancel, hr_cancel, hc_cancel]
          exact congrArg _ hih
      _ = (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
          rw [vandermonde_det_succ_last x, vandermonde_det_succ_last y]
          ring

private lemma eval_polynomialAlternant_eq_det {n : ℕ} (x : Fin n → ℂ) (m : Fin n → ℕ) :
    MvPolynomial.eval x (polynomialAlternant (n := n) m) =
      (Matrix.of fun i j : Fin n => x i ^ (m j + Intertwining.Smooth.descentExponents j)).det := by
  unfold polynomialAlternant
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

private lemma eval_polynomialAlternant_zero_eq_sign_mul_vandermonde {n : ℕ} (x : Fin n → ℂ) :
    MvPolynomial.eval x (polynomialAlternant (n := n) 0) =
      (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ) * (Matrix.vandermonde x).det := by
  rw [eval_polynomialAlternant_eq_det]
  have hM :
      (Matrix.of fun i j : Fin n =>
        x i ^ ((0 : Fin n → ℕ) j + Intertwining.Smooth.descentExponents j)) =
      (Matrix.vandermonde x).submatrix id Fin.revPerm := by
    ext i j
    have hj_lt : j.val < n := j.isLt
    simp only [Matrix.of_apply, Pi.zero_apply, zero_add, Matrix.submatrix_apply, id_eq,
      Matrix.vandermonde, Intertwining.Smooth.descentExponents, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hM, Matrix.det_permute']

private lemma eval_polynomialAlternant_zero_mul {n : ℕ} (x y : Fin n → ℂ) :
    MvPolynomial.eval x (polynomialAlternant (n := n) 0) *
        MvPolynomial.eval y (polynomialAlternant (n := n) 0) =
      (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
  rw [eval_polynomialAlternant_zero_eq_sign_mul_vandermonde x,
    eval_polynomialAlternant_zero_eq_sign_mul_vandermonde y]
  have hsq : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ) *
      (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;>
      simp [h]
  calc ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ) * (Matrix.vandermonde x).det) *
          ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ) * (Matrix.vandermonde y).det)
      = ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ) *
          (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ)) *
          ((Matrix.vandermonde x).det * (Matrix.vandermonde y).det) := by ring
    _ = (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by rw [hsq, one_mul]

private lemma strictAnti_ge_descentExponents {n N : ℕ} {κ : Fin n → Fin N}
    (hκ : StrictAnti κ) (j : Fin n) :
    Intertwining.Smooth.descentExponents j ≤ (κ j).val := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n - 1 - j.val = d := ⟨n - 1 - j.val, rfl⟩
  unfold Intertwining.Smooth.descentExponents
  rw [hd]
  induction d generalizing j with
  | zero => exact Nat.zero_le _
  | succ d' ih =>
    have hj_lt : j.val + 1 < n := by have := j.isLt; omega
    let j₁ : Fin n := ⟨j.val + 1, hj_lt⟩
    have hlt : j < j₁ := Fin.lt_def.mpr (Nat.lt_succ_self j.val)
    have hκ_lt : (κ j₁).val < (κ j).val := hκ hlt
    have hd₁ : n - 1 - j₁.val = d' := by dsimp [j₁]; omega
    have hih := ih j₁ hd₁
    omega

private lemma strictAnti_add_diff_le {n N : ℕ} {κ : Fin n → Fin N}
    (hκ : StrictAnti κ) {a b : Fin n} (hab : a ≤ b) :
    (κ b).val + (b.val - a.val) ≤ (κ a).val := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val - a.val = d := ⟨b.val - a.val, rfl⟩
  rw [hd]
  induction d generalizing b with
  | zero =>
    have hab_eq : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
    subst hab_eq
    omega
  | succ d' ih =>
    have hb_pos : a.val < b.val := by omega
    let b₁ : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
    have hab₁ : a ≤ b₁ := Fin.le_def.mpr (by dsimp [b₁]; omega)
    have hb₁_lt : b₁ < b := Fin.lt_def.mpr (by dsimp [b₁]; omega)
    have hκ_lt : (κ b).val < (κ b₁).val := hκ hb₁_lt
    have hd₁ : b₁.val - a.val = d' := by dsimp [b₁]; omega
    have hih := ih hab₁ hd₁
    omega

def schurPartitionOfStrictAnti {n N : ℕ}
    (κ : {f : Fin n → Fin N // StrictAnti f}) : SchurPartition n :=
  ⟨fun j => (κ.1 j).val - Intertwining.Smooth.descentExponents j, by
    intro a b hab
    dsimp only [Intertwining.Smooth.descentExponents]
    have hdiff := strictAnti_add_diff_le κ.2 hab
    have hge_a := strictAnti_ge_descentExponents κ.2 a
    have hge_b := strictAnti_ge_descentExponents κ.2 b
    dsimp only [Intertwining.Smooth.descentExponents] at hge_a hge_b
    have ha_lt : a.val < n := a.isLt
    have hb_lt : b.val < n := b.isLt
    have hab_val : a.val ≤ b.val := Fin.le_def.mp hab
    omega⟩

lemma schurPartitionOfStrictAnti_add_descent {n N : ℕ}
    (κ : {f : Fin n → Fin N // StrictAnti f}) (j : Fin n) :
    (schurPartitionOfStrictAnti κ).val j + Intertwining.Smooth.descentExponents j =
      (κ.1 j).val :=
  Nat.sub_add_cancel (strictAnti_ge_descentExponents κ.2 j)

lemma schurPartitionOfStrictAnti_injective {n N : ℕ} :
    Function.Injective (@schurPartitionOfStrictAnti n N) := by
  intro κ₁ κ₂ hEq
  apply Subtype.ext
  funext j
  apply Fin.ext
  rw [← schurPartitionOfStrictAnti_add_descent κ₁ j,
    ← schurPartitionOfStrictAnti_add_descent κ₂ j, hEq]

/-- Finite cutoff set of Schur partitions whose shifted exponents all lie below `N`. -/
def schurPartitionsBelow (n N : ℕ) : Finset (SchurPartition n) :=
  Finset.univ.map ⟨@schurPartitionOfStrictAnti n N, schurPartitionOfStrictAnti_injective⟩

theorem mem_schurPartitionsBelow_iff {n N : ℕ} (s : SchurPartition n) :
    s ∈ schurPartitionsBelow n N ↔
      ∀ j : Fin n, s.val j + Intertwining.Smooth.descentExponents j < N := by
  unfold schurPartitionsBelow
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  constructor
  · rintro ⟨κ, rfl⟩ j
    rw [schurPartitionOfStrictAnti_add_descent]
    exact (κ.1 j).isLt
  · intro hlt
    let f : Fin n → Fin N := fun j =>
      ⟨s.val j + Intertwining.Smooth.descentExponents j, hlt j⟩
    have hf : StrictAnti f := by
      intro a b hab
      change f b < f a
      rw [Fin.lt_def]
      have hs : s.val b ≤ s.val a := s.2 hab.le
      have hd : Intertwining.Smooth.descentExponents b <
          Intertwining.Smooth.descentExponents a :=
        Intertwining.Smooth.descentExponents_strictAnti hab
      dsimp only [f]
      omega
    refine ⟨⟨f, hf⟩, Subtype.ext (funext fun j => ?_)⟩
    dsimp only [schurPartitionOfStrictAnti, f]
    exact Nat.add_sub_cancel _ _

private lemma strictAnti_eq_of_range_eq {n N : ℕ} {κ₁ κ₂ : Fin n → Fin N}
    (h₁ : StrictAnti κ₁) (h₂ : StrictAnti κ₂)
    (hrange : Finset.univ.image κ₁ = Finset.univ.image κ₂) :
    κ₁ = κ₂ := by
  suffices hall : ∀ (m : ℕ) (hm : m < n), κ₁ ⟨m, hm⟩ = κ₂ ⟨m, hm⟩ by
    funext i
    exact hall i.val i.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let i : Fin n := ⟨m, hm⟩
    have hprev : ∀ k : Fin n, k < i → κ₁ k = κ₂ k := fun k hk => ih k.val hk k.isLt
    have hle₁ : κ₁ i ≤ κ₂ i := by
      have hmem : κ₁ i ∈ Finset.univ.image κ₂ :=
        hrange ▸ Finset.mem_image_of_mem κ₁ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj_eq⟩
      have hij : i ≤ j := by
        by_contra hnot
        have hlt : j < i := lt_of_not_ge hnot
        have heq_ij : κ₁ j = κ₁ i := (hprev j hlt).trans hj_eq
        exact hlt.ne (h₁.injective heq_ij)
      exact hj_eq ▸ h₂.antitone hij
    have hle₂ : κ₂ i ≤ κ₁ i := by
      have hmem : κ₂ i ∈ Finset.univ.image κ₁ :=
        hrange.symm ▸ Finset.mem_image_of_mem κ₂ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj_eq⟩
      have hij : i ≤ j := by
        by_contra hnot
        have hlt : j < i := lt_of_not_ge hnot
        have heq_ij : κ₂ j = κ₂ i := (hprev j hlt).symm.trans hj_eq
        exact hlt.ne (h₂.injective heq_ij)
      exact hj_eq ▸ h₁.antitone hij
    exact le_antisymm hle₁ hle₂

private lemma existsUnique_strictAnti_perm_factor {n N : ℕ} {f : Fin n → Fin N}
    (hf : Function.Injective f) :
    ∃! p : {κ : Fin n → Fin N // StrictAnti κ} × Equiv.Perm (Fin n),
      f = p.1.1 ∘ p.2 := by
  let S : Finset (Fin N) := Finset.univ.image f
  have hcard : S.card = n :=
    (Finset.card_image_of_injective _ hf).trans (Finset.card_fin n)
  let eS : Fin n ≃o S := S.orderIsoOfFin hcard
  let κ : Fin n → Fin N := fun i => (eS i.rev).val
  have hκ_anti : StrictAnti κ := fun a b hab => eS.strictMono (Fin.rev_lt_rev.mpr hab)
  let e_κ : Fin n ≃ S :=
    (Fin.revPerm (n := n)).trans eS.toEquiv
  let f_S : Fin n → S := fun j => ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
  have hf_S_inj : Function.Injective f_S := fun a b h => hf (congrArg Subtype.val h)
  have hcard_eq : Fintype.card (Fin n) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe, hcard]
  let e_f : Fin n ≃ S :=
    Equiv.ofBijective f_S ((Fintype.bijective_iff_injective_and_card f_S).mpr ⟨hf_S_inj, hcard_eq⟩)
  let τ : Equiv.Perm (Fin n) := e_f.trans e_κ.symm
  have hfac : f = κ ∘ τ := by
    funext j
    change f j = (e_κ (e_κ.symm (e_f j))).val
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨(⟨κ, hκ_anti⟩, τ), hfac, ?_⟩
  rintro ⟨⟨κ', hκ'_anti⟩, τ'⟩ hfac'
  have himg_eq : Finset.univ.image κ' = Finset.univ.image κ := by
    have h1 : Finset.univ.image f = Finset.univ.image κ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => ⟨τ j, by rw [← hj, hfac]; rfl⟩,
        fun ⟨i, hi⟩ => ⟨τ.symm i, by rw [← hi, hfac]; simp⟩⟩
    have h2 : Finset.univ.image f = Finset.univ.image κ' := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => ⟨τ' j, by rw [← hj, hfac']; rfl⟩,
        fun ⟨i, hi⟩ => ⟨τ'.symm i, by rw [← hi, hfac']; simp⟩⟩
    exact h2.symm.trans h1
  have hκ_eq : κ' = κ := strictAnti_eq_of_range_eq hκ'_anti hκ_anti himg_eq
  subst hκ_eq
  have hτ_eq : τ' = τ := by
    ext j
    have happ : κ (τ' j) = κ (τ j) := congrFun (hfac'.symm.trans hfac) j
    exact congrArg Fin.val (hκ_anti.injective happ)
  subst hτ_eq
  rfl

/-- Exact finite Cauchy–Binet expansion of the truncated geometric Cauchy determinant into
`schurPolynomial` products over `schurPartitionsBelow n N`. -/
theorem det_geomPartial_eq_sum_schurPolynomial {n : ℕ} (x y : Fin n → ℂ) (N : ℕ) :
    (Matrix.of fun i j : Fin n => ∑ k ∈ Finset.range N, (x i * y j) ^ k).det =
      MvPolynomial.eval x (polynomialAlternant (n := n) 0) *
        MvPolynomial.eval y (polynomialAlternant (n := n) 0) *
        ∑ s ∈ schurPartitionsBelow n N,
          MvPolynomial.eval x (schurPolynomial s) *
            MvPolynomial.eval y (schurPolynomial s) := by
  have hmat_fin :
      (Matrix.of fun i j : Fin n => ∑ k ∈ Finset.range N, (x i * y j) ^ k) =
        Matrix.of fun i j : Fin n => ∑ k : Fin N, x i ^ (k : ℕ) * y j ^ (k : ℕ) := by
    ext i j
    simp only [Matrix.of_apply, ← Fin.sum_univ_eq_sum_range, mul_pow]
  rw [hmat_fin]
  have hexpand :
      (Matrix.of fun i j : Fin n => ∑ k : Fin N, x i ^ (k : ℕ) * y j ^ (k : ℕ)).det =
        ∑ f : Fin n → Fin N,
          (∏ j : Fin n, y j ^ (f j : ℕ)) *
            (Matrix.of fun i j : Fin n => x i ^ (f j : ℕ)).det := by
    rw [Matrix.det_apply']
    simp_rw [Matrix.of_apply, Fintype.prod_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [Finset.prod_mul_distrib]
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply]
    ring
  rw [hexpand]
  let injSet : Finset (Fin n → Fin N) :=
    Finset.univ.filter fun f : Fin n → Fin N => Function.Injective f
  have hfilter :
      (∑ f : Fin n → Fin N,
        (∏ j : Fin n, y j ^ (f j : ℕ)) *
          (Matrix.of fun i j : Fin n => x i ^ (f j : ℕ)).det) =
      ∑ f ∈ injSet,
        (∏ j : Fin n, y j ^ (f j : ℕ)) *
          (Matrix.of fun i j : Fin n => x i ^ (f j : ℕ)).det := by
    rw [← Finset.sum_subset (Finset.subset_univ injSet)]
    intro f _ hf_not
    have hnot_inj : ¬ Function.Injective f := by
      simpa [injSet] using hf_not
    have hex_pair : ∃ j₁ j₂ : Fin n, f j₁ = f j₂ ∧ j₁ ≠ j₂ := by
      by_contra hnone
      apply hnot_inj
      intro j₁ j₂ hfj
      by_contra hjne
      exact hnone ⟨j₁, j₂, hfj, hjne⟩
    rcases hex_pair with ⟨j₁, j₂, hfj, hjne⟩
    have hdet0 : (Matrix.of fun i j : Fin n => x i ^ (f j : ℕ)).det = 0 :=
      Matrix.det_zero_of_column_eq hjne (fun i => by simp [hfj])
    rw [hdet0, mul_zero]
  rw [hfilter]
  let PType := {κ : Fin n → Fin N // StrictAnti κ} × Equiv.Perm (Fin n)
  have hbij :
      (∑ f ∈ injSet,
        (∏ j : Fin n, y j ^ (f j : ℕ)) *
          (Matrix.of fun i j : Fin n => x i ^ (f j : ℕ)).det) =
      ∑ p : PType,
        (∏ j : Fin n, y j ^ (p.1.1 (p.2 j) : ℕ)) *
          (Matrix.of fun i j : Fin n => x i ^ (p.1.1 (p.2 j) : ℕ)).det := by
    symm
    refine Finset.sum_bij (fun (p : PType) _ => p.1.1 ∘ p.2) ?_ ?_ ?_ ?_
    · intro p _
      simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact p.1.2.injective.comp p.2.injective
    · intro p₁ _ p₂ _ hEq
      have huniq := existsUnique_strictAnti_perm_factor
        (p₁.1.2.injective.comp p₁.2.injective)
      exact huniq.unique rfl hEq
    · intro f hf
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      obtain ⟨p, hp, _⟩ := existsUnique_strictAnti_perm_factor hfinj
      exact ⟨p, Finset.mem_univ p, hp.symm⟩
    · intro p _
      rfl
  rw [hbij, Fintype.sum_prod_type]
  have hinner : ∀ κ : {f : Fin n → Fin N // StrictAnti f},
      (∑ τ : Equiv.Perm (Fin n),
        (∏ j : Fin n, y j ^ (κ.1 (τ j) : ℕ)) *
          (Matrix.of fun i j : Fin n => x i ^ (κ.1 (τ j) : ℕ)).det) =
      MvPolynomial.eval x (polynomialAlternant (n := n) (schurPartitionOfStrictAnti κ).val) *
        MvPolynomial.eval y (polynomialAlternant (n := n) (schurPartitionOfStrictAnti κ).val) := by
    intro κ
    have hdet_x : ∀ τ : Equiv.Perm (Fin n),
        (Matrix.of fun i j : Fin n => x i ^ (κ.1 (τ j) : ℕ)).det =
          (Equiv.Perm.sign τ : ℂ) *
            (Matrix.of fun i j : Fin n => x i ^ (κ.1 j : ℕ)).det := by
      intro τ
      have hsub :
          (Matrix.of fun i j : Fin n => x i ^ (κ.1 (τ j) : ℕ)) =
            (Matrix.of fun i j : Fin n => x i ^ (κ.1 j : ℕ)).submatrix id τ := by
        ext i j; rfl
      rw [hsub, Matrix.det_permute']
    simp_rw [hdet_x]
    have hpull :
        (∑ τ : Equiv.Perm (Fin n),
          (∏ j : Fin n, y j ^ (κ.1 (τ j) : ℕ)) *
            ((Equiv.Perm.sign τ : ℂ) *
              (Matrix.of fun i j : Fin n => x i ^ (κ.1 j : ℕ)).det)) =
        (Matrix.of fun i j : Fin n => x i ^ (κ.1 j : ℕ)).det *
          (∑ τ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin n, y j ^ (κ.1 (τ j) : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      ring
    rw [hpull]
    have hdet_y :
        (∑ τ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin n, y j ^ (κ.1 (τ j) : ℕ)) =
        (Matrix.of fun i j : Fin n => y i ^ (κ.1 j : ℕ)).det := by
      rw [Matrix.det_apply']
      simp only [Matrix.of_apply]
      symm
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n)))
        (fun σ => (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin n, y (σ j) ^ (κ.1 j : ℕ))
        (fun τ => (Equiv.Perm.sign τ : ℂ) * ∏ j : Fin n, y j ^ (κ.1 (τ j) : ℕ))
        fun σ => ?_
      change (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin n, y (σ j) ^ (κ.1 j : ℕ) =
        (Equiv.Perm.sign σ⁻¹ : ℂ) * ∏ j : Fin n, y j ^ (κ.1 (σ⁻¹ j) : ℕ)
      rw [Equiv.Perm.sign_inv]
      congr 1
      exact Fintype.prod_equiv σ
        (fun j => y (σ j) ^ (κ.1 j : ℕ))
        (fun j => y j ^ (κ.1 (σ⁻¹ j) : ℕ))
        fun j => by simp
    rw [hdet_y]
    have hx_alt :
        (Matrix.of fun i j : Fin n => x i ^ (κ.1 j : ℕ)).det =
          MvPolynomial.eval x
            (polynomialAlternant (n := n) (schurPartitionOfStrictAnti κ).val) := by
      rw [eval_polynomialAlternant_eq_det]
      congr 1
      ext i j
      simp only [Matrix.of_apply, schurPartitionOfStrictAnti_add_descent]
    have hy_alt :
        (Matrix.of fun i j : Fin n => y i ^ (κ.1 j : ℕ)).det =
          MvPolynomial.eval y
            (polynomialAlternant (n := n) (schurPartitionOfStrictAnti κ).val) := by
      rw [eval_polynomialAlternant_eq_det]
      congr 1
      ext i j
      simp only [Matrix.of_apply, schurPartitionOfStrictAnti_add_descent]
    rw [hx_alt, hy_alt]
  simp_rw [hinner]
  unfold schurPartitionsBelow
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  have hbx := congrArg (MvPolynomial.eval x)
    (schurPolynomial_bialternant (schurPartitionOfStrictAnti κ))
  have hby := congrArg (MvPolynomial.eval y)
    (schurPolynomial_bialternant (schurPartitionOfStrictAnti κ))
  rw [map_mul] at hbx hby
  rw [hbx, hby]
  ring

private lemma polynomialAlternant_zero_ne_zero' {n : ℕ} :
    polynomialAlternant (n := n) 0 ≠ 0 := by
  intro h0
  let x₀ : Fin n → ℂ := fun i => (i.val : ℂ)
  have hval := congrArg (MvPolynomial.eval x₀) h0
  rw [map_zero, eval_polynomialAlternant_zero_eq_sign_mul_vandermonde] at hval
  have hsign_ne : (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign (Fin.revPerm (n := n))).ne_zero
  have hv_ne : (Matrix.vandermonde x₀).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℂ) hij)
  exact mul_ne_zero hsign_ne hv_ne hval

/-- Uniform shift of a `SchurPartition` factors out `(∏ i, X i ^ d)` from `schurPolynomial`. -/
theorem schurPolynomial_add_const {n : ℕ} (s : SchurPartition n) (d : ℕ) :
    schurPolynomial ⟨fun j => s.val j + d, fun _ _ hab => Nat.add_le_add_right (s.2 hab) d⟩ =
      (∏ i : Fin n, MvPolynomial.X i ^ d) * schurPolynomial s := by
  let s_d : SchurPartition n :=
    ⟨fun j => s.val j + d, fun _ _ hab => Nat.add_le_add_right (s.2 hab) d⟩
  have halt :
      polynomialAlternant (n := n) s_d.val =
        (∏ i : Fin n, MvPolynomial.X i ^ d) * polynomialAlternant (n := n) s.val := by
    unfold polynomialAlternant
    have hmat :
        (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^
            (s_d.val j + Intertwining.Smooth.descentExponents j)) =
        Matrix.diagonal (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ d) *
          Matrix.of fun i j : Fin n =>
            (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^
              (s.val j + Intertwining.Smooth.descentExponents j) := by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq, Matrix.of_apply]
        dsimp only [s_d]
        rw [← pow_add]
        exact congrArg ((MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ ·) (by omega)
      · intro k _ hki
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hki), zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_left_cancel₀ (polynomialAlternant_zero_ne_zero' (n := n))
  rw [← schurPolynomial_bialternant s_d, halt]
  calc (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ d) *
          polynomialAlternant (n := n) s.val
      = (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ d) *
          (polynomialAlternant (n := n) 0 * schurPolynomial s) := by
        rw [schurPolynomial_bialternant s]
    _ = polynomialAlternant (n := n) 0 *
          ((∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ d) *
            schurPolynomial s) := by ring

private lemma continuous_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : Fin n → ℂ => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous fun _ : Fin n → ℂ => a)
  | add p q hp hq =>
    have heq : (fun x : Fin n → ℂ => MvPolynomial.eval x (p + q)) =
        fun x => MvPolynomial.eval x p + MvPolynomial.eval x q := funext fun _ => map_add _ _ _
    rw [heq]
    exact Continuous.add hp hq
  | mul_X p i hp =>
    have heq : (fun x : Fin n → ℂ => MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x p * x i := funext fun x => by simp
    rw [heq]
    exact Continuous.mul hp (continuous_apply i)

/-- Homogeneity of `schurPolynomial s` of total degree `∑ j, s.val j`. -/
theorem eval_schurPolynomial_smul {n : ℕ} (s : SchurPartition n) (c : ℂ) (x : Fin n → ℂ) :
    MvPolynomial.eval (fun i => c * x i) (schurPolynomial s) =
      c ^ (∑ j : Fin n, s.val j) * MvPolynomial.eval x (schurPolynomial s) := by
  have hne_case : ∀ {w : ℂ}, w ≠ 0 →
      MvPolynomial.eval (fun i => w * x i) (schurPolynomial s) =
        w ^ (∑ j : Fin n, s.val j) * MvPolynomial.eval x (schurPolynomial s) := by
    intro w hw
    let scaleAlg : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
      MvPolynomial.aeval (fun i : Fin n =>
        MvPolynomial.C w * (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))
    let scaleHom : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ := scaleAlg.toRingHom
    have hscale_alt : ∀ m : Fin n → ℕ,
        scaleHom (polynomialAlternant (n := n) m) =
          MvPolynomial.C (w ^ (∑ j : Fin n, m j)) *
            MvPolynomial.C (w ^ (∑ j : Fin n, Intertwining.Smooth.descentExponents j)) *
            polynomialAlternant (n := n) m := by
      intro m
      unfold polynomialAlternant
      rw [RingHom.map_det]
      have hmat :
          scaleHom.mapMatrix
            (Matrix.of fun i j : Fin n =>
              (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^
                (m j + Intertwining.Smooth.descentExponents j)) =
          (Matrix.of fun i j : Fin n =>
            (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^
              (m j + Intertwining.Smooth.descentExponents j)) *
            Matrix.diagonal (fun j : Fin n =>
              MvPolynomial.C (w ^ (m j + Intertwining.Smooth.descentExponents j))) := by
        apply Matrix.ext
        intro i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          Matrix.mul_apply, Finset.sum_eq_single j]
        · change scaleAlg ((MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^
              (m j + Intertwining.Smooth.descentExponents j)) = _
          rw [map_pow, MvPolynomial.aeval_X, mul_pow,
            Matrix.diagonal_apply_eq, Matrix.of_apply, ← MvPolynomial.C_pow, mul_comm]
        · intro k _ hkj
          rw [Matrix.diagonal_apply_ne _ hkj, mul_zero]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
      have hprod_C :
          (∏ j : Fin n,
            (MvPolynomial.C (w ^ (m j + Intertwining.Smooth.descentExponents j)) :
              MvPolynomial (Fin n) ℂ)) =
          MvPolynomial.C (w ^ (∑ j : Fin n, m j)) *
            MvPolynomial.C (w ^ (∑ j : Fin n, Intertwining.Smooth.descentExponents j)) := by
        rw [← map_prod, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, pow_add, map_mul]
      rw [hprod_C, mul_comm]
    have hb := congrArg scaleHom (schurPolynomial_bialternant s)
    rw [map_mul, hscale_alt s.val, hscale_alt 0] at hb
    simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, map_one, one_mul] at hb
    have hCw_ne :
        (MvPolynomial.C (w ^ (∑ j : Fin n, Intertwining.Smooth.descentExponents j)) :
          MvPolynomial (Fin n) ℂ) * polynomialAlternant (n := n) 0 ≠ 0 := by
      refine mul_ne_zero ?_ polynomialAlternant_zero_ne_zero'
      intro hC0
      have hw0 := congrArg (MvPolynomial.eval (0 : Fin n → ℂ)) hC0
      simp only [MvPolynomial.eval_C, map_zero] at hw0
      exact pow_ne_zero _ hw hw0
    have hpoly_eq :
        scaleHom (schurPolynomial s) =
          MvPolynomial.C (w ^ (∑ j : Fin n, s.val j)) * schurPolynomial s := by
      apply mul_left_cancel₀ hCw_ne
      calc (MvPolynomial.C (w ^ (∑ j : Fin n, Intertwining.Smooth.descentExponents j)) *
              polynomialAlternant (n := n) 0) * scaleHom (schurPolynomial s)
          = MvPolynomial.C (w ^ (∑ j : Fin n, s.val j)) *
              MvPolynomial.C (w ^ (∑ j : Fin n, Intertwining.Smooth.descentExponents j)) *
              polynomialAlternant (n := n) s.val := hb.symm
        _ = MvPolynomial.C (w ^ (∑ j : Fin n, s.val j)) *
              MvPolynomial.C (w ^ (∑ j : Fin n, Intertwining.Smooth.descentExponents j)) *
              (polynomialAlternant (n := n) 0 * schurPolynomial s) := by
            rw [schurPolynomial_bialternant s]
        _ = (MvPolynomial.C (w ^ (∑ j : Fin n, Intertwining.Smooth.descentExponents j)) *
              polynomialAlternant (n := n) 0) *
              (MvPolynomial.C (w ^ (∑ j : Fin n, s.val j)) * schurPolynomial s) := by ring
    have hev := congrArg (MvPolynomial.eval x) hpoly_eq
    rw [map_mul, MvPolynomial.eval_C] at hev
    have hlhs : MvPolynomial.eval x (scaleHom (schurPolynomial s)) =
        MvPolynomial.eval (fun i => w * x i) (schurPolynomial s) := by
      change MvPolynomial.eval x (scaleAlg (schurPolynomial s)) = _
      induction (schurPolynomial s) using MvPolynomial.induction_on with
      | C a => simp [scaleAlg]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, map_mul, MvPolynomial.eval_X]
        dsimp only [scaleAlg]
        rw [MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rwa [hlhs] at hev
  by_cases hc : c = 0
  · subst hc
    let f₁ : ℂ → ℂ := fun w => MvPolynomial.eval (fun i => w * x i) (schurPolynomial s)
    let f₂ : ℂ → ℂ := fun w =>
      w ^ (∑ j : Fin n, s.val j) * MvPolynomial.eval x (schurPolynomial s)
    have hf₁_cont : Continuous f₁ :=
      (continuous_mvPolynomial_eval (schurPolynomial s)).comp
        (continuous_pi fun i => continuous_id.mul continuous_const)
    have hf₂_cont : Continuous f₂ := (continuous_pow _).mul continuous_const
    let seq : ℕ → ℂ := fun k => (((k + 1 : ℕ) : ℝ) : ℂ)⁻¹
    have hseq_ne : ∀ k : ℕ, seq k ≠ 0 := fun k =>
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hc_tend := (Complex.continuous_ofReal.tendsto 0).comp hreal
      rw [Complex.ofReal_zero] at hc_tend
      refine hc_tend.congr fun k => ?_
      simp [seq]
    exact tendsto_nhds_unique
      ((hf₁_cont.tendsto 0).comp hseq_tend)
      (((hf₂_cont.tendsto 0).comp hseq_tend).congr fun k => (hne_case (hseq_ne k)).symm)
  · exact hne_case hc

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_cons_self a t)
    have hga0 : 0 ≤ g a := le_trans ha0 (hle a (Finset.mem_cons_self a t))
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_cons_of_mem hi)
    exact mul_le_mul (hle a (Finset.mem_cons_self a t))
      (ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi))
        (fun i hi => hle i (Finset.mem_cons_of_mem hi))) ht0 hga0

private lemma differentiable_mvPolynomial_coord {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (z : Fin n → ℂ) (idx : Fin n) :
    Differentiable ℂ (fun w : ℂ => MvPolynomial.eval (Function.update z idx w) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    have heq : (fun w : ℂ => MvPolynomial.eval (Function.update z idx w) (p + q)) =
        fun w => MvPolynomial.eval (Function.update z idx w) p +
          MvPolynomial.eval (Function.update z idx w) q := funext fun _ => map_add _ _ _
    rw [heq]
    exact Differentiable.add hp hq
  | mul_X p i hp =>
    have hcoord : Differentiable ℂ (fun w : ℂ => Function.update z idx w i) := by
      by_cases hi : i = idx
      · subst hi
        have heq : (fun w : ℂ => Function.update z i w i) = id :=
          funext fun _ => by simp [Function.update_self]
        rw [heq]
        exact differentiable_id
      · have heq : (fun w : ℂ => Function.update z idx w i) = fun _ => z i :=
          funext fun _ => by simp [Function.update_of_ne hi]
        rw [heq]
        exact differentiable_const (z i)
    have heq : (fun w : ℂ => MvPolynomial.eval (Function.update z idx w) (p * MvPolynomial.X i)) =
        fun w => MvPolynomial.eval (Function.update z idx w) p * Function.update z idx w i :=
      funext fun _ => by simp
    rw [heq]
    exact Differentiable.mul hp hcoord

/-- Polydisk exponential bound on `schurPolynomial s` obtained by restricting
`schurPolynomial_bialternant` to a distinguished torus of distinct radii `ρ < r_{n-1} < ⋯ < r_0 < 1`
and applying the one-variable maximum-modulus principle coordinate-by-coordinate. -/
theorem exists_schurPolynomial_polydisk_bound {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ (C : ℝ) (r₀ : ℝ), 0 < C ∧ ρ < r₀ ∧ r₀ < 1 ∧
      ∀ (s : SchurPartition n) (x : Fin n → ℂ),
        (∀ i : Fin n, ‖x i‖ ≤ ρ) →
          ‖MvPolynomial.eval x (schurPolynomial s)‖ ≤ C * r₀ ^ (∑ j : Fin n, s.val j) := by
  let r₀ : ℝ := (1 + ρ) / 2
  have hr₀_gt : ρ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt hρ0 hr₀_gt
  let step : ℝ := (r₀ - ρ) / ((n + 1 : ℕ) : ℝ)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hr₀_gt) (by positivity)
  let rad : Fin n → ℝ := fun i => ρ + ((n - i.val : ℕ) : ℝ) * step
  have hrad_ge_ρ : ∀ i : Fin n, ρ ≤ rad i := fun i =>
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep_pos.le)
  have hrad_pos : ∀ i : Fin n, 0 < rad i := fun i => by
    have hi_pos : (1 : ℝ) ≤ ((n - i.val : ℕ) : ℝ) := by
      have := i.isLt; exact_mod_cast (show 1 ≤ n - i.val by omega)
    dsimp only [rad]
    nlinarith
  have hrad_le_r₀ : ∀ i : Fin n, rad i ≤ r₀ := fun i => by
    have hi_le : ((n - i.val : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n - i.val ≤ n + 1 by omega)
    dsimp only [rad, step]
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc ρ + ((n - i.val : ℕ) : ℝ) * ((r₀ - ρ) / ((n + 1 : ℕ) : ℝ))
        ≤ ρ + ((n + 1 : ℕ) : ℝ) * ((r₀ - ρ) / ((n + 1 : ℕ) : ℝ)) := by
          gcongr
      _ = r₀ := by
          rw [mul_div_cancel₀ _ hn1_pos.ne']
          ring
  have hrad_diff : ∀ {i j : Fin n}, i < j → step ≤ rad i - rad j := by
    intro i j hij
    have hij_nat : (1 : ℝ) ≤ ((n - i.val : ℕ) : ℝ) - ((n - j.val : ℕ) : ℝ) := by
      have hi_lt : i.val < n := i.isLt
      have hj_lt : j.val < n := j.isLt
      have hlt_val : i.val < j.val := hij
      have hle_sub : n - j.val ≤ n - i.val := by omega
      have hsub : ((n - i.val : ℕ) : ℝ) - ((n - j.val : ℕ) : ℝ) =
          (((n - i.val) - (n - j.val) : ℕ) : ℝ) :=
        (Nat.cast_sub hle_sub).symm
      rw [hsub]
      exact_mod_cast (show 1 ≤ (n - i.val) - (n - j.val) by omega)
    dsimp only [rad]
    nlinarith
  let δ : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (rad i - rad j)
  have hδ_pos : 0 < δ :=
    Finset.prod_pos fun i _ =>
      Finset.prod_pos fun j hj => lt_of_lt_of_le hstep_pos (hrad_diff (Finset.mem_Ioi.mp hj))
  let C : ℝ := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) + 1) / δ
  have hC_pos : 0 < C := div_pos (by positivity) hδ_pos
  have htorus_bd : ∀ (s : SchurPartition n) (z : Fin n → ℂ),
      (∀ i : Fin n, ‖z i‖ = rad i) →
        ‖MvPolynomial.eval z (schurPolynomial s)‖ ≤ C * r₀ ^ (∑ j : Fin n, s.val j) := by
    intro s z hz
    have hvand_ge : δ ≤ ‖(Matrix.vandermonde z).det‖ := by
      rw [Matrix.det_vandermonde, norm_prod]
      refine finset_prod_le_prod_real Finset.univ
        (fun i _ => Finset.prod_nonneg fun j hj =>
          le_trans hstep_pos.le (hrad_diff (Finset.mem_Ioi.mp hj)))
        fun i _ => ?_
      rw [norm_prod]
      refine finset_prod_le_prod_real (Finset.Ioi i)
        (fun j hj => le_trans hstep_pos.le (hrad_diff (Finset.mem_Ioi.mp hj)))
        fun j hj => ?_
      have htri : ‖z i‖ - ‖z j‖ ≤ ‖z j - z i‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le (z i) (z j)
      simpa only [hz i, hz j] using htri
    have halt0_norm : ‖MvPolynomial.eval z (polynomialAlternant (n := n) 0)‖ =
        ‖(Matrix.vandermonde z).det‖ := by
      rw [eval_polynomialAlternant_zero_eq_sign_mul_vandermonde, norm_mul]
      have hsign_norm : ‖(Equiv.Perm.sign (Fin.revPerm (n := n)) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;>
          simp [h]
      rw [hsign_norm, one_mul]
    have halt0_ne : MvPolynomial.eval z (polynomialAlternant (n := n) 0) ≠ 0 := by
      intro h0
      have h0n : ‖MvPolynomial.eval z (polynomialAlternant (n := n) 0)‖ = 0 := by simp [h0]
      rw [halt0_norm] at h0n
      linarith
    have halt_s_le :
        ‖MvPolynomial.eval z (polynomialAlternant (n := n) s.val)‖ ≤
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) + 1) * r₀ ^ (∑ j : Fin n, s.val j) := by
      rw [eval_polynomialAlternant_eq_det, Matrix.det_apply']
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ σ : Equiv.Perm (Fin n),
          ‖(Equiv.Perm.sign σ : ℂ) *
            ∏ j : Fin n, z (σ j) ^ (s.val j + Intertwining.Smooth.descentExponents j)‖ ≤
            r₀ ^ (∑ j : Fin n, s.val j) := by
        intro σ
        rw [norm_mul, norm_prod]
        have hsign1 : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign1, one_mul, ← Finset.prod_pow_eq_pow_sum]
        refine finset_prod_le_prod_real Finset.univ (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [norm_pow, hz (σ j)]
        calc (rad (σ j)) ^ (s.val j + Intertwining.Smooth.descentExponents j)
            ≤ r₀ ^ (s.val j + Intertwining.Smooth.descentExponents j) :=
              pow_le_pow_left₀ (hrad_pos (σ j)).le (hrad_le_r₀ (σ j)) _
          _ ≤ r₀ ^ (s.val j) :=
              pow_le_pow_of_le_one hr₀_pos.le hr₀_lt.le (Nat.le_add_right _ _)
      refine (Finset.sum_le_sum fun σ _ => hterm_le σ).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr₀_pos.le _)
    have hbialt := congrArg (fun p => ‖MvPolynomial.eval z p‖) (schurPolynomial_bialternant s)
    rw [map_mul, norm_mul] at hbialt
    have hdiv :
        ‖MvPolynomial.eval z (schurPolynomial s)‖ =
          ‖MvPolynomial.eval z (polynomialAlternant (n := n) s.val)‖ /
            ‖MvPolynomial.eval z (polynomialAlternant (n := n) 0)‖ := by
      rw [eq_div_iff (norm_ne_zero_iff.mpr halt0_ne), mul_comm, ← hbialt]
    rw [hdiv, halt0_norm]
    calc ‖MvPolynomial.eval z (polynomialAlternant (n := n) s.val)‖ /
            ‖(Matrix.vandermonde z).det‖
        ≤ (((Fintype.card (Equiv.Perm (Fin n)) : ℝ) + 1) * r₀ ^ (∑ j : Fin n, s.val j)) / δ :=
          div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg hr₀_pos.le _))
            halt_s_le hδ_pos hvand_ge
      _ = C * r₀ ^ (∑ j : Fin n, s.val j) := by dsimp [C]; ring
  have hstep_mmp : ∀ (k : ℕ), k ≤ n →
      ∀ (s : SchurPartition n) (z : Fin n → ℂ),
        (∀ i : Fin n, i.val < k → ‖z i‖ ≤ rad i) →
        (∀ i : Fin n, k ≤ i.val → ‖z i‖ = rad i) →
          ‖MvPolynomial.eval z (schurPolynomial s)‖ ≤ C * r₀ ^ (∑ j : Fin n, s.val j) := by
    intro k
    induction k with
    | zero =>
      intro _ s z _ h_eq
      exact htorus_bd s z fun i => h_eq i (Nat.zero_le _)
    | succ k' ih =>
      intro hk' s z h_le h_eq
      let idx : Fin n := ⟨k', Nat.lt_of_succ_le hk'⟩
      let g : ℂ → ℂ := fun w =>
        MvPolynomial.eval (Function.update z idx w) (schurPolynomial s)
      have hg_diff : Differentiable ℂ g :=
        differentiable_mvPolynomial_coord (schurPolynomial s) z idx
      have hball_bd : Bornology.IsBounded (Metric.closedBall (0 : ℂ) (rad idx)) :=
        Metric.isBounded_closedBall
      have hz_mem : z idx ∈ Metric.closedBall (0 : ℂ) (rad idx) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact h_le idx (Nat.lt_succ_self k')
      have hfront : ∀ w ∈ frontier (Metric.closedBall (0 : ℂ) (rad idx)),
          ‖g w‖ ≤ C * r₀ ^ (∑ j : Fin n, s.val j) := by
        intro w hw
        rw [frontier_closedBall (0 : ℂ) (hrad_pos idx).ne',
          Metric.mem_sphere, dist_zero_right] at hw
        refine ih (Nat.le_of_succ_le hk') s (Function.update z idx w) ?_ ?_
        · intro i hi_lt
          have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl k' hi_lt
          rw [Function.update_of_ne hne]
          exact h_le i (Nat.lt_succ_of_lt hi_lt)
        · intro i hi_ge
          rcases eq_or_lt_of_le hi_ge with heq | hgt
          · have hii : i = idx := Fin.ext heq.symm
            subst hii
            rw [Function.update_self]
            exact hw
          · have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl k' hgt
            rw [Function.update_of_ne hne]
            exact h_eq i hgt
      have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le
        hball_bd hg_diff.diffContOnCl hfront (subset_closure hz_mem)
      simpa only [g, Function.update_eq_self] using hmmp
  refine ⟨C, r₀, hC_pos, hr₀_gt, hr₀_lt, fun s x hx => ?_⟩
  exact hstep_mmp n le_rfl s x
    (fun i _ => (hx i).trans (hrad_ge_ρ i))
    (fun i hi => absurd i.isLt (not_lt.mpr hi))

/-- **Cauchy's Bialternant Schur Series Identity** across the full open convergence locus
`∀ i j, ‖x i * y j‖ < 1` (covering repeated parameters and non-Ramanujan imbalanced tuples):
`∑_{s : SchurPartition n} s(x) s(y)` converges absolutely to `∏_{i, j} (1 - x_i y_j)⁻¹`. -/
theorem hasSum_schurPolynomial_mul_eq_inv_prod {n : ℕ} (x y : Fin n → ℂ)
    (hxy : ∀ i j : Fin n, ‖x i * y j‖ < 1) :
    Summable (fun s : SchurPartition n =>
      ‖MvPolynomial.eval x (schurPolynomial s) * MvPolynomial.eval y (schurPolynomial s)‖) ∧
    HasSum (fun s : SchurPartition n =>
      MvPolynomial.eval x (schurPolynomial s) * MvPolynomial.eval y (schurPolynomial s))
      (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)⁻¹) := by
  cases n with
  | zero =>
    let def0 : SchurPartition 0 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    have huniq0 : ∀ s : SchurPartition 0, s = def0 :=
      fun s => Subtype.ext (funext fun i => Fin.elim0 i)
    have hs0_eq : schurPolynomial def0 = 1 := by
      apply mul_left_cancel₀ (polynomialAlternant_zero_ne_zero' (n := 0))
      have hb := schurPolynomial_bialternant def0
      have h0 : def0.val = (0 : Fin 0 → ℕ) := funext fun i => Fin.elim0 i
      rw [← hb, h0, mul_one]
    refine ⟨Summable.of_finite, ?_⟩
    have hfin_eq :
        (∑ s : SchurPartition 0,
          MvPolynomial.eval x (schurPolynomial s) * MvPolynomial.eval y (schurPolynomial s)) =
        ∏ i : Fin 0, ∏ j : Fin 0, (1 - x i * y j)⁻¹ := by
      have hcard1 : (Finset.univ : Finset (SchurPartition 0)) = {def0} := by
        ext s; simp [huniq0 s]
      rw [hcard1, Finset.sum_singleton, hs0_eq]
      simp
    rw [← hfin_eq]
    exact hasSum_fintype _
  | succ m =>
    -- Step 1: Homogeneity rescaling so both `x'` and `y'` lie strictly inside the unit polydisk
    let Mx : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => ‖x i‖)
    let My : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) => ‖y j‖)
    have hMx_ge : ∀ i : Fin (m + 1), ‖x i‖ ≤ Mx :=
      fun i => Finset.le_sup' (fun k => ‖x k‖) (Finset.mem_univ i)
    have hMy_ge : ∀ j : Fin (m + 1), ‖y j‖ ≤ My :=
      fun j => Finset.le_sup' (fun k => ‖y k‖) (Finset.mem_univ j)
    have hMx_nn : 0 ≤ Mx := le_trans (norm_nonneg (x 0)) (hMx_ge 0)
    have hMy_nn : 0 ≤ My := le_trans (norm_nonneg (y 0)) (hMy_ge 0)
    have hprod_lt : Mx * My < 1 := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖x i‖)
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => ‖y j‖)
      dsimp only [Mx, My]
      rw [hi₀, hj₀, ← norm_mul]
      exact hxy i₀ j₀
    let c_scale : ℝ := if My = 0 then Mx + 1 else (Mx + My⁻¹) / 2
    have hc_bounds : 0 < c_scale ∧ Mx < c_scale ∧ c_scale * My < 1 := by
      by_cases hMy0 : My = 0
      · dsimp only [c_scale]
        rw [ite_eq_left hMy0]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [hMy0, mul_zero]
        exact zero_lt_one
      · have hMy_pos : 0 < My := lt_of_le_of_ne hMy_nn (Ne.symm hMy0)
        have hMx_lt_inv : Mx < My⁻¹ := by
          rw [← one_div]
          exact (lt_div_iff₀ hMy_pos).mpr hprod_lt
        dsimp only [c_scale]
        rw [ite_eq_right hMy0]
        have hinv_pos : 0 < My⁻¹ := inv_pos.mpr hMy_pos
        refine ⟨by linarith, by linarith, ?_⟩
        calc ((Mx + My⁻¹) / 2) * My = (Mx * My + My⁻¹ * My) / 2 := by ring
          _ = (Mx * My + 1) / 2 := by rw [inv_mul_cancel₀ hMy_pos.ne']
          _ < 1 := by linarith
    have hc_pos : 0 < c_scale := hc_bounds.1
    let x' : Fin (m + 1) → ℂ := fun i => ((c_scale⁻¹ : ℝ) : ℂ) * x i
    let y' : Fin (m + 1) → ℂ := fun j => (c_scale : ℂ) * y j
    have hx'_lt : ∀ i : Fin (m + 1), ‖x' i‖ < 1 := by
      intro i
      dsimp only [x']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      rw [inv_mul_lt_iff₀ hc_pos, mul_one]
      exact lt_of_le_of_lt (hMx_ge i) hc_bounds.2.1
    have hy'_lt : ∀ j : Fin (m + 1), ‖y' j‖ < 1 := by
      intro j
      dsimp only [y']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hMy_ge j) hc_pos.le) hc_bounds.2.2
    have hterm_inv : ∀ s : SchurPartition (m + 1),
        MvPolynomial.eval x' (schurPolynomial s) * MvPolynomial.eval y' (schurPolynomial s) =
          MvPolynomial.eval x (schurPolynomial s) * MvPolynomial.eval y (schurPolynomial s) := by
      intro s
      dsimp only [x', y']
      rw [eval_schurPolynomial_smul s ((c_scale⁻¹ : ℝ) : ℂ) x,
        eval_schurPolynomial_smul s (c_scale : ℂ) y]
      have hc_ne : (c_scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      simp only [Complex.ofReal_inv]
      calc (((c_scale : ℂ)⁻¹) ^ (∑ j : Fin (m + 1), s.val j) *
              MvPolynomial.eval x (schurPolynomial s)) *
            ((c_scale : ℂ) ^ (∑ j : Fin (m + 1), s.val j) *
              MvPolynomial.eval y (schurPolynomial s))
          = (((c_scale : ℂ)⁻¹ * (c_scale : ℂ)) ^ (∑ j : Fin (m + 1), s.val j)) *
              (MvPolynomial.eval x (schurPolynomial s) *
                MvPolynomial.eval y (schurPolynomial s)) := by
              rw [mul_pow]
              ring
        _ = MvPolynomial.eval x (schurPolynomial s) *
              MvPolynomial.eval y (schurPolynomial s) := by
              rw [inv_mul_cancel₀ hc_ne, one_pow, one_mul]
    have hxy'_prod : ∀ i j : Fin (m + 1), x' i * y' j = x i * y j := by
      intro i j
      dsimp only [x', y']
      have hc_ne : (c_scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      simp only [Complex.ofReal_inv]
      calc ((c_scale : ℂ)⁻¹ * x i) * ((c_scale : ℂ) * y j)
          = ((c_scale : ℂ)⁻¹ * (c_scale : ℂ)) * (x i * y j) := by ring
        _ = x i * y j := by rw [inv_mul_cancel₀ hc_ne, one_mul]
    simp_rw [← hterm_inv, ← hxy'_prod]
    -- Step 2: Uniform geometric majorant on a closed polydisk of radius `ρ < 1`
    let ρ₀ : ℝ := max
      (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => ‖x' i‖))
      (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) => ‖y' j‖))
    have hρ₀_lt : ρ₀ < 1 := by
      refine max_lt ?_ ?_
      · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => hx'_lt i
      · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => hy'_lt j
    let ρ : ℝ := (ρ₀ + 1) / 2
    have hρ0 : 0 ≤ ρ := by
      have h0 : 0 ≤ ρ₀ := le_trans (norm_nonneg (x' 0))
        (le_trans (Finset.le_sup' (fun i => ‖x' i‖) (Finset.mem_univ 0)) (le_max_left _ _))
      dsimp [ρ]; linarith
    have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
    have hρ_gt : ρ₀ < ρ := by dsimp [ρ]; linarith
    obtain ⟨C_bd, r₀, hC_pos, _, hr₀_lt1, hpoly_bd⟩ :=
      exists_schurPolynomial_polydisk_bound (n := m + 1) hρ0 hρ_lt1
    have hr₀_nn : 0 ≤ r₀ := le_trans hρ0 (le_of_lt ‹ρ < r₀›)
    have hmaj_summ : Summable (fun s : SchurPartition (m + 1) =>
        C_bd ^ 2 * (r₀ ^ 2) ^ (∑ j : Fin (m + 1), s.val j)) := by
      have hgrid_summ : Summable (fun f : Fin (m + 1) → ℕ =>
          ∏ j : Fin (m + 1), (r₀ ^ 2) ^ (f j)) := by
        have h1d : Summable (fun k : ℕ => (r₀ ^ 2) ^ k) :=
          summable_geometric_of_lt_one (sq_nonneg r₀) (by nlinarith)
        have hfin : ∀ d : ℕ, Summable (fun f : Fin d → ℕ => ∏ j : Fin d, (r₀ ^ 2) ^ (f j)) := by
          intro d
          induction d with
          | zero => simpa using (Summable.of_finite : Summable fun _ : Fin 0 → ℕ => (1 : ℝ))
          | succ d' ihd =>
            let ev : (ℕ × (Fin d' → ℕ)) ≃ (Fin (d' + 1) → ℕ) :=
              { toFun := fun p => Fin.cons p.1 p.2
                invFun := fun f => (f 0, Fin.tail f)
                left_inv := fun p => by simp
                right_inv := fun f => Fin.cons_self_tail f }
            rw [← ev.summable_iff]
            have hprod := h1d.mul_of_nonneg ihd
              (fun _ => pow_nonneg (sq_nonneg r₀) _)
              (fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg (sq_nonneg r₀) _)
            refine hprod.congr fun p => ?_
            dsimp only [Function.comp_apply, ev]
            rw [Fin.prod_univ_succ]
            simp
        exact hfin (m + 1)
      have hsub_summ : Summable (fun s : SchurPartition (m + 1) =>
          (r₀ ^ 2) ^ (∑ j : Fin (m + 1), s.val j)) := by
        have heq_fn : (fun s : SchurPartition (m + 1) =>
            (r₀ ^ 2) ^ (∑ j : Fin (m + 1), s.val j)) =
            fun s : SchurPartition (m + 1) => ∏ j : Fin (m + 1), (r₀ ^ 2) ^ (s.val j) := by
          funext s
          exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun j => s.val j) (r₀ ^ 2)).symm
        rw [heq_fn]
        exact hgrid_summ.comp_injective Subtype.val_injective
      exact hsub_summ.mul_left (C_bd ^ 2)
    have hpt_maj : ∀ {u v : Fin (m + 1) → ℂ},
        (∀ i, ‖u i‖ ≤ ρ) → (∀ j, ‖v j‖ ≤ ρ) →
        ∀ s : SchurPartition (m + 1),
          ‖MvPolynomial.eval u (schurPolynomial s) *
            MvPolynomial.eval v (schurPolynomial s)‖ ≤
          C_bd ^ 2 * (r₀ ^ 2) ^ (∑ j : Fin (m + 1), s.val j) := by
      intro u v hu hv s
      rw [norm_mul]
      calc ‖MvPolynomial.eval u (schurPolynomial s)‖ *
              ‖MvPolynomial.eval v (schurPolynomial s)‖
          ≤ (C_bd * r₀ ^ (∑ j, s.val j)) * (C_bd * r₀ ^ (∑ j, s.val j)) :=
            mul_le_mul (hpoly_bd s u hu) (hpoly_bd s v hv)
              (norm_nonneg _) (mul_nonneg hC_pos.le (pow_nonneg hr₀_nn _))
        _ = C_bd ^ 2 * (r₀ ^ 2) ^ (∑ j : Fin (m + 1), s.val j) := by
            rw [sq, sq, mul_pow]
            ring
    have hx'_le_ρ : ∀ i : Fin (m + 1), ‖x' i‖ ≤ ρ := fun i =>
      le_trans (Finset.le_sup' (fun k => ‖x' k‖) (Finset.mem_univ i))
        (le_trans (le_max_left _ _) hρ_gt.le)
    have hy'_le_ρ : ∀ j : Fin (m + 1), ‖y' j‖ ≤ ρ := fun j =>
      le_trans (Finset.le_sup' (fun k => ‖y' k‖) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hρ_gt.le)
    have hsumm_x'y' : Summable (fun s : SchurPartition (m + 1) =>
        ‖MvPolynomial.eval x' (schurPolynomial s) *
          MvPolynomial.eval y' (schurPolynomial s)‖) :=
      hmaj_summ.of_nonneg_of_le (fun _ => norm_nonneg _)
        (hpt_maj hx'_le_ρ hy'_le_ρ)
    refine ⟨hsumm_x'y', ?_⟩
    -- Step 3: Perturb `(x', y')` inside `‖·‖ ≤ ρ` to distinct tuples `(x_k, y_k) → (x', y')`
    have hdistinct_id : ∀ {u v : Fin (m + 1) → ℂ},
        (∀ i, ‖u i‖ ≤ ρ) → (∀ j, ‖v j‖ ≤ ρ) →
        Function.Injective u → Function.Injective v →
          (∑' s : SchurPartition (m + 1),
            MvPolynomial.eval u (schurPolynomial s) *
              MvPolynomial.eval v (schurPolynomial s)) =
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - u i * v j)⁻¹ := by
      intro u v hu hv hu_inj hv_inj
      have huv_lt1 : ∀ i j : Fin (m + 1), ‖u i * v j‖ < 1 := by
        intro i j
        rw [norm_mul]
        calc ‖u i‖ * ‖v j‖ ≤ ρ * ρ :=
              mul_le_mul (hu i) (hv j) (norm_nonneg _) hρ0
          _ < 1 * 1 := mul_lt_mul'' hρ_lt1 hρ_lt1 hρ0 hρ0
          _ = 1 := one_mul 1
      have huv_ne : ∀ i j : Fin (m + 1), 1 - u i * v j ≠ 0 := by
        intro i j h0
        have hn : ‖u i * v j‖ = 1 := by
          have : u i * v j = 1 := (sub_eq_zero.mp h0).symm
          simp [this]
        exact (huv_lt1 i j).ne hn
      have hs_uv : Summable (fun s : SchurPartition (m + 1) =>
          MvPolynomial.eval u (schurPolynomial s) *
            MvPolynomial.eval v (schurPolynomial s)) :=
        (hmaj_summ.of_nonneg_of_le (fun _ => norm_nonneg _) (hpt_maj hu hv)).of_norm
      have htend_part : Tendsto
          (fun N : ℕ =>
            ∑ s ∈ schurPartitionsBelow (m + 1) N,
              MvPolynomial.eval u (schurPolynomial s) *
                MvPolynomial.eval v (schurPolynomial s))
          atTop
          (𝓝 (∑' s : SchurPartition (m + 1),
            MvPolynomial.eval u (schurPolynomial s) *
              MvPolynomial.eval v (schurPolynomial s))) := by
        refine hs_uv.hasSum.comp (tendsto_atTop.mpr fun T => ?_)
        let B_max : ℕ :=
          T.sup (fun s : SchurPartition (m + 1) => s.val 0) + (m + 1)
        refine Filter.eventually_atTop.mpr ⟨B_max, fun N hN s hsT => ?_⟩
        rw [mem_schurPartitionsBelow_iff]
        intro j
        have hsj : s.val j ≤ T.sup (fun t : SchurPartition (m + 1) => t.val 0) :=
          le_trans (s.2 (Fin.zero_le j))
            (Finset.le_sup (f := fun t : SchurPartition (m + 1) => t.val 0) hsT)
        have hdesc : Intertwining.Smooth.descentExponents j < m + 1 := by
          unfold Intertwining.Smooth.descentExponents
          omega
        dsimp only [B_max] at hN
        omega
      have htend_det : Tendsto
          (fun N : ℕ =>
            (Matrix.of fun i j : Fin (m + 1) =>
              ∑ k ∈ Finset.range N, (u i * v j) ^ k).det)
          atTop
          (𝓝 ((Matrix.of fun i j : Fin (m + 1) => (1 - u i * v j)⁻¹).det)) := by
        have hmat_tend : Tendsto
            (fun N : ℕ =>
              Matrix.of fun i j : Fin (m + 1) =>
                ∑ k ∈ Finset.range N, (u i * v j) ^ k)
            atTop
            (𝓝 (Matrix.of fun i j : Fin (m + 1) => (1 - u i * v j)⁻¹)) :=
          tendsto_pi_nhds.mpr fun i =>
            tendsto_pi_nhds.mpr fun j =>
              (hasSum_geometric_of_norm_lt_one (huv_lt1 i j)).tendsto_sum_nat
        exact (Continuous.matrix_det continuous_id).tendsto _ |>.comp hmat_tend
      have hv_prod_ne :
          (Matrix.vandermonde u).det * (Matrix.vandermonde v).det ≠ 0 :=
        mul_ne_zero
          (Matrix.det_vandermonde_ne_zero_iff.mpr hu_inj)
          (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj)
      have hmul_lim :
          (Matrix.of fun i j : Fin (m + 1) => (1 - u i * v j)⁻¹).det =
            ((Matrix.vandermonde u).det * (Matrix.vandermonde v).det) *
              (∑' s : SchurPartition (m + 1),
                MvPolynomial.eval u (schurPolynomial s) *
                  MvPolynomial.eval v (schurPolynomial s)) := by
        refine tendsto_nhds_unique htend_det ?_
        have h1 : Tendsto
            (fun N : ℕ =>
              (MvPolynomial.eval u (polynomialAlternant (n := m + 1) 0) *
                MvPolynomial.eval v (polynomialAlternant (n := m + 1) 0)) *
                ∑ s ∈ schurPartitionsBelow (m + 1) N,
                  MvPolynomial.eval u (schurPolynomial s) *
                    MvPolynomial.eval v (schurPolynomial s))
            atTop
            (𝓝 ((MvPolynomial.eval u (polynomialAlternant (n := m + 1) 0) *
              MvPolynomial.eval v (polynomialAlternant (n := m + 1) 0)) *
              (∑' s : SchurPartition (m + 1),
                MvPolynomial.eval u (schurPolynomial s) *
                  MvPolynomial.eval v (schurPolynomial s)))) :=
          htend_part.const_mul _
        rw [eval_polynomialAlternant_zero_mul u v] at h1
        refine h1.congr fun N => ?_
        rw [det_geomPartial_eq_sum_schurPolynomial u v N, eval_polynomialAlternant_zero_mul u v]
      have hcauchy := prod_mul_det_cauchy_eq_vandermonde u v huv_ne
      rw [hmul_lim] at hcauchy
      have hprod_ne : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - u i * v j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ =>
          Finset.prod_ne_zero_iff.mpr fun j _ => huv_ne i j
      have hcancel :
          (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - u i * v j)) *
            (∑' s : SchurPartition (m + 1),
              MvPolynomial.eval u (schurPolynomial s) *
                MvPolynomial.eval v (schurPolynomial s)) = 1 := by
        apply mul_left_cancel₀ hv_prod_ne
        calc ((Matrix.vandermonde u).det * (Matrix.vandermonde v).det) *
                ((∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - u i * v j)) *
                  (∑' s : SchurPartition (m + 1),
                    MvPolynomial.eval u (schurPolynomial s) *
                      MvPolynomial.eval v (schurPolynomial s)))
            = (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - u i * v j)) *
                (((Matrix.vandermonde u).det * (Matrix.vandermonde v).det) *
                  (∑' s : SchurPartition (m + 1),
                    MvPolynomial.eval u (schurPolynomial s) *
                      MvPolynomial.eval v (schurPolynomial s))) := by ring
          _ = ((Matrix.vandermonde u).det * (Matrix.vandermonde v).det) * 1 := by
                rw [hcauchy, mul_one]
      have hinv_prod :
          (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - u i * v j)⁻¹) =
            (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - u i * v j))⁻¹ := by
        simp_rw [Finset.prod_inv_distrib]
      rw [hinv_prod]
      exact eq_inv_of_mul_eq_one_right hcancel
    -- Build explicit distinct perturbation sequence `(x_k, y_k) → (x', y')` inside `‖·‖ ≤ ρ`
    have hex_distinct_seq : ∀ z : Fin (m + 1) → ℂ,
        (∀ i : Fin (m + 1), ‖z i‖ ≤ ρ₀) →
        ∃ z_seq : ℕ → Fin (m + 1) → ℂ,
          Tendsto z_seq atTop (𝓝 z) ∧
          ∀ᶠ k : ℕ in atTop,
            (∀ i : Fin (m + 1), ‖z_seq k i‖ ≤ ρ) ∧ Function.Injective (z_seq k) := by
      intro z hz_ρ₀
      let badSet : Set ℝ :=
        ⋃ p : {q : Fin (m + 1) × Fin (m + 1) // q.1 ≠ q.2},
          {ε : ℝ | z p.1.1 + (ε : ℂ) * (p.1.1.val : ℂ) =
                   z p.1.2 + (ε : ℂ) * (p.1.2.val : ℂ)}
      have hbad_fin : badSet.Finite := by
        refine Set.finite_iUnion fun p => ?_
        have hdiff_ne : ((p.1.2.val : ℂ) - (p.1.1.val : ℂ)) ≠ 0 := by
          intro h0
          apply p.2
          exact Fin.ext (Nat.cast_injective (R := ℂ) (sub_eq_zero.mp h0).symm)
        refine (Set.finite_singleton
          (((z p.1.1 - z p.1.2) / ((p.1.2.val : ℂ) - (p.1.1.val : ℂ))).re)).subset ?_
        intro ε hε
        change z p.1.1 + (ε : ℂ) * (p.1.1.val : ℂ) =
          z p.1.2 + (ε : ℂ) * (p.1.2.val : ℂ) at hε
        have hε_c : (ε : ℂ) =
            (z p.1.1 - z p.1.2) / ((p.1.2.val : ℂ) - (p.1.1.val : ℂ)) := by
          rw [eq_div_iff hdiff_ne]
          linear_combination -hε
        have hε_re := congrArg Complex.re hε_c
        simpa using hε_re
      let ε_seq : ℕ → ℝ := fun k => (ρ - ρ₀) / (((m + 2) * (k + 1) : ℕ) : ℝ)
      have hε_pos : ∀ k : ℕ, 0 < ε_seq k := fun k =>
        div_pos (sub_pos.mpr hρ_gt) (by positivity)
      have hε_inj : Function.Injective ε_seq := by
        intro k₁ k₂ hEq
        dsimp only [ε_seq] at hEq
        have hpos_num : ρ - ρ₀ ≠ 0 := (sub_pos.mpr hρ_gt).ne'
        have hd₁ : (((m + 2) * (k₁ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        have hd₂ : (((m + 2) * (k₂ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [div_eq_div_iff hd₁ hd₂] at hEq
        have hmul_eq : (((m + 2) * (k₂ + 1) : ℕ) : ℝ) = (((m + 2) * (k₁ + 1) : ℕ) : ℝ) :=
          mul_left_cancel₀ hpos_num hEq
        have hnat_eq : (m + 2) * (k₂ + 1) = (m + 2) * (k₁ + 1) :=
          Nat.cast_injective hmul_eq
        have hk_succ : k₂ + 1 = k₁ + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 2) hnat_eq
        omega
      have hε_tend : Tendsto ε_seq atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 := h1.const_mul ((ρ - ρ₀) / ((m + 2 : ℕ) : ℝ))
        rw [mul_zero] at h2
        refine h2.congr fun k => ?_
        dsimp only [ε_seq]
        rw [Nat.cast_mul, div_mul_eq_div_div, div_eq_mul_inv ((ρ - ρ₀) / ((m + 2 : ℕ) : ℝ))]
      let z_seq : ℕ → Fin (m + 1) → ℂ := fun k i =>
        z i + (ε_seq k : ℂ) * (i.val : ℂ)
      have hz_tend : Tendsto z_seq atTop (𝓝 z) := by
        refine tendsto_pi_nhds.mpr fun i => ?_
        simpa using tendsto_const_nhds.add
          (((Complex.continuous_ofReal.tendsto 0).comp hε_tend).mul tendsto_const_nhds)
      have hev_not_bad : ∀ᶠ k : ℕ in atTop, ε_seq k ∉ badSet := by
        have hfin_pre : (ε_seq ⁻¹' badSet).Finite := hbad_fin.preimage hε_inj.injOn
        have hcof : (ε_seq ⁻¹' badSet)ᶜ ∈ Filter.cofinite := Filter.mem_cofinite.mpr (by simpa using hfin_pre)
        rwa [Nat.cofinite_eq_atTop] at hcof
      refine ⟨z_seq, hz_tend, hev_not_bad.mono fun k hk_not_bad => ⟨?_, ?_⟩⟩
      · intro i
        dsimp only [z_seq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hε_pos k).le, Complex.norm_natCast]
        have hi_le : (i.val : ℝ) ≤ ((m + 2) * (k + 1) : ℕ) := by
          have := i.isLt
          exact_mod_cast (show i.val ≤ (m + 2) * (k + 1) by nlinarith)
        have hpert_le : ε_seq k * (i.val : ℝ) ≤ ρ - ρ₀ := by
          dsimp only [ε_seq]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hi_le (sub_pos.mpr hρ_gt).le
        linarith [hz_ρ₀ i]
      · intro i₁ i₂ hEq
        by_contra hne
        apply hk_not_bad
        exact Set.mem_iUnion.mpr ⟨⟨(i₁, i₂), hne⟩, hEq⟩
    obtain ⟨x_seq, hx_tend, hx_ev⟩ := hex_distinct_seq x' (fun i =>
      le_trans (Finset.le_sup' (fun k => ‖x' k‖) (Finset.mem_univ i)) (le_max_left _ _))
    obtain ⟨y_seq, hy_tend, hy_ev⟩ := hex_distinct_seq y' (fun j =>
      le_trans (Finset.le_sup' (fun k => ‖y' k‖) (Finset.mem_univ j)) (le_max_right _ _))
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hx_ev.and hy_ev)
    let x_g : ℕ → Fin (m + 1) → ℂ := fun k => x_seq (k + K₀)
    let y_g : ℕ → Fin (m + 1) → ℂ := fun k => y_seq (k + K₀)
    have hxg_tend : Tendsto x_g atTop (𝓝 x') := hx_tend.comp (tendsto_add_atTop_nat K₀)
    have hyg_tend : Tendsto y_g atTop (𝓝 y') := hy_tend.comp (tendsto_add_atTop_nat K₀)
    have htend_tsum : Tendsto
        (fun k : ℕ =>
          ∑' s : SchurPartition (m + 1),
            MvPolynomial.eval (x_g k) (schurPolynomial s) *
              MvPolynomial.eval (y_g k) (schurPolynomial s))
        atTop
        (𝓝 (∑' s : SchurPartition (m + 1),
          MvPolynomial.eval x' (schurPolynomial s) *
            MvPolynomial.eval y' (schurPolynomial s))) := by
      let F_seq : ℕ → SchurPartition (m + 1) → ℂ := fun k s =>
        MvPolynomial.eval (x_g k) (schurPolynomial s) *
          MvPolynomial.eval (y_g k) (schurPolynomial s)
      let F_lim : SchurPartition (m + 1) → ℂ := fun s =>
        MvPolynomial.eval x' (schurPolynomial s) *
          MvPolynomial.eval y' (schurPolynomial s)
      let bound : SchurPartition (m + 1) → ℝ := fun s =>
        C_bd ^ 2 * (r₀ ^ 2) ^ (∑ j : Fin (m + 1), s.val j)
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε3 : 0 < ε / 3 := by linarith
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hmaj_summ.hasSum) (ε / 3) hε3
      have htail_bound :
          (∑' s : {s : SchurPartition (m + 1) // s ∉ T}, bound s.1) < ε / 3 := by
        have hsplit :
            (∑ s ∈ T, bound s) +
              (∑' s : {s : SchurPartition (m + 1) // s ∉ T}, bound s.1) =
              ∑' s, bound s :=
          hmaj_summ.sum_add_tsum_compl
        have hdist := hT T le_rfl
        rw [Real.dist_eq] at hdist
        have hnn : 0 ≤ ∑' s : {s : SchurPartition (m + 1) // s ∉ T}, bound s.1 :=
          tsum_nonneg fun s => mul_nonneg (sq_nonneg C_bd) (pow_nonneg (sq_nonneg r₀) _)
        have hdiff :
            |(∑ s ∈ T, bound s) - ∑' s, bound s| =
              ∑' s : {s : SchurPartition (m + 1) // s ∉ T}, bound s.1 := by
          rw [← hsplit, sub_add_cancel_left, abs_neg, abs_of_nonneg hnn]
        rwa [← hdiff]
      have hfin_tend : Tendsto (fun k : ℕ => ∑ s ∈ T, F_seq k s) atTop
          (𝓝 (∑ s ∈ T, F_lim s)) :=
        tendsto_finsetSum T fun s _ =>
          ((continuous_mvPolynomial_eval (schurPolynomial s)).tendsto x' |>.comp hxg_tend).mul
            ((continuous_mvPolynomial_eval (schurPolynomial s)).tendsto y' |>.comp hyg_tend)
      obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hfin_tend) (ε / 3) hε3
      refine ⟨K₁, fun k hk => ?_⟩
      have hk_maj := hpt_maj (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1.1
        (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.1
      have hsumm_k : Summable (F_seq k) :=
        (hmaj_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hk_maj).of_norm
      have hsumm_lim : Summable F_lim := hsumm_x'y'.of_norm
      have htail_k :
          ‖(∑' s, F_seq k s) - ∑ s ∈ T, F_seq k s‖ < ε / 3 := by
        rw [← hsumm_k.sum_add_tsum_compl (s := T), add_sub_cancel_left]
        have hcompl_bd : Summable (fun s : {s : SchurPartition (m + 1) // s ∉ T} => bound s.1) :=
          hmaj_summ.subtype _
        calc ‖∑' s : {s : SchurPartition (m + 1) // s ∉ T}, F_seq k s.1‖
            ≤ ∑' s : {s : SchurPartition (m + 1) // s ∉ T}, ‖F_seq k s.1‖ :=
              norm_tsum_le_tsum_norm (hsumm_k.norm.subtype _)
          _ ≤ ∑' s : {s : SchurPartition (m + 1) // s ∉ T}, bound s.1 :=
              (hsumm_k.norm.subtype _).tsum_le_tsum (fun s => hk_maj s.1) hcompl_bd
          _ < ε / 3 := htail_bound
      have htail_lim :
          ‖(∑' s, F_lim s) - ∑ s ∈ T, F_lim s‖ < ε / 3 := by
        rw [← hsumm_lim.sum_add_tsum_compl (s := T), add_sub_cancel_left]
        have hcompl_bd : Summable (fun s : {s : SchurPartition (m + 1) // s ∉ T} => bound s.1) :=
          hmaj_summ.subtype _
        calc ‖∑' s : {s : SchurPartition (m + 1) // s ∉ T}, F_lim s.1‖
            ≤ ∑' s : {s : SchurPartition (m + 1) // s ∉ T}, ‖F_lim s.1‖ :=
              norm_tsum_le_tsum_norm (hsumm_x'y'.subtype _)
          _ ≤ ∑' s : {s : SchurPartition (m + 1) // s ∉ T}, bound s.1 :=
              (hsumm_x'y'.subtype _).tsum_le_tsum (fun s => hpt_maj hx'_le_ρ hy'_le_ρ s.1) hcompl_bd
          _ < ε / 3 := htail_bound
      have hmid : ‖(∑ s ∈ T, F_seq k s) - ∑ s ∈ T, F_lim s‖ < ε / 3 := by
        simpa only [dist_eq_norm] using hK₁ k hk
      rw [dist_eq_norm]
      have hdecomp :
          (∑' s, F_seq k s) - (∑' s, F_lim s) =
            ((∑' s, F_seq k s) - ∑ s ∈ T, F_seq k s) +
              ((∑ s ∈ T, F_seq k s) - ∑ s ∈ T, F_lim s) -
              ((∑' s, F_lim s) - ∑ s ∈ T, F_lim s) := by ring
      change ‖(∑' s, F_seq k s) - (∑' s, F_lim s)‖ < ε
      rw [hdecomp]
      calc ‖((∑' s, F_seq k s) - ∑ s ∈ T, F_seq k s) +
              ((∑ s ∈ T, F_seq k s) - ∑ s ∈ T, F_lim s) -
              ((∑' s, F_lim s) - ∑ s ∈ T, F_lim s)‖
          ≤ ‖((∑' s, F_seq k s) - ∑ s ∈ T, F_seq k s) +
              ((∑ s ∈ T, F_seq k s) - ∑ s ∈ T, F_lim s)‖ +
              ‖(∑' s, F_lim s) - ∑ s ∈ T, F_lim s‖ := norm_sub_le _ _
        _ ≤ ‖(∑' s, F_seq k s) - ∑ s ∈ T, F_seq k s‖ +
              ‖(∑ s ∈ T, F_seq k s) - ∑ s ∈ T, F_lim s‖ +
              ‖(∑' s, F_lim s) - ∑ s ∈ T, F_lim s‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    have htend_rhs : Tendsto
        (fun k : ℕ =>
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_g k i * y_g k j)⁻¹)
        atTop
        (𝓝 (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x' i * y' j)⁻¹)) := by
      refine tendsto_finsetProd Finset.univ fun i _ =>
        tendsto_finsetProd Finset.univ fun j _ => ?_
      have hne_ij : 1 - x' i * y' j ≠ 0 := by
        intro h0
        have hn1 : ‖x' i * y' j‖ = 1 := by
          have : x' i * y' j = 1 := (sub_eq_zero.mp h0).symm
          simp [this]
        have hlt1 : ‖x' i * y' j‖ < 1 := by
          rw [norm_mul]
          calc ‖x' i‖ * ‖y' j‖ ≤ 1 * ‖y' j‖ :=
                mul_le_mul_of_nonneg_right (hx'_lt i).le (norm_nonneg _)
            _ = ‖y' j‖ := one_mul _
            _ < 1 := hy'_lt j
        exact hlt1.ne hn1
      have hsub_tend : Tendsto (fun k : ℕ => 1 - x_g k i * y_g k j) atTop
          (𝓝 (1 - x' i * y' j)) :=
        tendsto_const_nhds.sub
          (((tendsto_pi_nhds.mp hxg_tend i)).mul ((tendsto_pi_nhds.mp hyg_tend j)))
      exact hsub_tend.inv₀ hne_ij
    have heq_seq : ∀ k : ℕ,
        (∑' s : SchurPartition (m + 1),
          MvPolynomial.eval (x_g k) (schurPolynomial s) *
            MvPolynomial.eval (y_g k) (schurPolynomial s)) =
        ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_g k i * y_g k j)⁻¹ := by
      intro k
      have hk := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      exact hdistinct_id hk.1.1 hk.2.1 hk.1.2 hk.2.2
    have htsum_eq :
        (∑' s : SchurPartition (m + 1),
          MvPolynomial.eval x' (schurPolynomial s) *
            MvPolynomial.eval y' (schurPolynomial s)) =
        ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x' i * y' j)⁻¹ :=
      tendsto_nhds_unique htend_tsum (htend_rhs.congr fun k => (heq_seq k).symm)
    rw [← htsum_eq]
    exact hsumm_x'y'.of_norm.hasSum

end CauchySchurBialternantIdentity

section UnramifiedSphericalEqualRankJPSS

open TruthMines.Core.LinearAlgebra.GeneralLinear

/-- Every unordered `SatakeParameter n` admits an inducing tuple `α : Fin n → ℂˣ`
ordered in nondecreasing complex norm `‖(α 0 : ℂ)‖ ≤ ⋯ ≤ ‖(α (n - 1) : ℂ)‖`. -/
theorem exists_monotone_norm_inducingValues {n : ℕ} (A : SatakeParameter n) :
    ∃ α : Fin n → ℂˣ,
      Monotone (fun i : Fin n => ‖(α i : ℂ)‖) ∧
        SatakeParameter.ofInducingValues α = A := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    apply Subtype.ext
    have h0 : A.eigenvalues = 0 := Multiset.card_eq_zero.mp A.card_eigenvalues
    change (0 : Multiset ℂˣ) = A.eigenvalues
    exact h0.symm
  | succ m ih =>
    have hpos : 0 < A.eigenvalues.card := by
      rw [A.card_eigenvalues]
      exact Nat.succ_pos m
    have hne_ms : A.eigenvalues ≠ 0 := fun h0 => by simp [h0] at hpos
    have hne_fs : A.eigenvalues.toFinset.Nonempty := by
      obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hne_ms
      exact ⟨u, Multiset.mem_toFinset.mpr hu⟩
    obtain ⟨u₀, hu₀_fs, hu₀_min⟩ :=
      A.eigenvalues.toFinset.exists_min_image (fun u : ℂˣ => ‖(u : ℂ)‖) hne_fs
    have hu₀ : u₀ ∈ A.eigenvalues := Multiset.mem_toFinset.mp hu₀_fs
    let A' : SatakeParameter m := ⟨A.eigenvalues.erase u₀, by
      rw [Multiset.card_erase_of_mem hu₀, A.card_eigenvalues]
      rfl⟩
    obtain ⟨α', hmono', hα'_eq⟩ := ih A'
    let α : Fin (m + 1) → ℂˣ := Fin.cons u₀ α'
    have hα'_mem : ∀ i : Fin m, α' i ∈ A.eigenvalues := by
      intro i
      have hmem' : α' i ∈ A'.eigenvalues := by
        rw [← hα'_eq]
        change α' i ∈ ((List.ofFn α' : List ℂˣ) : Multiset ℂˣ)
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      exact Multiset.mem_of_mem_erase hmem'
    refine ⟨α, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => le_rfl) (fun j' _ => ?_) j
        simp only [α, Fin.cons_zero, Fin.cons_succ]
        exact hu₀_min (α' j') (Multiset.mem_toFinset.mpr (hα'_mem j'))
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
        · simp only [α, Fin.cons_succ]
          exact hmono' (Fin.succ_le_succ_iff.mp hij)
    · apply Subtype.ext
      change ((List.ofFn (Fin.cons u₀ α') : List ℂˣ) : Multiset ℂˣ) = A.1
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change u₀ ::ₘ (SatakeParameter.ofInducingValues α').1 = A.1
      rw [hα'_eq]
      exact Multiset.cons_erase hu₀

/-- When `α : Fin n → ℂˣ` is ordered in nondecreasing norm, every positive-root factor
`1 - q_v⁻¹ (α i / α j)` (`i < j`) satisfies `‖q_v⁻¹ (α i / α j)‖ ≤ q_v⁻¹ < 1`, so the
open-cell Casselman–Shalika Euler factor `casselmanShalikaEuler v α` is unconditionally nonzero
without any Ramanujan or eigenvalue-genericity hypothesis. -/
theorem casselmanShalikaEuler_ne_zero_of_monotone_norm
    {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : FinPlace K) (α : Fin n → ℂˣ)
    (hmono : Monotone (fun i : Fin n => ‖(α i : ℂ)‖)) :
    casselmanShalikaEuler v α ≠ 0 := by
  rw [casselmanShalikaEuler_eq_denominator]
  unfold Whittaker.Spherical.CasselmanAlgebra.denominator
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hlt : p.1 < p.2 :=
    (Whittaker.Spherical.CasselmanAlgebra.mem_positiveRootPairs.mp hp)
  have hle_norm : ‖(α p.1 : ℂ)‖ ≤ ‖(α p.2 : ℂ)‖ := hmono hlt.le
  have hα2_pos : 0 < ‖(α p.2 : ℂ)‖ := norm_pos_iff.mpr (α p.2).ne_zero
  have hdiv_le : ‖(α p.1 : ℂ) / (α p.2 : ℂ)‖ ≤ 1 := by
    rw [norm_div, div_le_one hα2_pos]
    exact hle_norm
  have hq_gt1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_inv_lt1 : ‖((v.asIdeal.absNorm : ℂ))⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hq_gt1
  have hprod_lt1 :
      ‖((v.asIdeal.absNorm : ℂ))⁻¹ * ((α p.1 : ℂ) / (α p.2 : ℂ))‖ < 1 := by
    rw [norm_mul]
    calc ‖((v.asIdeal.absNorm : ℂ))⁻¹‖ * ‖(α p.1 : ℂ) / (α p.2 : ℂ)‖
        ≤ ‖((v.asIdeal.absNorm : ℂ))⁻¹‖ * 1 :=
          mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
      _ = ‖((v.asIdeal.absNorm : ℂ))⁻¹‖ := mul_one _
      _ < 1 := hq_inv_lt1
  unfold Whittaker.Spherical.CasselmanAlgebra.rootFactor
  intro h0
  have heq1 : ((v.asIdeal.absNorm : ℂ))⁻¹ * ((α p.1 : ℂ) / (α p.2 : ℂ)) = 1 := by
    linear_combination -h0
  rw [heq1, norm_one] at hprod_lt1
  exact lt_irrefl (1 : ℝ) hprod_lt1

/-- On any nonnegative dominant partition `castShape μ.val` (`μ : SchurPartition n`, `n ≥ 1`),
`CasselmanShalika.integralSchur` coincides with polynomial evaluation of `schurPolynomial μ`,
absorbing the central shift `μ (n - 1)` via `schurPolynomial_add_const`. -/
theorem integralSchur_castShape_eq_eval_schurPolynomial
    {n : ℕ} [NeZero n] (α : Fin n → ℂˣ) (μ : SchurPartition n)
    (hm : Antitone (castShape μ.val)) :
    integralSchur α (castShape μ.val) hm =
      MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) := by
  unfold integralSchur
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩
  let d : ℕ := μ.val i_last
  have hcs : centralShift (castShape μ.val) = (d : ℤ) := rfl
  let ν : SchurPartition n := shiftedPartition (castShape μ.val) hm
  have hμ_eq :
      μ = ⟨fun j => ν.val j + d, fun _ _ hab => Nat.add_le_add_right (ν.2 hab) d⟩ := by
    apply Subtype.ext
    funext j
    have hle : d ≤ μ.val j := by
      apply μ.2
      change j.val ≤ n - 1
      have := j.isLt
      omega
    change μ.val j = ((μ.val j : ℤ) - (d : ℤ)).toNat + d
    have hsub : ((μ.val j : ℤ) - (d : ℤ)).toNat = μ.val j - d := by omega
    rw [hsub]
    omega
  have hschur_eq :
      schurPolynomial μ =
        (∏ i : Fin n, MvPolynomial.X i ^ d) * schurPolynomial ν := by
    rw [hμ_eq]
    exact schurPolynomial_add_const ν d
  rw [hschur_eq, map_mul, map_prod]
  congr 1
  rw [hcs]
  unfold centralMonomial
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, map_pow, MvPolynomial.eval_X]

/-- At any finite place `v` where the local additive character has unit dual ball
(`(Place.fin v).dualBall = Metric.closedBall 0 1`, holding cofinitely by
`Place.eventually_dualBall`), `StandardCharacter.standardGenericCharacter v` has conductor zero. -/
theorem standardGenericCharacter_isConductorZero
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
    (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1) :
    IsConductorZero v (StandardCharacter.standardGenericCharacter (n := n) v) := by
  have ha : (Place.fin v).dualBall =
      Metric.closedBall 0 ‖((1 : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ := by
    simpa using hdual
  have hscaled := conductorScaledCharacter_isConductorZero (n := n) v 1 ha
  have heq : conductorScaledCharacter (n := n) v 1 =
      StandardCharacter.standardGenericCharacter (n := n) v := by
    ext u
    change (Place.fin v).psi (((1 : (Place.fin v).Completionˣ) : (Place.fin v).Completion) *
      StandardCharacter.simpleRootSum u) =
      (Place.fin v).psi (StandardCharacter.simpleRootSum u)
    rw [Units.val_one, one_mul]
  rwa [heq] at hscaled

/-- At any finite place `v` with `(Place.fin v).dualBall = Metric.closedBall 0 1`, the inverse
standard generic character `(StandardCharacter.standardGenericCharacter v)⁻¹` also has
conductor zero. -/
theorem inv_standardGenericCharacter_isConductorZero
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
    (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1) :
    IsConductorZero v ((StandardCharacter.standardGenericCharacter (n := n) v)⁻¹) := by
  have ha : (Place.fin v).dualBall =
      Metric.closedBall 0 ‖((-1 : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ := by
    simpa using hdual
  have hscaled := conductorScaledCharacter_isConductorZero (n := n) v (-1) ha
  have heq : conductorScaledCharacter (n := n) v (-1) =
      (StandardCharacter.standardGenericCharacter (n := n) v)⁻¹ := by
    apply MonoidHom.ext
    intro u
    apply Units.ext
    have hmul :
        (Place.fin v).psi ((-1 : (Place.fin v).Completion) * StandardCharacter.simpleRootSum u) *
          (Place.fin v).psi (StandardCharacter.simpleRootSum u) = 1 := by
      rw [← (Place.fin v).psi.map_add_eq_mul]
      have hsum0 :
          (-1 : (Place.fin v).Completion) * StandardCharacter.simpleRootSum u +
            StandardCharacter.simpleRootSum u = 0 := by ring
      rw [hsum0, (Place.fin v).psi.map_zero_eq_one]
    have hunit :
        conductorScaledCharacter (n := n) v (-1) u *
          StandardCharacter.standardGenericCharacter (n := n) v u = 1 :=
      Units.ext hmul
    exact congrArg Units.val (mul_eq_one_iff_eq_inv.mp hunit)
  rwa [heq] at hscaled

private lemma isLocallyConstant_basicVec
    {K : Type*} [Field K] [NumberField K] (I : Type*) [Fintype I] (v : FinPlace K) :
    IsLocallyConstant (basicVec I v) := by
  let S : Set (FiniteVector I v) := (integerVec I K (Place.fin v) : Set _)
  have hS_open : IsOpen S := integerVec_isOpen I K (Place.fin v)
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hnhds : (fun y : FiniteVector I v => y - x) ⁻¹' S ∈ 𝓝 x := by
      refine (hS_open.preimage (continuous_id.sub continuous_const)).mem_nhds ?_
      change x - x ∈ integerVec I K (Place.fin v)
      rw [sub_self]
      exact (integerVec I K (Place.fin v)).zero_mem
    refine Filter.mem_of_superset hnhds fun y hy hyS => hx ?_
    have hx_eq : x = y - (y - x) := by abel
    rw [hx_eq]
    exact (integerVec I K (Place.fin v)).sub_mem hyS hy
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ S
  · filter_upwards [hS_open.mem_nhds hx] with y hy
    simp [basicVec, S, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · filter_upwards [hS_closed.isOpen_compl.mem_nhds hx] with y hy
    simp [basicVec, S, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]

/-- Evaluation of the unit-cube row test `basicVec (Fin (m + 1)) v` on the last row of an
Iwasawa orbit element `iwasawaDiagonal v ell * k` (`k ∈ GL_{m+1}(O_v)`): it equals `1` if and
only if `0 ≤ ell (Fin.last m)`, and `0` otherwise. -/
theorem basicVec_lastMatrixRow_iwasawaDiagonal_mul
    {K : Type*} [Field K] [NumberField K] {m : ℕ} (v : FinPlace K)
    (ell : Fin (m + 1) → ℤ) {k : FinitePlaceGL (m + 1) v}
    (hk : k ∈ finitePlaceIntegralSubgroup (m + 1) v) :
    basicVec (Fin (m + 1)) v (lastMatrixRow (iwasawaDiagonal v ell * k)) =
      if 0 ≤ ell (Fin.last m) then 1 else 0 := by
  have hrow : ∀ j : Fin (m + 1),
      lastMatrixRow (iwasawaDiagonal v ell * k) j =
        ((v.uniformizer ^ ell (Fin.last m) : (Place.fin v).Completionˣ) :
          (Place.fin v).Completion) * k.val (Fin.last m) j := by
    intro j
    change ((iwasawaDiagonal v ell).val * k.val) (Fin.last m) j = _
    rw [iwasawaDiagonal, Gn.val_diag, Matrix.diagonal_mul]
  have hnorm_π : ∀ b : ℤ,
      ‖((v.uniformizer ^ b : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ =
        v.step ^ (-b) := by
    intro b
    rw [Units.val_zpow_eq_zpow_val, norm_zpow,
      show ‖(v.uniformizer : (Place.fin v).Completion)‖ = v.step⁻¹ by
        simpa only [v.ord_uniformizer, _root_.zpow_neg_one] using v.norm_eq v.uniformizer,
      _root_.inv_zpow, ← _root_.zpow_neg]
  by_cases h0 : 0 ≤ ell (Fin.last m)
  · rw [ite_eq_left_iff.mpr fun h => (h h0).elim]
    have hmem :
        lastMatrixRow (iwasawaDiagonal v ell * k) ∈
          (integerVec (Fin (m + 1)) K (Place.fin v) : Set _) := by
      refine (AddSubgroup.mem_pi _).mpr fun j _ => (Place.mem_subring_fin v _).mpr ?_
      rw [hrow j, norm_mul, hnorm_π]
      have hπ_le1 : v.step ^ (-ell (Fin.last m)) ≤ 1 := by
        rw [← _root_.zpow_zero v.step]
        exact (zpow_right_mono₀ v.one_lt_step.le) (by omega)
      have hk_le1 : ‖k.val (Fin.last m) j‖ ≤ 1 :=
        finitePlaceIntegralEntryNorm v hk (Fin.last m) j
      calc v.step ^ (-ell (Fin.last m)) * ‖k.val (Fin.last m) j‖
          ≤ 1 * 1 := mul_le_mul hπ_le1 hk_le1 (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    exact Set.indicator_of_mem hmem _
  · rw [ite_eq_right_iff.mpr fun h => (h0 h).elim]
    have hlt0 : ell (Fin.last m) < 0 := lt_of_not_ge h0
    have hnotMem :
        lastMatrixRow (iwasawaDiagonal v ell * k) ∉
          (integerVec (Fin (m + 1)) K (Place.fin v) : Set _) := by
      intro hmem
      let u_pos : (Place.fin v).Completion :=
        ((v.uniformizer ^ (-ell (Fin.last m)) : (Place.fin v).Completionˣ) :
          (Place.fin v).Completion)
      let y : Fin (m + 1) → (Place.fin v).Completion :=
        lastMatrixRow (iwasawaDiagonal v ell * k)
      have hy_mem : ∀ j : Fin (m + 1), y j ∈ (Place.fin v).subring := fun j =>
        (AddSubgroup.mem_pi _).mp hmem j (Set.mem_univ j)
      have hk_inv_mem : ∀ j : Fin (m + 1),
          (k⁻¹ : FinitePlaceGL (m + 1) v).val j (Fin.last m) ∈ (Place.fin v).subring := fun j =>
        (Place.mem_subring_fin v _).mpr
          (finitePlaceIntegralEntryNorm v ((finitePlaceIntegralSubgroup (m + 1) v).inv_mem hk)
            j (Fin.last m))
      have hk_entry : ∀ j : Fin (m + 1), k.val (Fin.last m) j = u_pos * y j := by
        intro j
        dsimp only [u_pos, y]
        rw [hrow j, ← mul_assoc]
        have hmul_one :
            ((v.uniformizer ^ (-ell (Fin.last m)) : (Place.fin v).Completionˣ) :
              (Place.fin v).Completion) *
            ((v.uniformizer ^ ell (Fin.last m) : (Place.fin v).Completionˣ) :
              (Place.fin v).Completion) = 1 := by
          rw [← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        rw [hmul_one, one_mul]
      have hone_eq :
          (1 : (Place.fin v).Completion) =
            u_pos * ∑ j : Fin (m + 1),
              y j * (k⁻¹ : FinitePlaceGL (m + 1) v).val j (Fin.last m) := by
        have hmat : (k.val * (k⁻¹ : FinitePlaceGL (m + 1) v).val) (Fin.last m) (Fin.last m) = 1 := by
          rw [Units.mul_inv, Matrix.one_apply_eq]
        rw [← hmat, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hk_entry j, mul_assoc]
      let S_sum : (Place.fin v).Completion :=
        ∑ j : Fin (m + 1), y j * (k⁻¹ : FinitePlaceGL (m + 1) v).val j (Fin.last m)
      have hS_sub : S_sum ∈ (Place.fin v).subring :=
        (Place.fin v).subring.sum_mem fun j _ =>
          (Place.fin v).subring.mul_mem (hy_mem j) (hk_inv_mem j)
      have hS_norm : ‖S_sum‖ ≤ 1 := (Place.mem_subring_fin v S_sum).mp hS_sub
      have hu_norm : ‖u_pos‖ < 1 := by
        dsimp only [u_pos]
        rw [hnorm_π, neg_neg, ← _root_.zpow_zero v.step]
        exact (zpow_right_strictMono₀ v.one_lt_step) hlt0
      have h1_lt : (1 : ℝ) < 1 := by
        calc (1 : ℝ) = ‖(1 : (Place.fin v).Completion)‖ := norm_one.symm
          _ = ‖u_pos * S_sum‖ := congrArg norm hone_eq
          _ = ‖u_pos‖ * ‖S_sum‖ := norm_mul u_pos S_sum
          _ ≤ ‖u_pos‖ * 1 := mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _)
          _ = ‖u_pos‖ := mul_one _
          _ < 1 := hu_norm
      exact lt_irrefl (1 : ℝ) h1_lt
    exact Set.indicator_of_notMem hnotMem _

private lemma torusHalf_sq_mul_inv_zpow
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K) (ell : Fin n → ℤ) :
    (((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell) : ℝ) : ℂ) *
      (torusHalf v ell) ^ 2 = 1 := by
  have hq_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hth :
      (torusHalf v ell) ^ 2 = (v.asIdeal.absNorm : ℂ) ^ (positiveRootOrderSum ell) := by
    unfold torusHalf
    rw [borelHalfModulus_eq_zpow, borel_diag_orders, Units.val_zpow_eq_zpow_val,
      ← zpow_natCast, ← _root_.zpow_mul, mul_comm (positiveRootOrderSum ell),
      _root_.zpow_mul, zpow_natCast, residueCardSqrt_sq]
  rw [hth, Complex.ofReal_zpow, Complex.ofReal_natCast, ← zpow_add₀ hq_ne,
    neg_add_cancel, zpow_zero]

private lemma finitePlaceDetModule_iwasawaDiagonal_mul_integral
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
    (ell : Fin n → ℤ) {k : FinitePlaceGL n v}
    (hk : k ∈ finitePlaceIntegralSubgroup n v) :
    finitePlaceDetModule v (iwasawaDiagonal v ell * k) =
      (v.asIdeal.absNorm : ℝ) ^ (-(∑ i : Fin n, ell i)) := by
  rw [finitePlaceDetModule_mul, finitePlaceDetModule_eq_one_of_integral v hk, mul_one]
  have hzpow_sum :
      ∀ (s : Finset (Fin n)) (u : (Place.fin v).Completionˣ),
        (∏ i ∈ s, u ^ ell i) = u ^ (∑ i ∈ s, ell i) := by
    intro s u
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, _root_.zpow_add]
  have hdet :
      Matrix.GeneralLinearGroup.det (iwasawaDiagonal v ell) =
        v.uniformizer ^ (∑ i : Fin n, ell i) := by
    change Gn.det (Gn.diag (fun i => v.uniformizer ^ ell i)) = _
    rw [Gn.det_diag]
    exact hzpow_sum Finset.univ v.uniformizer
  change (Place.fin v).moduleCharacter
      (Matrix.GeneralLinearGroup.det (iwasawaDiagonal v ell) : (Place.fin v).Completion) = _
  rw [hdet, moduleCharacter_uniformizer_zpow]

private lemma cpow_absNorm_neg_natCast
    {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (d : ℕ) (s : ℂ) :
    (((v.asIdeal.absNorm : ℝ) ^ (-(d : ℤ)) : ℝ) : ℂ) ^ s =
      ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ d := by
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have harg : (v.asIdeal.absNorm : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast]
    exact Complex.arg_ofReal_of_nonneg hq.le
  let z : ℤ := -(d : ℤ)
  have hlo : -Real.pi < (z : ℝ) * (v.asIdeal.absNorm : ℂ).arg := by
    simpa [harg] using Real.pi_pos
  have hhi : (z : ℝ) * (v.asIdeal.absNorm : ℂ).arg ≤ Real.pi := by
    simpa [harg] using Real.pi_pos.le
  change (((v.asIdeal.absNorm : ℝ) ^ z : ℝ) : ℂ) ^ s = _
  rw [Complex.ofReal_zpow, Complex.ofReal_natCast, ← zpow_natCast ((v.asIdeal.absNorm : ℂ) ^ (-s)) d,
    ← Complex.cpow_int_mul, ← Complex.cpow_int_mul' hlo hhi]
  congr 1
  dsimp only [z]
  push_cast
  ring

/-- Product expansion of `((ofInducingValues α).tensor (ofInducingValues β)).eulerDen v s`. -/
theorem eulerDen_tensor_ofInducingValues
    {K : Type*} [Field K] [NumberField K] {n₁ n₂ : ℕ}
    (v : FinPlace K) (α : Fin n₁ → ℂˣ) (β : Fin n₂ → ℂˣ) (s : ℂ) :
    ((SatakeParameter.ofInducingValues α).tensor
      (SatakeParameter.ofInducingValues β)).eulerDen v s =
      ∏ i : Fin n₁, ∏ j : Fin n₂,
        (1 - (α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)) := by
  unfold SatakeParameter.eulerDen SatakeParameter.eulerPolynomial SatakeParameter.tensor
    SatakeParameter.ofInducingValues SatakeParameter.eigenvalues
  dsimp only
  have hsprod :
      ((List.ofFn α : Multiset ℂˣ) ×ˢ (List.ofFn β : Multiset ℂˣ)) =
        (((Finset.univ : Finset (Fin n₁)) ×ˢ (Finset.univ : Finset (Fin n₂))).val.map
          fun p : Fin n₁ × Fin n₂ => (α p.1, β p.2)) := by
    have hL : ∀ {m : ℕ} (γ : Fin m → ℂˣ),
        (List.ofFn γ : Multiset ℂˣ) = (Finset.univ : Finset (Fin m)).val.map γ := by
      intro m γ
      rw [List.ofFn_eq_map]
      rfl
    rw [hL α, hL β, Finset.product_val]
    generalize (Finset.univ : Finset (Fin n₁)).val = s₁
    generalize (Finset.univ : Finset (Fin n₂)).val = s₂
    induction s₁ using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product, ih,
        Multiset.map_add, Multiset.map_map, Multiset.map_map]
      rfl
  rw [hsprod, Multiset.map_map, Multiset.map_map]
  change Polynomial.eval ((v.asIdeal.absNorm : ℂ) ^ (-s))
    (∏ p ∈ (Finset.univ : Finset (Fin n₁)) ×ˢ (Finset.univ : Finset (Fin n₂)),
      (1 - Polynomial.C (((α p.1 * β p.2 : ℂˣ) : ℂ)) * Polynomial.X)) = _
  rw [Polynomial.eval_prod, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp [Units.val_mul, mul_assoc]

private def unramifiedSphericalZetaKernel
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ) :
    LeftUnipotentQuotient (m + 1) v → ℂ :=
  equalRankZetaKernel v
    (unramifiedPrincipalSeries v α)
    (whittakerFunctional v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric)
    (unramifiedPrincipalSeries v β)
    (whittakerFunctional v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric)
    (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
    (basicVec (Fin (m + 1)) v) s

private lemma whittakerFunctional_covariant_upperPos
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α : Fin (m + 1) → ℂˣ)
    (u : Gn.N (m + 1) (Place.fin v).Completion)
    (w : UnramifiedPrincipalSeriesSpace v α) :
    whittakerFunctional v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      (unramifiedPrincipalSeries v α u.val w) =
    (upperUnipotentWhittakerCharacter v (m + 1) u).val *
      whittakerFunctional v α
        (StandardCharacter.standardGenericCharacter (n := m + 1) v)
        (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric w := by
  let u' : Intertwining.inversionUnipotent (Place.fin v).Completion (Fin.revPerm (n := m + 1)) :=
    ⟨u.val,
      (Whittaker.Exhaustion.longestInversion_eq_upperUnipotent
        (F := (Place.fin v).Completion) (n := m + 1)).ge u.prop⟩
  exact whittakerFunctional_covariant v α
    (StandardCharacter.standardGenericCharacter (n := m + 1) v)
    (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric u' w

private lemma whittakerFunctional_covariant_upperNeg
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (β : Fin (m + 1) → ℂˣ)
    (u : Gn.N (m + 1) (Place.fin v).Completion)
    (z : UnramifiedPrincipalSeriesSpace v β) :
    whittakerFunctional v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      (unramifiedPrincipalSeries v β u.val z) =
    ((upperUnipotentWhittakerCharacter v (m + 1) u)⁻¹).val *
      whittakerFunctional v β
        ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
        (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric z := by
  let u' : Intertwining.inversionUnipotent (Place.fin v).Completion (Fin.revPerm (n := m + 1)) :=
    ⟨u.val,
      (Whittaker.Exhaustion.longestInversion_eq_upperUnipotent
        (F := (Place.fin v).Completion) (n := m + 1)).ge u.prop⟩
  exact whittakerFunctional_covariant v β
    ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
    (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric u' z

private def unramifiedSphericalOrbitVal
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ) (ell : Fin (m + 1) → ℤ) : ℂ :=
  sphericalWhittaker v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      (iwasawaDiagonal v ell) *
    sphericalWhittaker v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      (iwasawaDiagonal v ell) *
    (if 0 ≤ ell (Fin.last m) then 1 else 0) *
    (((v.asIdeal.absNorm : ℝ) ^ (-(∑ i : Fin (m + 1), ell i)) : ℝ) : ℂ) ^ s

private lemma unramifiedSphericalZetaKernel_on_orbit
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ)
    (ell : Fin (m + 1) → ℤ) {k : FinitePlaceGL (m + 1) v}
    (hk : k ∈ finitePlaceIntegralSubgroup (m + 1) v) :
    unramifiedSphericalZetaKernel v hdual α β s
      (leftUnipotentProjection v (iwasawaDiagonal v ell * k)) =
      unramifiedSphericalOrbitVal v hdual α β s ell := by
  have hproj := equalRankZetaKernel_projection v
    (unramifiedPrincipalSeries v α)
    (whittakerFunctional v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric)
    (unramifiedPrincipalSeries v β)
    (whittakerFunctional v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric)
    (whittakerFunctional_covariant_upperPos v hdual α)
    (whittakerFunctional_covariant_upperNeg v hdual β)
    (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
    (basicVec (Fin (m + 1)) v) s (iwasawaDiagonal v ell * k)
  have hWα :
      whittakerFunctional v α
        (StandardCharacter.standardGenericCharacter (n := m + 1) v)
        (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
        (unramifiedPrincipalSeries v α (iwasawaDiagonal v ell * k)
          (normalizedSphericalVector v α).val) =
      sphericalWhittaker v α
        (StandardCharacter.standardGenericCharacter (n := m + 1) v)
        (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
        (iwasawaDiagonal v ell) :=
    sphericalWhittaker_right v α
      (StandardCharacter.standardGenericCharacter (n := m + 1) v)
      (standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      ⟨k, hk⟩ (iwasawaDiagonal v ell)
  have hWβ :
      whittakerFunctional v β
        ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
        (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
        (unramifiedPrincipalSeries v β (iwasawaDiagonal v ell * k)
          (normalizedSphericalVector v β).val) =
      sphericalWhittaker v β
        ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
        (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
        (iwasawaDiagonal v ell) :=
    sphericalWhittaker_right v β
      ((StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹)
      (inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual).smoothGeneric
      ⟨k, hk⟩ (iwasawaDiagonal v ell)
  unfold unramifiedSphericalZetaKernel unramifiedSphericalOrbitVal
  exact hproj.trans
    (congrArg₂ (· * ·)
      (congrArg₂ (· * ·)
        (congrArg₂ (· * ·) hWα hWβ)
        (basicVec_lastMatrixRow_iwasawaDiagonal_mul v ell hk))
      (congrArg (fun r : ℝ => (r : ℂ) ^ s)
        (finitePlaceDetModule_iwasawaDiagonal_mul_integral v ell hk)))

private lemma measurable_unramifiedSphericalZetaKernel
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ) :
    Measurable (unramifiedSphericalZetaKernel v hdual α β s) := by
  intro U _
  obtain ⟨_, hcover⟩ := iwasawaQuotientOrbit_partition (n := m + 1) v
  have hpre :
      unramifiedSphericalZetaKernel v hdual α β s ⁻¹' U =
        ⋃ ell : Fin (m + 1) → ℤ,
          if unramifiedSphericalOrbitVal v hdual α β s ell ∈ U then
            iwasawaQuotientOrbit (n := m + 1) v ell
          else ∅ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_iUnion]
    have hq_mem : q ∈ ⋃ ell : Fin (m + 1) → ℤ, iwasawaQuotientOrbit (n := m + 1) v ell := by
      rw [hcover]; exact Set.mem_univ q
    obtain ⟨ell₀, hq₀⟩ := Set.mem_iUnion.mp hq_mem
    obtain ⟨k₀, rfl⟩ := (mem_iwasawaQuotientOrbit_iff v ell₀ q).mp hq₀
    constructor
    · intro hU
      rw [unramifiedSphericalZetaKernel_on_orbit v hdual α β s ell₀ k₀.property] at hU
      refine ⟨ell₀, ?_⟩
      rw [ite_eq_left_iff.mpr fun h => (h hU).elim]
      exact hq₀
    · rintro ⟨ell, hq_ell⟩
      by_cases hval : unramifiedSphericalOrbitVal v hdual α β s ell ∈ U
      · rw [ite_eq_left_iff.mpr fun h => (h hval).elim] at hq_ell
        obtain ⟨k, hk⟩ := (mem_iwasawaQuotientOrbit_iff v ell _).mp hq_ell
        rw [← hk, unramifiedSphericalZetaKernel_on_orbit v hdual α β s ell k.property]
        exact hval
      · rw [ite_eq_right_iff.mpr fun h => (hval h).elim] at hq_ell
        exact hq_ell.elim
  rw [hpre]
  refine MeasurableSet.iUnion fun ell => ?_
  by_cases hval : unramifiedSphericalOrbitVal v hdual α β s ell ∈ U
  · rw [ite_eq_left_iff.mpr fun h => (h hval).elim]
    exact (isOpen_iwasawaQuotientOrbit (n := m + 1) v ell).measurableSet
  · rw [ite_eq_right_iff.mpr fun h => (hval h).elim]
    exact MeasurableSet.empty

private lemma unramifiedSphericalWeightedOrbit_castShape
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ) (μ : SchurPartition (m + 1)) :
    ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (castShape μ.val))) •
      unramifiedSphericalOrbitVal v hdual α β s (castShape μ.val) =
    casselmanShalikaEuler v α * casselmanShalikaEuler v β *
      (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) *
        MvPolynomial.eval (fun j => ((v.asIdeal.absNorm : ℂ) ^ (-s)) * (β j : ℂ))
          (schurPolynomial μ)) := by
  have hm : Antitone (castShape μ.val) := fun i j hij => Int.ofNat_le.mpr (μ.2 hij)
  have h0 : 0 ≤ castShape μ.val (Fin.last m) := Int.natCast_nonneg _
  let hψPos := standardGenericCharacter_isConductorZero (n := m + 1) v hdual
  let hψNeg := inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual
  unfold unramifiedSphericalOrbitVal
  rw [Complex.real_smul, ite_eq_left_iff.mpr (fun h => (h h0).elim), mul_one,
    casselmanShalika v α _ hψPos (castShape μ.val),
    casselmanShalika v β _ hψNeg (castShape μ.val),
    dite_eq_left hm, dite_eq_left hm,
    integralSchur_castShape_eq_eval_schurPolynomial α μ hm,
    integralSchur_castShape_eq_eval_schurPolynomial β μ hm]
  have hsum_cast :
      (∑ i : Fin (m + 1), castShape μ.val i) = ((∑ i : Fin (m + 1), μ.val i : ℕ) : ℤ) := by
    simp [castShape]
  rw [hsum_cast, cpow_absNorm_neg_natCast v (∑ i : Fin (m + 1), μ.val i) s,
    eval_schurPolynomial_smul μ ((v.asIdeal.absNorm : ℂ) ^ (-s)) (fun j => (β j : ℂ))]
  have hth_cancel := torusHalf_sq_mul_inv_zpow v (castShape μ.val)
  calc (((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (castShape μ.val)) : ℝ) : ℂ) *
          (torusHalf v (castShape μ.val) * casselmanShalikaEuler v α *
            MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) *
          (torusHalf v (castShape μ.val) * casselmanShalikaEuler v β *
            MvPolynomial.eval (fun i => (β i : ℂ)) (schurPolynomial μ)) *
          ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ ∑ i : Fin (m + 1), μ.val i)
      = ((((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (castShape μ.val)) : ℝ) : ℂ) *
          (torusHalf v (castShape μ.val)) ^ 2) *
        (casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) *
            (((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ (∑ i : Fin (m + 1), μ.val i) *
              MvPolynomial.eval (fun j => (β j : ℂ)) (schurPolynomial μ)))) := by ring
    _ = casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          (MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial μ) *
            (((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ (∑ i : Fin (m + 1), μ.val i) *
              MvPolynomial.eval (fun j => (β j : ℂ)) (schurPolynomial μ))) := by
        rw [hth_cancel, one_mul]

/-- **All-Rank Unramified Spherical Equal-Rank JPSS Local `L`-Factor**:
at any finite place `v` of a number field `K` where `(Place.fin v).dualBall = Metric.closedBall 0 1`
(which holds for all but finitely many `v` by `Place.eventually_dualBall`), and for any inducing
parameters `α, β : Fin (m + 1) → ℂˣ` (`m : ℕ`), the genuine equal-rank Rankin–Selberg quotient
integral `equalRankZeta` on `LeftUnipotentQuotient (m + 1) v` against the unit-cube row indicator
`basicVec (Fin (m + 1)) v` converges absolutely whenever
`∀ i j, ‖(α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1` and evaluates to
`casselmanShalikaEuler v α * casselmanShalikaEuler v β * (((ofInducingValues α).tensor (ofInducingValues β)).eulerDen v s)⁻¹`. -/
theorem unramified_spherical_equalRankZeta_eq_inv_eulerDen
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (α β : Fin (m + 1) → ℂˣ) (s : ℂ)
    (hconv : ∀ i j : Fin (m + 1),
      ‖(α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) :
    let ψPos := StandardCharacter.standardGenericCharacter (n := m + 1) v
    let ψNeg := (StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹
    let hψPos := standardGenericCharacter_isConductorZero (n := m + 1) v hdual
    let hψNeg := inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual
    Integrable
      (equalRankZetaKernel v
        (unramifiedPrincipalSeries v α) (whittakerFunctional v α ψPos hψPos.smoothGeneric)
        (unramifiedPrincipalSeries v β) (whittakerFunctional v β ψNeg hψNeg.smoothGeneric)
        (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
        (basicVec (Fin (m + 1)) v) s)
      (leftUnipotentQuotientMeasure (m + 1) v) ∧
    equalRankZeta v
        (unramifiedPrincipalSeries v α) (whittakerFunctional v α ψPos hψPos.smoothGeneric)
        (unramifiedPrincipalSeries v β) (whittakerFunctional v β ψNeg hψNeg.smoothGeneric)
        (leftUnipotentQuotientMeasure (m + 1) v)
        (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
        (basicVec (Fin (m + 1)) v) s =
      casselmanShalikaEuler v α * casselmanShalikaEuler v β *
        (((SatakeParameter.ofInducingValues α).tensor
          (SatakeParameter.ofInducingValues β)).eulerDen v s)⁻¹ := by
  change Integrable (unramifiedSphericalZetaKernel v hdual α β s)
      (leftUnipotentQuotientMeasure (m + 1) v) ∧
    (∫ q, unramifiedSphericalZetaKernel v hdual α β s q
      ∂leftUnipotentQuotientMeasure (m + 1) v) = _
  have hker_meas : Measurable (unramifiedSphericalZetaKernel v hdual α β s) :=
    measurable_unramifiedSphericalZetaKernel v hdual α β s
  let q_s : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-s)
  let x_val : Fin (m + 1) → ℂ := fun i => (α i : ℂ)
  let y_val : Fin (m + 1) → ℂ := fun j => q_s * (β j : ℂ)
  have hxy_lt1 : ∀ i j : Fin (m + 1), ‖x_val i * y_val j‖ < 1 := by
    intro i j
    have heq : x_val i * y_val j = (α i : ℂ) * (β j : ℂ) * q_s := by
      dsimp only [x_val, y_val]; ring
    rw [heq]
    exact hconv i j
  obtain ⟨hschur_norm_summ, hschur_hasSum⟩ :=
    hasSum_schurPolynomial_mul_eq_inv_prod x_val y_val hxy_lt1
  let weightedOrbit : (Fin (m + 1) → ℤ) → ℂ := fun ell =>
    ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) •
      unramifiedSphericalOrbitVal v hdual α β s ell
  let schurTerm : SchurPartition (m + 1) → ℂ := fun μ =>
    casselmanShalikaEuler v α * casselmanShalikaEuler v β *
      (MvPolynomial.eval x_val (schurPolynomial μ) *
        MvPolynomial.eval y_val (schurPolynomial μ))
  have hcastShape_inj : Function.Injective
      (fun μ : SchurPartition (m + 1) => castShape μ.val) := by
    intro μ₁ μ₂ hEq
    apply Subtype.ext
    funext i
    exact Int.ofNat.inj (congrFun hEq i)
  have hweighted_castShape : ∀ μ : SchurPartition (m + 1),
      weightedOrbit (castShape μ.val) = schurTerm μ :=
    unramifiedSphericalWeightedOrbit_castShape v hdual α β s
  have hweighted_outside : ∀ ell : Fin (m + 1) → ℤ,
      (¬ ∃ μ : SchurPartition (m + 1), castShape μ.val = ell) →
        weightedOrbit ell = 0 := by
    intro ell hnot
    dsimp only [weightedOrbit, unramifiedSphericalOrbitVal]
    by_cases hm : Antitone ell
    · by_cases h0 : 0 ≤ ell (Fin.last m)
      · exfalso
        apply hnot
        let μ : SchurPartition (m + 1) :=
          ⟨fun i => (ell i).toNat, fun i j hij => Int.toNat_le_toNat (hm hij)⟩
        refine ⟨μ, funext fun i => ?_⟩
        have hle : 0 ≤ ell i := h0.trans (hm (Fin.le_last i))
        exact Int.toNat_of_nonneg hle
      · simp [h0]
    · rw [casselmanShalika v α _
        (standardGenericCharacter_isConductorZero (n := m + 1) v hdual) ell,
        dite_eq_right hm]
      simp
  have hK_meas : MeasurableSet
      (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)) :=
    (finitePlaceIntegralSubgroup_isOpen (m + 1) v).measurableSet
  have hK_vol :
      finitePlaceSphericalHaar (m + 1) v
        (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)) = 1 :=
    finitePlaceSphericalHaar_unitMass v
  have hschurTerm_norm_summ : Summable (fun μ : SchurPartition (m + 1) => ‖schurTerm μ‖) := by
    have heq_n : (fun μ : SchurPartition (m + 1) => ‖schurTerm μ‖) =
        fun μ => ‖casselmanShalikaEuler v α * casselmanShalikaEuler v β‖ *
          ‖MvPolynomial.eval x_val (schurPolynomial μ) *
            MvPolynomial.eval y_val (schurPolynomial μ)‖ := by
      funext μ; dsimp only [schurTerm]; exact norm_mul _ _
    rw [heq_n]
    exact hschur_norm_summ.mul_left _
  have hweighted_norm_summ : Summable (fun ell : Fin (m + 1) → ℤ => ‖weightedOrbit ell‖) := by
    have hinj_norm :
        ∀ ell ∉ Set.range (fun μ : SchurPartition (m + 1) => castShape μ.val),
          ‖weightedOrbit ell‖ = 0 := by
      intro ell hnot
      rw [hweighted_outside ell hnot, norm_zero]
    rw [← Function.Injective.summable_iff hcastShape_inj hinj_norm]
    simpa only [Function.comp_def, hweighted_castShape] using hschurTerm_norm_summ
  have hint_ker :
      Integrable (unramifiedSphericalZetaKernel v hdual α β s)
        (leftUnipotentQuotientMeasure (m + 1) v) := by
    refine ⟨hker_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_leftUnipotentQuotient_iwasawa_arithmetic v hker_meas.enorm]
    have hq_pos : 0 < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hterm_enorm : ∀ ell : Fin (m + 1) → ℤ,
        ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) *
          (∫⁻ k in (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)),
            ‖unramifiedSphericalZetaKernel v hdual α β s
              (leftUnipotentProjection v (iwasawaDiagonal v ell * k))‖ₑ
              ∂finitePlaceSphericalHaar (m + 1) v) =
        ENNReal.ofReal ‖weightedOrbit ell‖ := by
      intro ell
      have hcongr :
          (∫⁻ k in (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)),
            ‖unramifiedSphericalZetaKernel v hdual α β s
              (leftUnipotentProjection v (iwasawaDiagonal v ell * k))‖ₑ
              ∂finitePlaceSphericalHaar (m + 1) v) =
          ‖unramifiedSphericalOrbitVal v hdual α β s ell‖ₑ := by
        rw [setLIntegral_congr_fun hK_meas
            (fun k hk => congrArg (‖·‖ₑ)
              (unramifiedSphericalZetaKernel_on_orbit v hdual α β s ell hk)),
          lintegral_const, Measure.restrict_apply_univ, hK_vol, mul_one]
      rw [hcongr]
      have hw_nn : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell) :=
        (zpow_pos hq_pos _).le
      have hnorm_w :
          ‖weightedOrbit ell‖ =
            ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) *
              ‖unramifiedSphericalOrbitVal v hdual α β s ell‖ := by
        dsimp only [weightedOrbit]
        rw [norm_smul, Real.norm_of_nonneg hw_nn]
      rw [hnorm_w, ENNReal.ofReal_mul hw_nn, ← ofReal_norm]
    simp_rw [hterm_enorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hweighted_norm_summ]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_ker, ?_⟩
  have hiw_hasSum :=
    hasSum_integral_leftUnipotentQuotient_iwasawa_arithmetic v hker_meas hint_ker
  have horbit_avg : ∀ ell : Fin (m + 1) → ℤ,
      ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) •
        (∫ k in (finitePlaceIntegralSubgroup (m + 1) v : Set (FinitePlaceGL (m + 1) v)),
          unramifiedSphericalZetaKernel v hdual α β s
            (leftUnipotentProjection v (iwasawaDiagonal v ell * k))
            ∂finitePlaceSphericalHaar (m + 1) v) =
      weightedOrbit ell := by
    intro ell
    congr 1
    rw [setIntegral_congr_fun hK_meas
        (fun k hk => unramifiedSphericalZetaKernel_on_orbit v hdual α β s ell hk),
      setIntegral_const, measureReal_def, hK_vol, ENNReal.toReal_one, one_smul]
  simp_rw [horbit_avg] at hiw_hasSum
  have hschur_sum :
      HasSum schurTerm
        (casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_val i * y_val j)⁻¹) :=
    hschur_hasSum.mul_left (casselmanShalikaEuler v α * casselmanShalikaEuler v β)
  have hweighted_hasSum :
      HasSum weightedOrbit
        (casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_val i * y_val j)⁻¹) := by
    have hinj_zero :
        ∀ ell ∉ Set.range (fun μ : SchurPartition (m + 1) => castShape μ.val),
          weightedOrbit ell = 0 := fun ell hnot => hweighted_outside ell hnot
    rw [← Function.Injective.hasSum_iff hcastShape_inj hinj_zero]
    simpa only [Function.comp_def, hweighted_castShape] using hschur_sum
  have hint_eq :
      (∫ q, unramifiedSphericalZetaKernel v hdual α β s q
        ∂leftUnipotentQuotientMeasure (m + 1) v) =
        casselmanShalikaEuler v α * casselmanShalikaEuler v β *
          ∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_val i * y_val j)⁻¹ :=
    hiw_hasSum.unique hweighted_hasSum
  have hprod_inv :
      (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - x_val i * y_val j)⁻¹) =
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1),
          (1 - (α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹ := by
    simp only [Finset.prod_inv_distrib]
    refine congrArg (Inv.inv : ℂ → ℂ)
      (Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_)
    dsimp only [x_val, y_val, q_s]
    ring
  rw [hint_eq, eulerDen_tensor_ofInducingValues v α β s, hprod_inv]

/-- **Identity-Normalized Unramified Spherical Equal-Rank JPSS Local `L`-Factor for Unordered
Satake Parameters**:
for any unordered `A, B : SatakeParameter (m + 1)` and any finite place `v` with
`(Place.fin v).dualBall = Metric.closedBall 0 1`, norm-sorted inducing tuples `α, β` provide
identity-normalized spherical Whittaker functionals (`l₀ w₀ = 1`, `m₀ z₀ = 1`) whose genuine
equal-rank quotient zeta integral against `basicVec (Fin (m + 1)) v` converges absolutely on
`∀ a ∈ A.eigenvalues, ∀ b ∈ B.eigenvalues, ‖(a : ℂ) * (b : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1`
and equals `((A.tensor B).eulerDen v s)⁻¹` unconditionally (with zero Ramanujan or
distinct-eigenvalue assumption). -/
theorem exists_normalized_unramified_spherical_equalRankZeta_eq_inv_eulerDen
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (v : FinPlace K) (hdual : (Place.fin v).dualBall = Metric.closedBall 0 1)
    (A B : SatakeParameter (m + 1)) :
    ∃ (α β : Fin (m + 1) → ℂˣ)
      (l₀ : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ)
      (m₀ : UnramifiedPrincipalSeriesSpace v β →ₗ[ℂ] ℂ),
      SatakeParameter.ofInducingValues α = A ∧
      SatakeParameter.ofInducingValues β = B ∧
      l₀ (normalizedSphericalVector v α).val = 1 ∧
      m₀ (normalizedSphericalVector v β).val = 1 ∧
      (∀ (u : Gn.N (m + 1) (Place.fin v).Completion) w,
        l₀ (unramifiedPrincipalSeries v α u.val w) =
          (upperUnipotentWhittakerCharacter v (m + 1) u).val * l₀ w) ∧
      (∀ (u : Gn.N (m + 1) (Place.fin v).Completion) z,
        m₀ (unramifiedPrincipalSeries v β u.val z) =
          ((upperUnipotentWhittakerCharacter v (m + 1) u)⁻¹).val * m₀ z) ∧
      ∀ s : ℂ,
        (∀ a ∈ A.eigenvalues, ∀ b ∈ B.eigenvalues,
          ‖(a : ℂ) * (b : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1) →
        Integrable
          (equalRankZetaKernel v
            (unramifiedPrincipalSeries v α) l₀
            (unramifiedPrincipalSeries v β) m₀
            (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
            (basicVec (Fin (m + 1)) v) s)
          (leftUnipotentQuotientMeasure (m + 1) v) ∧
        equalRankZeta v
            (unramifiedPrincipalSeries v α) l₀
            (unramifiedPrincipalSeries v β) m₀
            (leftUnipotentQuotientMeasure (m + 1) v)
            (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
            (basicVec (Fin (m + 1)) v) s =
          ((A.tensor B).eulerDen v s)⁻¹ := by
  obtain ⟨α, hα_mono, hα_eq⟩ := exists_monotone_norm_inducingValues A
  obtain ⟨β, hβ_mono, hβ_eq⟩ := exists_monotone_norm_inducingValues B
  let ψPos := StandardCharacter.standardGenericCharacter (n := m + 1) v
  let ψNeg := (StandardCharacter.standardGenericCharacter (n := m + 1) v)⁻¹
  let hψPos := standardGenericCharacter_isConductorZero (n := m + 1) v hdual
  let hψNeg := inv_standardGenericCharacter_isConductorZero (n := m + 1) v hdual
  have hcsα_ne : casselmanShalikaEuler v α ≠ 0 :=
    casselmanShalikaEuler_ne_zero_of_monotone_norm v α hα_mono
  have hcsβ_ne : casselmanShalikaEuler v β ≠ 0 :=
    casselmanShalikaEuler_ne_zero_of_monotone_norm v β hβ_mono
  let l := whittakerFunctional v α ψPos hψPos.smoothGeneric
  let m_func := whittakerFunctional v β ψNeg hψNeg.smoothGeneric
  let l₀ : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ :=
    (casselmanShalikaEuler v α)⁻¹ • l
  let m₀ : UnramifiedPrincipalSeriesSpace v β →ₗ[ℂ] ℂ :=
    (casselmanShalikaEuler v β)⁻¹ • m_func
  let ι_N := Subgroup.inclusion
    (Whittaker.Exhaustion.longestInversion_eq_upperUnipotent
      (F := (Place.fin v).Completion) (n := m + 1)).ge
  refine ⟨α, β, l₀, m₀, hα_eq, hβ_eq, ?_, ?_, ?_, ?_, ?_⟩
  · change (casselmanShalikaEuler v α)⁻¹ * l (normalizedSphericalVector v α).val = 1
    have hl1 : l (normalizedSphericalVector v α).val = casselmanShalikaEuler v α := by
      have h1 := sphericalWhittaker_at_one v α ψPos hψPos
      unfold sphericalWhittaker at h1
      rwa [map_one, Module.End.one_apply] at h1
    rw [hl1, inv_mul_cancel₀ hcsα_ne]
  · change (casselmanShalikaEuler v β)⁻¹ * m_func (normalizedSphericalVector v β).val = 1
    have hm1 : m_func (normalizedSphericalVector v β).val = casselmanShalikaEuler v β := by
      have h1 := sphericalWhittaker_at_one v β ψNeg hψNeg
      unfold sphericalWhittaker at h1
      rwa [map_one, Module.End.one_apply] at h1
    rw [hm1, inv_mul_cancel₀ hcsβ_ne]
  · intro u w
    have hcov : l (unramifiedPrincipalSeries v α u.val w) =
        (upperUnipotentWhittakerCharacter v (m + 1) u).val * l w :=
      whittakerFunctional_covariant v α ψPos hψPos.smoothGeneric (ι_N u) w
    change (casselmanShalikaEuler v α)⁻¹ * l (unramifiedPrincipalSeries v α u.val w) =
      (upperUnipotentWhittakerCharacter v (m + 1) u).val *
        ((casselmanShalikaEuler v α)⁻¹ * l w)
    rw [hcov]
    ring
  · intro u z
    have hcov : m_func (unramifiedPrincipalSeries v β u.val z) =
        ((upperUnipotentWhittakerCharacter v (m + 1) u)⁻¹).val * m_func z :=
      whittakerFunctional_covariant v β ψNeg hψNeg.smoothGeneric (ι_N u) z
    change (casselmanShalikaEuler v β)⁻¹ * m_func (unramifiedPrincipalSeries v β u.val z) =
      ((upperUnipotentWhittakerCharacter v (m + 1) u)⁻¹).val *
        ((casselmanShalikaEuler v β)⁻¹ * m_func z)
    rw [hcov]
    ring
  · intro s hconvAB
    have hα_mem : ∀ i : Fin (m + 1), α i ∈ A.eigenvalues := by
      intro i
      rw [← hα_eq]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hβ_mem : ∀ j : Fin (m + 1), β j ∈ B.eigenvalues := by
      intro j
      rw [← hβ_eq]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hconv : ∀ i j : Fin (m + 1),
        ‖(α i : ℂ) * (β j : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 :=
      fun i j => hconvAB (α i) (hα_mem i) (β j) (hβ_mem j)
    obtain ⟨hint_raw, hval_raw⟩ :=
      unramified_spherical_equalRankZeta_eq_inv_eulerDen v hdual α β s hconv
    have hker_scale :
        equalRankZetaKernel v
          (unramifiedPrincipalSeries v α) l₀
          (unramifiedPrincipalSeries v β) m₀
          (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
          (basicVec (Fin (m + 1)) v) s =
        fun q =>
          ((casselmanShalikaEuler v α)⁻¹ * (casselmanShalikaEuler v β)⁻¹) *
            equalRankZetaKernel v
              (unramifiedPrincipalSeries v α) l
              (unramifiedPrincipalSeries v β) m_func
              (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
              (basicVec (Fin (m + 1)) v) s q := by
      funext q
      dsimp only [equalRankZetaKernel, l₀, m₀, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hker_scale]
    refine ⟨hint_raw.const_mul _, ?_⟩
    unfold equalRankZeta
    rw [hker_scale, integral_const_mul]
    change ((casselmanShalikaEuler v α)⁻¹ * (casselmanShalikaEuler v β)⁻¹) *
      equalRankZeta v
        (unramifiedPrincipalSeries v α) l
        (unramifiedPrincipalSeries v β) m_func
        (leftUnipotentQuotientMeasure (m + 1) v)
        (normalizedSphericalVector v α).val (normalizedSphericalVector v β).val
        (basicVec (Fin (m + 1)) v) s = _
    rw [hval_raw, hα_eq, hβ_eq]
    calc ((casselmanShalikaEuler v α)⁻¹ * (casselmanShalikaEuler v β)⁻¹) *
            (casselmanShalikaEuler v α * casselmanShalikaEuler v β *
              ((A.tensor B).eulerDen v s)⁻¹)
        = ((casselmanShalikaEuler v α)⁻¹ * casselmanShalikaEuler v α) *
            ((casselmanShalikaEuler v β)⁻¹ * casselmanShalikaEuler v β) *
            ((A.tensor B).eulerDen v s)⁻¹ := by ring
      _ = ((A.tensor B).eulerDen v s)⁻¹ := by
          rw [inv_mul_cancel₀ hcsα_ne, inv_mul_cancel₀ hcsβ_ne, one_mul, one_mul]

end UnramifiedSphericalEqualRankJPSS

end TruthMines.NonNormalPrimeAutomorphicInduction
