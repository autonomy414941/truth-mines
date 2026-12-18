-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.

# A smooth degree-one del Pezzo surface over `ℚ` with zero accumulating curves

We construct an explicit smooth degree-`1` del Pezzo surface over `ℚ` in `ℙ(1, 1, 2, 3)`:
`X_diag : y² = x³ - 432 (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)`
(`diagG = 0`, `diagH = -432 (X₀⁶ + 31 X₀⁴ X₁² + 31 X₀² X₁⁴ + X₁⁶)`), and prove unconditionally:

1. **Smoothness over `ℚ̄` (`diagonalDP1_smooth`)**: Explicit polynomial Bézout elimination on
   `(∂_u diagH, ∂_v diagH)` shows `(F_u, F_v, F_x)` has no nonzero common root in `(ℚ̄)³`.
2. **Non-trivial `ℚ`-rational points (`diagonalDP1_witness_points`)**: `X_diag(ℚ)` contains at
   least six pairwise `ℙ(1, 1, 2, 3)(ℚ)`-inequivalent explicit integral points
   `[1 : 0 : 12 : 36]`, `[0 : 1 : 12 : 36]`, `[1 : 1 : 48 : 288]`, `[1 : -1 : 48 : 288]`,
   `[2 : 3 : 192 : 684]`, and `[3 : 4 : 489 : 8163]`.
3. **Zero `ℚ`-rational `(-1)`-curves and zero `ℚ`-rational singular fibres
   (`diagonalDP1_offAccumulating`)**: Every fibre `[u : v] ∈ ℙ¹(ℚ)` has positive Weierstrass
   discriminant `27 · 432² (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)² > 0`. Using Fermat's Last Theorem
   for exponent `3` (`Mathlib.NumberTheory.FLT.Three.fermatLastTheoremThree`), the Mordell
   fibres `Y² = X³ - 432` over `[1 : 0]` and `[0 : 1]` force `A₂(1, 0) = A₂(0, 1) = 12`,
   while `Y² = X³ - 27648` over `[1 : ±1]` forces `A₂(1, 1) = A₂(1, -1) = 48`, contradicting
   the quadratic parallelogram identity `A₂(1, 1) + A₂(1, -1) = 2 (A₂(1, 0) + A₂(0, 1))`.
4. **Zero-excluded-subvariety Manin bound (`diagonal_dp1_upper`) and unrestricted integer
   solution count (`card_diagonal_dp1_int_solutions_le`)**:
   - All `ℙ(1, 1, 2, 3)(ℚ)`-distinct rational points of height `≤ B` on `X_diag` satisfy
     `N(B) ≤ C B^{1 + ε}` with **no** excluded subvariety.
   - All ordered integer solutions `(u, v, x, y) ∈ ℤ⁴` with `|u| ≤ B`, `|v| ≤ B`, `|x| ≤ B²`
     to `y² = x³ - 432 (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)` (including `(0, 0, k², ±k³)`, all signs,
     and all `(1, 1, 2, 3)`-weighted multiples) satisfy `# ≤ C B^{1 + ε}` (sharp up to `B^ε`).
-/

import TruthMines.DelPezzoDegreeOne.Balance
import Mathlib.NumberTheory.FLT.Three

open Real Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section

namespace TruthMines.DelPezzoDegreeOne

/-! ## Explicit binary forms and weighted-projective smoothness over `ℚ̄` -/

/-- Quartic coefficient `g(U, V) = 0` of `X_diag`. -/
def diagG : BinaryForm := 0

/-- Sextic coefficient `h(U, V) = -432 (U⁶ + 31 U⁴ V² + 31 U² V⁴ + V⁶)` of `X_diag`. -/
def diagH : BinaryForm :=
  C (-432 : ℤ) *
    ((X 0 : BinaryForm) ^ 6 + C 31 * (X 0) ^ 4 * (X 1) ^ 2 +
      C 31 * (X 0) ^ 2 * (X 1) ^ 4 + (X 1) ^ 6)

lemma diagG_isHomogeneous : diagG.IsHomogeneous 4 :=
  isHomogeneous_zero (Fin 2) ℤ 4

lemma diagH_isHomogeneous : diagH.IsHomogeneous 6 := by
  unfold diagH
  have h0 : (X 0 : BinaryForm).IsHomogeneous 1 := isHomogeneous_X ℤ (0 : Fin 2)
  have h1 : (X 1 : BinaryForm).IsHomogeneous 1 := isHomogeneous_X ℤ (1 : Fin 2)
  have ht1 : ((X 0 : BinaryForm) ^ 6).IsHomogeneous 6 := h0.pow 6
  have ht2 : (C (31 : ℤ) * (X 0 : BinaryForm) ^ 4 * (X 1 : BinaryForm) ^ 2).IsHomogeneous 6 :=
    ((h0.pow 4).C_mul 31).mul (h1.pow 2)
  have ht3 : (C (31 : ℤ) * (X 0 : BinaryForm) ^ 2 * (X 1 : BinaryForm) ^ 4).IsHomogeneous 6 :=
    ((h0.pow 2).C_mul 31).mul (h1.pow 4)
  have ht4 : ((X 1 : BinaryForm) ^ 6).IsHomogeneous 6 := h1.pow 6
  exact ((ht1.add ht2).add ht3 |>.add ht4).C_mul (-432)

lemma onDP1_diag_iff (p : DP1Point) :
    OnDP1 diagG diagH p ↔
      (p 3) ^ 2 = (p 2) ^ 3 -
        432 * ((p 0) ^ 6 + 31 * (p 0) ^ 4 * (p 1) ^ 2 +
          31 * (p 0) ^ 2 * (p 1) ^ 4 + (p 1) ^ 6) := by
  rw [onDP1_iff]
  simp only [diagG, diagH, map_zero, zero_mul, add_zero, map_mul, map_add, map_pow,
    eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

private lemma pderiv0_diagH :
    pderiv 0 diagH =
      C (-432 : ℤ) * (C 6 * (X 0) ^ 5 + C 124 * (X 0) ^ 3 * (X 1) ^ 2 +
        C 62 * (X 0) * (X 1) ^ 4) := by
  unfold diagH
  have hpow0 (n : ℕ) : pderiv (0 : Fin 2) ((X 0 : BinaryForm) ^ (n + 1)) =
      ((n + 1 : ℕ) : BinaryForm) * (X 0) ^ n := by
    induction n with
    | zero => simp [pderiv_X]
    | succ k ih =>
      rw [pow_succ ((X 0 : BinaryForm)) (k + 1), pderiv_mul, ih]
      simp [pderiv_X]; ring
  have hpow1 (n : ℕ) : pderiv (0 : Fin 2) ((X 1 : BinaryForm) ^ n) = 0 := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pderiv_mul, ih]; simp [pderiv_X]
  rw [pderiv_C_mul]
  simp only [map_add, pderiv_mul, pderiv_C,
    hpow0 5, hpow0 3, hpow0 1, hpow1 2, hpow1 4, hpow1 6]
  simp only [map_neg, map_ofNat]
  push_cast
  ring

private lemma pderiv1_diagH :
    pderiv 1 diagH =
      C (-432 : ℤ) * (C 62 * (X 0) ^ 4 * (X 1) + C 124 * (X 0) ^ 2 * (X 1) ^ 3 +
        C 6 * (X 1) ^ 5) := by
  unfold diagH
  have hpow1 (n : ℕ) : pderiv (1 : Fin 2) ((X 1 : BinaryForm) ^ (n + 1)) =
      ((n + 1 : ℕ) : BinaryForm) * (X 1) ^ n := by
    induction n with
    | zero => simp [pderiv_X]
    | succ k ih =>
      rw [pow_succ ((X 1 : BinaryForm)) (k + 1), pderiv_mul, ih]
      simp [pderiv_X]; ring
  have hpow0 (n : ℕ) : pderiv (1 : Fin 2) ((X 0 : BinaryForm) ^ n) = 0 := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pderiv_mul, ih]; simp [pderiv_X]
  rw [pderiv_C_mul]
  simp only [map_add, pderiv_mul, pderiv_C,
    hpow1 5, hpow1 3, hpow1 1, hpow0 2, hpow0 4, hpow0 6]
  simp only [map_neg, map_ofNat]
  push_cast
  ring

/-- `X_diag : y² = x³ - 432 (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)` is smooth in `ℙ(1, 1, 2, 3)` over `ℚ̄`. -/
theorem diagonalDP1_smooth : SmoothDP1 diagG diagH := by
  intro w hw
  have h0 := hw 0
  have h1 := hw 1
  have hx : w 2 = 0 := by
    have h2' := hw 2
    rw [polyValue_pderiv_branchPoly_two] at h2'
    simp only [diagG, TruthMines.Core.NumberTheory.AdelicPlaceCharges.polyValue,
      map_zero, add_zero] at h2'
    have hx2 : (w 2) ^ 2 = 0 := (mul_eq_zero.mp h2').resolve_left (by norm_num)
    exact sq_eq_zero_iff.mp hx2
  have hu_eq : (-864 : AlgebraicClosure ℚ) * (w 0) *
      (3 * (w 0) ^ 4 + 62 * (w 0) ^ 2 * (w 1) ^ 2 + 31 * (w 1) ^ 4) = 0 := by
    rw [polyValue_pderiv_branchPoly_zero, hx, mul_zero, zero_add, pderiv0_diagH] at h0
    unfold TruthMines.Core.NumberTheory.AdelicPlaceCharges.polyValue at h0
    simp only [map_mul, map_add, map_pow, map_C, map_X,
      eval_C, eval_X, Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linear_combination h0
  have hv_eq : (-864 : AlgebraicClosure ℚ) * (w 1) *
      (31 * (w 0) ^ 4 + 62 * (w 0) ^ 2 * (w 1) ^ 2 + 3 * (w 1) ^ 4) = 0 := by
    rw [polyValue_pderiv_branchPoly_one, hx, mul_zero, zero_add, pderiv1_diagH] at h1
    unfold TruthMines.Core.NumberTheory.AdelicPlaceCharges.polyValue at h1
    simp only [map_mul, map_add, map_pow, map_C, map_X,
      eval_C, eval_X, Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linear_combination h1
  -- Exact polynomial Bézout elimination:
  -- `(961 u² + 1395 v²)(3 u⁴ + 62 u² v² + 31 v⁴) + (-93 u² - 1871 v²)(31 u⁴ + 62 u² v² + 3 v⁴) = 37632 v⁶`.
  have huv7 : (-32514048 : AlgebraicClosure ℚ) * (w 0) * (w 1) ^ 7 = 0 := by
    linear_combination
      (w 1) * (961 * (w 0) ^ 2 + 1395 * (w 1) ^ 2) * hu_eq +
        (w 0) * (-93 * (w 0) ^ 2 - 1871 * (w 1) ^ 2) * hv_eq
  have hprod : (w 0) * (w 1) ^ 7 = 0 :=
    (mul_eq_zero.mp (by linear_combination huv7 : (-32514048 : AlgebraicClosure ℚ) * ((w 0) * (w 1) ^ 7) = 0)).resolve_left
      (by norm_num)
  rcases mul_eq_zero.mp hprod with hw0 | hw1_7
  · rw [hw0] at hv_eq
    have hv5 : (w 1) ^ 5 = 0 :=
      (mul_eq_zero.mp (by linear_combination hv_eq : (-2592 : AlgebraicClosure ℚ) * (w 1) ^ 5 = 0)).resolve_left
        (by norm_num)
    have hw1 : w 1 = 0 := by by_contra hne; exact pow_ne_zero 5 hne hv5
    ext j; fin_cases j <;> simp [hw0, hw1, hx]
  · have hw1 : w 1 = 0 := by by_contra hne; exact pow_ne_zero 7 hne hw1_7
    rw [hw1] at hu_eq
    have hu5 : (w 0) ^ 5 = 0 :=
      (mul_eq_zero.mp (by linear_combination hu_eq : (-2592 : AlgebraicClosure ℚ) * (w 0) ^ 5 = 0)).resolve_left
        (by norm_num)
    have hw0 : w 0 = 0 := by by_contra hne; exact pow_ne_zero 5 hne hu5
    ext j; fin_cases j <;> simp [hw0, hw1, hx]

/-! ## Explicit `ℚ`-rational point witnesses on `X_diag` -/

/-- Six pairwise `ℙ(1, 1, 2, 3)(ℚ)`-inequivalent integral points on `X_diag`. -/
def diagSamplePoints : Finset DP1Point :=
  {![1, 0, 12, 36], ![0, 1, 12, 36], ![1, 1, 48, 288],
   ![1, -1, 48, 288], ![2, 3, 192, 684], ![3, 4, 489, 8163]}

lemma diagonalDP1_witness_points :
    #diagSamplePoints = 6 ∧
      WeightedSeparatedDP1 diagSamplePoints ∧
      ∀ p ∈ diagSamplePoints, p ≠ 0 ∧ OnDP1 diagG diagH p := by
  have hcard : #diagSamplePoints = 6 := by
    dsimp [diagSamplePoints]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals
      simp only [mem_insert, mem_singleton, not_or]
      repeat' constructor
      all_goals
        intro h
        first
        | exact absurd (congrFun h 0) (by decide)
        | exact absurd (congrFun h 1) (by decide)
  refine ⟨hcard, ?_, ?_⟩
  · intro p hp q hq ⟨c, _, h0, h1, _, _⟩
    simp only [diagSamplePoints, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | rfl
      | (exfalso
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
           Int.cast_neg, Int.cast_ofNat] at h0 h1
         linarith)
  · intro p hp
    simp only [diagSamplePoints, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨fun h => by have := congrFun h 2; norm_num at this, ?_⟩
      rw [onDP1_diag_iff]
      norm_num

/-! ## Absence of `ℚ`-rational `(-1)`-curves via Fermat's Last Theorem for exponent `3` -/

private lemma mordell_m432_rat {x y : ℚ} (h : y ^ 2 = x ^ 3 - 432) : x = 12 := by
  have hflt : FermatLastTheoremWith ℚ 3 :=
    ((fermatLastTheoremWith_nat_int_rat_tfae 3).out 1 3).mp fermatLastTheoremThree
  have hcube : (36 + y) ^ 3 + (36 - y) ^ 3 = (6 * x) ^ 3 := by
    linear_combination 216 * h
  by_cases ha : 36 + y = 0
  · have hy : y = -36 := by linarith
    rw [hy] at h
    have hfac : (x - 12) * ((x + 6) ^ 2 + 108) = 0 := by linear_combination -h
    have hpos : (x + 6) ^ 2 + 108 ≠ 0 := by nlinarith [sq_nonneg (x + 6)]
    have hx0 : x - 12 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos
    linarith
  · by_cases hb : 36 - y = 0
    · have hy : y = 36 := by linarith
      rw [hy] at h
      have hfac : (x - 12) * ((x + 6) ^ 2 + 108) = 0 := by linear_combination -h
      have hpos : (x + 6) ^ 2 + 108 ≠ 0 := by nlinarith [sq_nonneg (x + 6)]
      have hx0 : x - 12 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos
      linarith
    · by_cases hc : 6 * x = 0
      · have hx0 : x = 0 := by linarith
        rw [hx0] at h
        nlinarith [sq_nonneg y]
      · exact (hflt (36 + y) (36 - y) (6 * x) ha hb hc hcube).elim

private lemma mordell_m27648_rat {x y : ℚ} (h : y ^ 2 = x ^ 3 - 27648) : x = 48 := by
  have h' : (y / 8) ^ 2 = (x / 4) ^ 3 - 432 := by
    linear_combination (1 / 64 : ℚ) * h
  have hx4 : x / 4 = 12 := mordell_m432_rat h'
  linarith

private lemma homogeneous_quad_parallelogram {A₂ : MvPolynomial (Fin 2) ℚ}
    (hA : A₂.IsHomogeneous 2) :
    eval ![1, 1] A₂ + eval ![1, -1] A₂ = 2 * (eval ![1, 0] A₂ + eval ![0, 1] A₂) := by
  have hev (v : Fin 2 → ℚ) :
      eval v A₂ = ∑ m ∈ A₂.support, MvPolynomial.coeff m A₂ * (v 0 ^ m 0 * v 1 ^ m 1) := by
    conv_lhs => arg 2; rw [A₂.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  rw [hev, hev, hev, hev, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 = 2 := by
    have hd := hA.degree_eq_sum_deg_support hm
    rw [sum_subset (subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_two] at hd
    exact hd.symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases (by omega : (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; ring
  · rw [h0, h1]; ring
  · rw [h0, h1]; ring

/-- Every point on `X_diag` automatically lies outside all accumulating curves: `X_diag` has
neither `ℚ`-rational `(-1)`-curves nor `ℚ`-rational singular Weierstrass fibres. -/
theorem diagonalDP1_offAccumulating (p : DP1Point) :
    OffAccumulatingDP1 diagG diagH p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A₂, B₃, hA₂, _, hrel, _, _⟩
    have heval (u v : ℚ) :
        (eval ![u, v] B₃) ^ 2 =
          (eval ![u, v] A₂) ^ 3 -
            432 * (u ^ 6 + 31 * u ^ 4 * v ^ 2 + 31 * u ^ 2 * v ^ 4 + v ^ 6) := by
      have h1 := congrArg (eval ![u, v]) hrel
      simp only [diagG, diagH, map_zero, zero_mul, add_zero, map_add, map_mul, map_pow,
        map_C, map_X, eval_C, eval_X, Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      linarith
    have h10 : eval ![(1 : ℚ), 0] A₂ = 12 :=
      mordell_m432_rat (y := eval ![(1 : ℚ), 0] B₃) (by linear_combination heval 1 0)
    have h01 : eval ![(0 : ℚ), 1] A₂ = 12 :=
      mordell_m432_rat (y := eval ![(0 : ℚ), 1] B₃) (by linear_combination heval 0 1)
    have h11 : eval ![(1 : ℚ), 1] A₂ = 48 :=
      mordell_m27648_rat (y := eval ![(1 : ℚ), 1] B₃) (by linear_combination heval 1 1)
    have h1m1 : eval ![(1 : ℚ), -1] A₂ = 48 :=
      mordell_m27648_rat (y := eval ![(1 : ℚ), -1] B₃) (by linear_combination heval 1 (-1))
    have hpar := homogeneous_quad_parallelogram hA₂
    linarith
  · intro huv
    dsimp [fibreDiscr, diagG, diagH]
    simp only [map_zero, map_mul, map_add, map_pow, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpos : 0 < (p 0) ^ 6 + 31 * (p 0) ^ 4 * (p 1) ^ 2 +
        31 * (p 0) ^ 2 * (p 1) ^ 4 + (p 1) ^ 6 := by
      have h0_4 : 0 ≤ (p 0) ^ 4 := by
        rw [show (p 0) ^ 4 = ((p 0) ^ 2) ^ 2 by ring]; exact sq_nonneg _
      have h1_4 : 0 ≤ (p 1) ^ 4 := by
        rw [show (p 1) ^ 4 = ((p 1) ^ 2) ^ 2 by ring]; exact sq_nonneg _
      have h0_6 : 0 ≤ (p 0) ^ 6 := by
        rw [show (p 0) ^ 6 = ((p 0) ^ 3) ^ 2 by ring]; exact sq_nonneg _
      have h1_6 : 0 ≤ (p 1) ^ 6 := by
        rw [show (p 1) ^ 6 = ((p 1) ^ 3) ^ 2 by ring]; exact sq_nonneg _
      have hmid1 : 0 ≤ 31 * (p 0) ^ 4 * (p 1) ^ 2 :=
        mul_nonneg (mul_nonneg (by decide) h0_4) (sq_nonneg _)
      have hmid2 : 0 ≤ 31 * (p 0) ^ 2 * (p 1) ^ 4 :=
        mul_nonneg (mul_nonneg (by decide) (sq_nonneg _)) h1_4
      rcases huv with hu | hv
      · have : 0 < ((p 0) ^ 3) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 3 hu)
        have : 0 < (p 0) ^ 6 := by rwa [show ((p 0) ^ 3) ^ 2 = (p 0) ^ 6 by ring] at this
        linarith
      · have : 0 < ((p 1) ^ 3) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 3 hv)
        have : 0 < (p 1) ^ 6 := by rwa [show ((p 1) ^ 3) ^ 2 = (p 1) ^ 6 by ring] at this
        linarith
    nlinarith

/-- **Manin's Conjecture (upper exponent, zero excluded subvariety) for
`X_diag : y² = x³ - 432 (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)` in `ℙ(1, 1, 2, 3)`**.

Every finite set `s` of pairwise `ℙ(1, 1, 2, 3)(ℚ)`-inequivalent nonzero integral points on
`X_diag` of anticanonical base height `max(|u|, |v|, |x|^{1/2}) ≤ B` satisfies
`#s ≤ C B^{1 + ε}` unconditionally, with no excluded curve or subvariety. -/
theorem diagonal_dp1_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset DP1Point, WeightedSeparatedDP1 s →
      (∀ p ∈ s, p ≠ 0 ∧ WeightedSmallDP1 B p ∧ OnDP1 diagG diagH p) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC, hmanin⟩ :=
    manin_degree_one_upper diagG_isHomogeneous diagH_isHomogeneous diagonalDP1_smooth hε
  exact ⟨C, hC, fun B hB s hsep hpts => hmanin B hB s hsep fun p hp =>
    ⟨(hpts p hp).1, (hpts p hp).2.1, (hpts p hp).2.2, diagonalDP1_offAccumulating p⟩⟩

/-! ## Unrestricted ordered integer solution count `(u, v, x, y) ∈ ℤ⁴` -/

private lemma int_scale_of_equiv_primitive {p q : DP1Point}
    (heqv : WeightedEquivDP1 p q) (hprim : IsPrimitiveDP1 q) :
    ∃ m : ℤ, m ≠ 0 ∧
      p 0 = m * q 0 ∧ p 1 = m * q 1 ∧ p 2 = m ^ 2 * q 2 ∧ p 3 = m ^ 3 * q 3 := by
  obtain ⟨c, hc_ne, h0, h1, h2, h3⟩ := heqv
  have hden_ne : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
  have hc_eq : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
  have hcop : IsCoprime c.num (c.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr c.reduced
  have hd0 : c.den ∣ (q 0).natAbs := by
    rw [hc_eq] at h0
    have hZ : (p 0) * (c.den : ℤ) = c.num * (q 0) := by
      exact_mod_cast (show (p 0 : ℚ) * c.den = c.num * q 0 by
        rw [h0]; field_simp [hden_ne])
    have hdZ : (c.den : ℤ) ∣ q 0 := hcop.symm.dvd_of_dvd_mul_left ⟨p 0, by linarith⟩
    exact Int.natCast_dvd.mp hdZ
  have hd1 : c.den ∣ (q 1).natAbs := by
    rw [hc_eq] at h1
    have hZ : (p 1) * (c.den : ℤ) = c.num * (q 1) := by
      exact_mod_cast (show (p 1 : ℚ) * c.den = c.num * q 1 by
        rw [h1]; field_simp [hden_ne])
    have hdZ : (c.den : ℤ) ∣ q 1 := hcop.symm.dvd_of_dvd_mul_left ⟨p 1, by linarith⟩
    exact Int.natCast_dvd.mp hdZ
  have hd2 : c.den ∣ (q 2).natAbs := by
    rw [hc_eq, div_pow] at h2
    have hZ : (p 2) * (c.den : ℤ) ^ 2 = c.num ^ 2 * (q 2) := by
      exact_mod_cast (show (p 2 : ℚ) * (c.den : ℚ) ^ 2 = (c.num : ℚ) ^ 2 * q 2 by
        rw [h2]; field_simp [hden_ne])
    have hdZ2 : (c.den : ℤ) ^ 2 ∣ q 2 :=
      (hcop.pow (m := 2) (n := 2)).symm.dvd_of_dvd_mul_left ⟨p 2, by linarith⟩
    have hdZ : (c.den : ℤ) ∣ q 2 := dvd_trans ⟨c.den, by ring⟩ hdZ2
    exact Int.natCast_dvd.mp hdZ
  have hden1 : c.den = 1 :=
    Nat.dvd_one.mp (hprim ▸ Nat.dvd_gcd (Nat.dvd_gcd hd0 hd1) hd2)
  have hc_int : c = (c.num : ℚ) := by
    conv_lhs => rw [hc_eq]
    rw [hden1, Nat.cast_one, div_one]
  refine ⟨c.num, fun h0n => hc_ne (by rw [hc_int, h0n, Int.cast_zero]), ?_, ?_, ?_, ?_⟩
  · rw [hc_int] at h0; exact_mod_cast h0
  · rw [hc_int] at h1; exact_mod_cast h1
  · rw [hc_int] at h2; exact_mod_cast h2
  · rw [hc_int] at h3; exact_mod_cast h3

private lemma card_uv_zero_int_solutions_le {B : ℕ} {s : Finset DP1Point}
    (hs : ∀ p ∈ s, p 0 = 0 ∧ p 1 = 0 ∧ OnDP1 diagG diagH p ∧ WeightedSmallDP1 B p) :
    #s ≤ 2 * B + 1 := by
  let box : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hbox_card : #box = 2 * B + 1 := by
    dsimp [box]; rw [Int.card_Icc]; omega
  rw [← hbox_card]
  refine card_le_card_of_injOn
    (fun p : DP1Point => if p 2 = 0 then (0 : ℤ) else p 3 / p 2) ?_ ?_
  · intro p hp
    obtain ⟨hp0, hp1, hon, hsm⟩ := hs p hp
    have hyx : (p 3) ^ 2 = (p 2) ^ 3 := by
      have h1 := (onDP1_diag_iff p).mp hon
      rw [hp0, hp1] at h1; linarith
    dsimp only
    by_cases hx0 : p 2 = 0
    · simp [hx0, box]
    · simp only [hx0, ↓reduceIte]
      have hxQ : (p 2 : ℚ) ≠ 0 := by exact_mod_cast hx0
      let r : ℚ := (p 3 : ℚ) / (p 2 : ℚ)
      have hr_sq : r ^ 2 = (p 2 : ℚ) := by
        dsimp [r]; rw [div_pow, show (p 3 : ℚ) ^ 2 = (p 2 : ℚ) ^ 3 by exact_mod_cast hyx]
        field_simp [hxQ]
      have hr_den1 : r.den = 1 := by
        have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr r.reduced
        have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
        have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        rw [hr_eq, div_pow] at hr_sq
        have hZ : (p 2) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by
          exact_mod_cast (show (p 2 : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 by
            rw [← hr_sq]; field_simp [hdenQ])
        have hdZ : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 * 1 := ⟨p 2, by linarith⟩
        have hd1 : (r.den : ℤ) ^ 2 ∣ 1 := (hcop.pow (m := 2) (n := 2)).symm.dvd_of_dvd_mul_left hdZ
        have hnat1 : r.den ^ 2 ∣ 1 := Int.natCast_dvd_natCast.mp (by push_cast; exact hd1)
        exact Nat.eq_one_of_dvd_one (dvd_trans ⟨r.den, by ring⟩ hnat1)
      have hr_int : r = (r.num : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den r]
        rw [hr_den1, Nat.cast_one, div_one]
      have hy_mul : p 3 = r.num * p 2 := by
        have hQ : (p 3 : ℚ) = (r.num : ℚ) * (p 2 : ℚ) := by
          dsimp [r] at hr_int; rw [← hr_int]; field_simp [hxQ]
        exact_mod_cast hQ
      have hdiv_eq : p 3 / p 2 = r.num := by
        rw [hy_mul, Int.mul_ediv_cancel _ hx0]
      have hx_k2 : p 2 = r.num ^ 2 := by
        rw [hr_int] at hr_sq; exact_mod_cast hr_sq.symm
      have hk_le : r.num.natAbs ≤ B := by
        have h1 : r.num.natAbs ^ 2 ≤ B ^ 2 := by
          rw [← Int.natAbs_pow, ← hx_k2]; exact hsm.2.2
        exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
      have hk_abs : |r.num| ≤ (B : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hk_le
      rw [hdiv_eq]
      exact Finset.mem_Icc.mpr (abs_le.mp hk_abs)
  · intro p₁ h₁ p₂ h₂ heq
    obtain ⟨h10, h11, hon1, _⟩ := hs p₁ h₁
    obtain ⟨h20, h21, hon2, _⟩ := hs p₂ h₂
    have reconstruct : ∀ p : DP1Point, p 0 = 0 → p 1 = 0 → OnDP1 diagG diagH p →
        let k : ℤ := if p 2 = 0 then 0 else p 3 / p 2
        p 2 = k ^ 2 ∧ p 3 = k ^ 3 := by
      intro p hp0 hp1 hon
      have hyx : (p 3) ^ 2 = (p 2) ^ 3 := by
        have h1 := (onDP1_diag_iff p).mp hon
        rw [hp0, hp1] at h1; linarith
      by_cases hx0 : p 2 = 0
      · have hy0 : p 3 = 0 := sq_eq_zero_iff.mp (by rw [hyx, hx0]; ring)
        simp [hx0, hy0]
      · simp only [hx0, ↓reduceIte]
        have hxQ : (p 2 : ℚ) ≠ 0 := by exact_mod_cast hx0
        let r : ℚ := (p 3 : ℚ) / (p 2 : ℚ)
        have hr_sq : r ^ 2 = (p 2 : ℚ) := by
          dsimp [r]; rw [div_pow, show (p 3 : ℚ) ^ 2 = (p 2 : ℚ) ^ 3 by exact_mod_cast hyx]
          field_simp [hxQ]
        have hr_den1 : r.den = 1 := by
          have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr r.reduced
          have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
          have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
          rw [hr_eq, div_pow] at hr_sq
          have hZ : (p 2) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by
            exact_mod_cast (show (p 2 : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 by
              rw [← hr_sq]; field_simp [hdenQ])
          have hdZ : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 * 1 := ⟨p 2, by linarith⟩
          have hd1 : (r.den : ℤ) ^ 2 ∣ 1 := (hcop.pow (m := 2) (n := 2)).symm.dvd_of_dvd_mul_left hdZ
          have hnat1 : r.den ^ 2 ∣ 1 := Int.natCast_dvd_natCast.mp (by push_cast; exact hd1)
          exact Nat.eq_one_of_dvd_one (dvd_trans ⟨r.den, by ring⟩ hnat1)
        have hr_int : r = (r.num : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den r]
          rw [hr_den1, Nat.cast_one, div_one]
        have hy_mul : p 3 = r.num * p 2 := by
          have hQ : (p 3 : ℚ) = (r.num : ℚ) * (p 2 : ℚ) := by
            dsimp [r] at hr_int; rw [← hr_int]; field_simp [hxQ]
          exact_mod_cast hQ
        have hdiv_eq : p 3 / p 2 = r.num := by rw [hy_mul, Int.mul_ediv_cancel _ hx0]
        have hx_k2 : p 2 = r.num ^ 2 := by rw [hr_int] at hr_sq; exact_mod_cast hr_sq.symm
        rw [hdiv_eq, hx_k2, hy_mul, hx_k2]
        exact ⟨rfl, by ring⟩
    obtain ⟨hx1, hy1⟩ := reconstruct p₁ h10 h11 hon1
    obtain ⟨hx2, hy2⟩ := reconstruct p₂ h20 h21 hon2
    dsimp only at heq hx1 hy1 hx2 hy2
    ext i; fin_cases i
    · exact h10.trans h20.symm
    · exact h11.trans h21.symm
    · change p₁ 2 = p₂ 2; rw [hx1, hx2, heq]
    · change p₁ 3 = p₂ 3; rw [hy1, hy2, heq]

/-- **Optimal upper exponent `1 + ε` for all unrestricted ordered integer solutions
`(u, v, x, y) ∈ ℤ⁴` to `y² = x³ - 432 (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)`**.

Counts every ordered integer quadruple `(u, v, x, y)` (`p 0 = u, p 1 = v, p 2 = x, p 3 = y`)
satisfying `|u| ≤ B`, `|v| ≤ B`, `|x| ≤ B²`, and `y² = x³ - 432 (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)`,
including `(0, 0, k², ±k³)` (`|k| ≤ B`), all sign orientations, and arbitrary `(1, 1, 2, 3)`-weighted
common integer factors `(m u, m v, m² x, m³ y)`. Since `(0, 0, k², k³)` (`1 ≤ k ≤ B`) already
contributes `≥ B` integer solutions, the exponent `1 + ε` is sharp up to `B^ε`. -/
theorem card_diagonal_dp1_int_solutions_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset DP1Point,
      (∀ p ∈ s, OnDP1 diagG diagH p ∧ WeightedSmallDP1 B p) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  obtain ⟨A, hA, hupper⟩ := diagonal_dp1_upper hε
  let f (d : ℕ) : ℝ := ((d : ℝ) ^ (1 + ε))⁻¹
  have hf : Summable f := summable_nat_rpow_inv.mpr (by linarith)
  have hfn (d : ℕ) : 0 ≤ f d := by unfold f; positivity
  have htsum_pos : 0 < ∑' d, f d :=
    lt_of_lt_of_le (by simp [f] : (0 : ℝ) < f 1) (hf.le_tsum 1 fun i _ => hfn i)
  let C_tot : ℝ := 3 + 2 * A * (2 : ℝ) ^ (1 + ε) * (∑' d, f d)
  have hC_pos : 0 < C_tot := by
    dsimp [C_tot]
    have : 0 < 2 * A * (2 : ℝ) ^ (1 + ε) * (∑' d, f d) := by positivity
    linarith
  refine ⟨C_tot, hC_pos, fun B hB s hs => ?_⟩
  let s_00 := s.filter fun p => p 0 = 0 ∧ p 1 = 0
  let s_uv := s.filter fun p => ¬(p 0 = 0 ∧ p 1 = 0)
  have hsplit : #s = #s_00 + #s_uv := (s.card_filter_add_card_filter_not _).symm
  have hb_00 : (#s_00 : ℝ) ≤ 3 * (B : ℝ) ^ (1 + ε) := by
    have hc : #s_00 ≤ 2 * B + 1 := card_uv_zero_int_solutions_le fun p hp => by
      obtain ⟨hps, h0, h1⟩ := mem_filter.mp hp
      exact ⟨h0, h1, (hs p hps).1, (hs p hps).2⟩
    have hle3 : 2 * B + 1 ≤ 3 * B := by omega
    have hBR : (B : ℝ) ≤ (B : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (B : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB) (by linarith)
    have hcR : (#s_00 : ℝ) ≤ 3 * (B : ℝ) := by exact_mod_cast (hc.trans hle3)
    linarith
  -- Every `p ∈ s_uv` has unique integer scale `m_of p ∈ ℤ \ {0}` with `1 ≤ |m_of p| ≤ B`
  -- relative to its canonical primitive representative `normalizeDP1 p`.
  have hm_ex (p : DP1Point) (hp : p ∈ s_uv) :
      ∃ m : ℤ, m ≠ 0 ∧ 1 ≤ m.natAbs ∧ m.natAbs ≤ B ∧
        WeightedSmallDP1 (2 * (B / m.natAbs)) (normalizeDP1 p) ∧
        p = ![m * normalizeDP1 p 0, m * normalizeDP1 p 1,
          m ^ 2 * normalizeDP1 p 2, m ^ 3 * normalizeDP1 p 3] := by
    obtain ⟨hps, hnot00⟩ := mem_filter.mp hp
    obtain ⟨hon, hsm⟩ := hs p hps
    have hp_ne : p ≠ 0 := fun h0 => hnot00 ⟨congrFun h0 0, congrFun h0 1⟩
    obtain ⟨heqv, hq_on, _, _, hq_prim, _, _, _⟩ :=
      normalizeDP1_spec diagG_isHomogeneous diagH_isHomogeneous hp_ne hon
    obtain ⟨m, hm_ne, h0, h1, h2, h3⟩ := int_scale_of_equiv_primitive heqv.symm hq_prim
    let d := m.natAbs
    have hd_pos : 1 ≤ d := Int.natAbs_pos.mpr hm_ne
    have hd_le_B : d ≤ B := by
      by_cases hq0 : normalizeDP1 p 0 ≠ 0
      · have hq0_pos : 1 ≤ (normalizeDP1 p 0).natAbs := Int.natAbs_pos.mpr hq0
        have : d * 1 ≤ (p 0).natAbs := by
          rw [h0, Int.natAbs_mul]; exact Nat.mul_le_mul_left d hq0_pos
        exact (by omega : d ≤ (p 0).natAbs).trans hsm.1
      · push Not at hq0
        have hq1 : normalizeDP1 p 1 ≠ 0 := fun hq1 => hnot00 ⟨by rw [h0, hq0, mul_zero],
          by rw [h1, hq1, mul_zero]⟩
        have hq1_pos : 1 ≤ (normalizeDP1 p 1).natAbs := Int.natAbs_pos.mpr hq1
        have : d * 1 ≤ (p 1).natAbs := by
          rw [h1, Int.natAbs_mul]; exact Nat.mul_le_mul_left d hq1_pos
        exact (by omega : d ≤ (p 1).natAbs).trans hsm.2.1
    have hBd_pos : 1 ≤ B / d := Nat.div_pos hd_le_B hd_pos
    have hq0_le : (normalizeDP1 p 0).natAbs ≤ 2 * (B / d) := by
      have : (normalizeDP1 p 0).natAbs * d ≤ B := by
        rw [mul_comm, ← Int.natAbs_mul, ← h0]; exact hsm.1
      exact ((Nat.le_div_iff_mul_le hd_pos).mpr this).trans (by omega)
    have hq1_le : (normalizeDP1 p 1).natAbs ≤ 2 * (B / d) := by
      have : (normalizeDP1 p 1).natAbs * d ≤ B := by
        rw [mul_comm, ← Int.natAbs_mul, ← h1]; exact hsm.2.1
      exact ((Nat.le_div_iff_mul_le hd_pos).mpr this).trans (by omega)
    have hq2_le : (normalizeDP1 p 2).natAbs ≤ (2 * (B / d)) ^ 2 := by
      have hp2_le : (normalizeDP1 p 2).natAbs * d ^ 2 ≤ B ^ 2 := by
        rw [mul_comm, ← Int.natAbs_pow, ← Int.natAbs_mul, ← h2]; exact hsm.2.2
      have hB_lt : B < (B / d + 1) * d := by
        have := Nat.div_add_mod B d
        have := Nat.mod_lt B hd_pos
        nlinarith
      have hsq_lt : (normalizeDP1 p 2).natAbs * d ^ 2 < (B / d + 1) ^ 2 * d ^ 2 :=
        hp2_le.trans_lt ((Nat.pow_lt_pow_left hB_lt (by decide : 2 ≠ 0)).trans_eq (by ring))
      have hlt_bd : (normalizeDP1 p 2).natAbs < (B / d + 1) ^ 2 :=
        Nat.lt_of_mul_lt_mul_right hsq_lt
      exact hlt_bd.le.trans (Nat.pow_le_pow_left (by omega) 2)
    refine ⟨m, hm_ne, hd_pos, hd_le_B, ⟨hq0_le, hq1_le, hq2_le⟩, ?_⟩
    ext i; fin_cases i <;> assumption
  let m_of (p : DP1Point) : ℤ := if hp : p ∈ s_uv then (hm_ex p hp).choose else 1
  have hm_spec (p : DP1Point) (hp : p ∈ s_uv) :
      m_of p ≠ 0 ∧ 1 ≤ (m_of p).natAbs ∧ (m_of p).natAbs ≤ B ∧
        WeightedSmallDP1 (2 * (B / (m_of p).natAbs)) (normalizeDP1 p) ∧
        p = ![m_of p * normalizeDP1 p 0, m_of p * normalizeDP1 p 1,
          (m_of p) ^ 2 * normalizeDP1 p 2, (m_of p) ^ 3 * normalizeDP1 p 3] := by
    simp only [m_of, hp, ↓reduceDIte]
    exact (hm_ex p hp).choose_spec
  -- Canonical outputs of `normalizeDP1` on `s_uv` are pairwise `ℙ(1, 1, 2, 3)`-separated!
  have hnorm_sep (t : Finset DP1Point) (ht : t ⊆ s_uv) :
      WeightedSeparatedDP1 (t.image normalizeDP1) := by
    intro q₁ hq₁ q₂ hq₂ heqv
    obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hq₂
    have hp₁_uv := ht hp₁
    have hp₂_uv := ht hp₂
    obtain ⟨hps₁, hnot₁⟩ := mem_filter.mp hp₁_uv
    obtain ⟨hps₂, hnot₂⟩ := mem_filter.mp hp₂_uv
    have hnz₁ : p₁ ≠ 0 := fun h0 => hnot₁ ⟨congrFun h0 0, congrFun h0 1⟩
    have hnz₂ : p₂ ≠ 0 := fun h0 => hnot₂ ⟨congrFun h0 0, congrFun h0 1⟩
    obtain ⟨_, _, _, _, hprim₁, _, hv₁, hu₁⟩ :=
      normalizeDP1_spec diagG_isHomogeneous diagH_isHomogeneous hnz₁ (hs p₁ hps₁).1
    obtain ⟨_, _, _, _, hprim₂, _, hv₂, hu₂⟩ :=
      normalizeDP1_spec diagG_isHomogeneous diagH_isHomogeneous hnz₂ (hs p₂ hps₂).1
    have heqv' : WeightedEquivDP1 (normalizeDP1 p₁) (normalizeDP1 p₂) := heqv
    obtain ⟨c₁, hc₁_ne, a0, a1, a2, a3⟩ := int_scale_of_equiv_primitive heqv' hprim₂
    obtain ⟨c₂, _, b0, b1, _, _⟩ := int_scale_of_equiv_primitive heqv'.symm hprim₁
    have hq₂_not00 : ¬(normalizeDP1 p₂ 0 = 0 ∧ normalizeDP1 p₂ 1 = 0) := by
      rintro ⟨z0, z1⟩
      have hrec := (hm_spec p₂ hp₂_uv).2.2.2.2
      exact hnot₂ ⟨by rw [congrFun hrec 0]; simp [z0], by rw [congrFun hrec 1]; simp [z1]⟩
    have hc_prod : c₁ * c₂ = 1 := by
      by_cases hz1 : normalizeDP1 p₂ 1 ≠ 0
      · apply mul_right_cancel₀ hz1
        calc (c₁ * c₂) * normalizeDP1 p₂ 1 = c₂ * (c₁ * normalizeDP1 p₂ 1) := by ring
          _ = normalizeDP1 p₂ 1 := by rw [← a1, ← b1]
          _ = 1 * normalizeDP1 p₂ 1 := (one_mul _).symm
      · push Not at hz1
        have hz0 : normalizeDP1 p₂ 0 ≠ 0 := fun hz0 => hq₂_not00 ⟨hz0, hz1⟩
        apply mul_right_cancel₀ hz0
        calc (c₁ * c₂) * normalizeDP1 p₂ 0 = c₂ * (c₁ * normalizeDP1 p₂ 0) := by ring
          _ = normalizeDP1 p₂ 0 := by rw [← a0, ← b0]
          _ = 1 * normalizeDP1 p₂ 0 := (one_mul _).symm
    have hc₁_pos : 0 < c₁ := by
      by_cases hz1 : normalizeDP1 p₂ 1 ≠ 0
      · have hpos₂ : 0 < normalizeDP1 p₂ 1 := hv₂ hz1
        have hpos₁ : 0 < normalizeDP1 p₁ 1 := hv₁ (by rw [a1]; exact mul_ne_zero hc₁_ne hz1)
        rw [a1] at hpos₁
        exact pos_of_mul_pos_left hpos₁ hpos₂.le
      · push Not at hz1
        have hz0 : normalizeDP1 p₂ 0 ≠ 0 := fun hz0 => hq₂_not00 ⟨hz0, hz1⟩
        have hpos₂ : 0 < normalizeDP1 p₂ 0 := hu₂ hz1 hz0
        have h1_0 : normalizeDP1 p₁ 1 = 0 := by rw [a1, hz1, mul_zero]
        have hpos₁ : 0 < normalizeDP1 p₁ 0 := hu₁ h1_0 (by rw [a0]; exact mul_ne_zero hc₁_ne hz0)
        rw [a0] at hpos₁
        exact pos_of_mul_pos_left hpos₁ hpos₂.le
    have hc₁_eq1 : c₁ = 1 := by
      have habs1 : c₁.natAbs = 1 :=
        Nat.dvd_one.mp ⟨c₂.natAbs, by rw [← Int.natAbs_mul, hc_prod]; rfl⟩
      omega
    ext i; fin_cases i <;> simp [a0, a1, a2, a3, hc₁_eq1]
  -- Bound each fixed-`m` fiber (`m = +d` and `m = -d`) for `d ∈ Icc 1 B`.
  have hfiber_m (m : ℤ) (hd_mem : m.natAbs ∈ Finset.Icc 1 B) :
      let t_m := s_uv.filter fun p => m_of p = m
      (#t_m : ℝ) ≤ A * (2 : ℝ) ^ (1 + ε) * (B : ℝ) ^ (1 + ε) * f m.natAbs := by
    intro t_m
    obtain ⟨hd1, hdB⟩ := Finset.mem_Icc.mp hd_mem
    have hinj_m : Set.InjOn normalizeDP1 (t_m : Set DP1Point) := by
      intro p₁ h₁ p₂ h₂ hnorm_eq
      obtain ⟨hp₁, hm₁⟩ := mem_filter.mp h₁
      obtain ⟨hp₂, hm₂⟩ := mem_filter.mp h₂
      have hr₁ := (hm_spec p₁ hp₁).2.2.2.2
      have hr₂ := (hm_spec p₂ hp₂).2.2.2.2
      rw [hm₁] at hr₁
      rw [hm₂, ← hnorm_eq] at hr₂
      exact hr₁.trans hr₂.symm
    rw [← card_image_of_injOn hinj_m]
    have hBd_pos : 0 < 2 * (B / m.natAbs) := by
      have := Nat.div_pos hdB hd1; omega
    have hsep_tm := hnorm_sep t_m (filter_subset _ _)
    have hbound := hupper (2 * (B / m.natAbs)) hBd_pos (t_m.image normalizeDP1) hsep_tm fun q hq => by
      obtain ⟨p, hp_tm, rfl⟩ := mem_image.mp hq
      obtain ⟨hp_uv, rfl⟩ := mem_filter.mp hp_tm
      obtain ⟨hps, hnot⟩ := mem_filter.mp hp_uv
      have hnz : p ≠ 0 := fun h0 => hnot ⟨congrFun h0 0, congrFun h0 1⟩
      obtain ⟨_, hq_on, _, _, _, hq_nz, _, _⟩ :=
        normalizeDP1_spec diagG_isHomogeneous diagH_isHomogeneous hnz (hs p hps).1
      exact ⟨hq_nz, (hm_spec p hp_uv).2.2.2.1, hq_on⟩
    refine hbound.trans ?_
    dsimp only [f]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    have hdiv_le : ((B / m.natAbs : ℕ) : ℝ) ^ (1 + ε) ≤
        (B : ℝ) ^ (1 + ε) * (((m.natAbs : ℝ) ^ (1 + ε))⁻¹) := by
      rw [← div_eq_mul_inv, ← Real.div_rpow (Nat.cast_nonneg B) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le (by positivity)
    calc A * ((2 : ℝ) ^ (1 + ε) * ((B / m.natAbs : ℕ) : ℝ) ^ (1 + ε))
        ≤ A * ((2 : ℝ) ^ (1 + ε) * ((B : ℝ) ^ (1 + ε) * (((m.natAbs : ℝ) ^ (1 + ε))⁻¹))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hA.le
      _ = A * (2 : ℝ) ^ (1 + ε) * (B : ℝ) ^ (1 + ε) * (((m.natAbs : ℝ) ^ (1 + ε))⁻¹) := by ring
  have hmaps : Set.MapsTo (fun p => (m_of p).natAbs) (s_uv : Set DP1Point) (Finset.Icc 1 B) :=
    fun p hp => Finset.mem_Icc.mpr ⟨(hm_spec p hp).2.1, (hm_spec p hp).2.2.1⟩
  have hb_uv : (#s_uv : ℝ) ≤ (2 * A * (2 : ℝ) ^ (1 + ε) * (∑' d, f d)) * (B : ℝ) ^ (1 + ε) := by
    rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    have hsum_d : ∀ d ∈ Finset.Icc 1 B,
        (#(s_uv.filter fun p => (m_of p).natAbs = d) : ℝ) ≤
          (2 * A * (2 : ℝ) ^ (1 + ε) * (B : ℝ) ^ (1 + ε)) * f d := by
      intro d hd
      have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      let t_pos := s_uv.filter fun p => m_of p = (d : ℤ)
      let t_neg := s_uv.filter fun p => m_of p = -(d : ℤ)
      have hsub : (s_uv.filter fun p => (m_of p).natAbs = d) ⊆ t_pos ∪ t_neg := by
        intro p hp
        obtain ⟨hp_uv, habs⟩ := mem_filter.mp hp
        rcases Int.natAbs_eq (m_of p) with hm_eq | hm_eq
        · exact mem_union_left _ (mem_filter.mpr ⟨hp_uv, by rw [hm_eq, habs]⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hp_uv, by rw [hm_eq, habs]⟩)
      have hcard2 : (#(s_uv.filter fun p => (m_of p).natAbs = d) : ℝ) ≤
          (#t_pos : ℝ) + (#t_neg : ℝ) := by
        exact_mod_cast ((card_le_card hsub).trans (card_union_le _ _))
      have hp_b := hfiber_m (d : ℤ) (by simpa using hd)
      have hn_b := hfiber_m (-(d : ℤ)) (by simpa using hd)
      simp only [Int.natAbs_neg, Int.natAbs_natCast] at hp_b hn_b
      dsimp only [t_pos, t_neg] at hcard2
      linarith
    calc ∑ d ∈ Finset.Icc 1 B, (#(s_uv.filter fun p => (m_of p).natAbs = d) : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 B, (2 * A * (2 : ℝ) ^ (1 + ε) * (B : ℝ) ^ (1 + ε)) * f d :=
          sum_le_sum hsum_d
      _ = (2 * A * (2 : ℝ) ^ (1 + ε) * (B : ℝ) ^ (1 + ε)) * ∑ d ∈ Finset.Icc 1 B, f d :=
          (mul_sum _ _ _).symm
      _ ≤ (2 * A * (2 : ℝ) ^ (1 + ε) * (B : ℝ) ^ (1 + ε)) * (∑' d, f d) :=
          mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun d _ => hfn d) (by positivity)
      _ = (2 * A * (2 : ℝ) ^ (1 + ε) * (∑' d, f d)) * (B : ℝ) ^ (1 + ε) := by ring
  rw [hsplit, Nat.cast_add]
  dsimp [C_tot]
  linarith

end TruthMines.DelPezzoDegreeOne

end
