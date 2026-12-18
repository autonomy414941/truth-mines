-- SPDX-License-Identifier: Apache-2.0
/-
Copyright 2026 Truth Mines Contributors.

# Non-vacuity witness for `manin_degree_one_upper`

We construct an explicit smooth degree-`1` del Pezzo surface over `ℚ` in `ℙ(1, 1, 2, 3)`:
`X_diag : y² = x³ - 432 (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)`
(`diagG = 0`, `diagH = -432 (X₀⁶ + 31 X₀⁴ X₁² + 31 X₀² X₁⁴ + X₁⁶)`), and prove `diagonalDP1_nonvacuous`
certifying that all hypotheses and point predicates of `manin_degree_one_upper` are jointly
satisfiable and non-vacuous:

1. **Smoothness over `ℚ̄` (`diagonalDP1_smooth`)**: Explicit polynomial Bézout elimination on
   `(∂_u diagH, ∂_v diagH)` shows `(F_u, F_v, F_x)` has no nonzero common root in `(ℚ̄)³`.
2. **Zero accumulating curves (`diagonalDP1_offAccumulating`)**: Every fibre `[u : v] ∈ ℙ¹(ℚ)` has
   positive Weierstrass discriminant `27 · 432² (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶)² > 0`, and Fermat's
   Last Theorem for exponent `3` (`Mathlib.NumberTheory.FLT.Three.fermatLastTheoremThree`) on the
   Mordell fibres `Y² = X³ - 432` over `[1 : 0], [0 : 1]` and `Y² = X³ - 27648` over `[1 : ±1]`
   contradicts the quadratic parallelogram identity
   `A₂(1, 1) + A₂(1, -1) = 2 (A₂(1, 0) + A₂(0, 1))`, ruling out `ℚ`-rational `(-1)`-curves.
3. **Explicit separated rational point witnesses & specialization (`diagonalDP1_nonvacuous`)**:
   Exhibits pairwise `ℙ(1, 1, 2, 3)(ℚ)`-inequivalent nonzero integral points `[2 : 3 : 192 : 684]`
   and `[3 : 4 : 489 : 8163]` satisfying `WeightedSmallDP1 23`, `OnDP1`, and `OffAccumulatingDP1`,
   and instantiates `manin_degree_one_upper` on `X_diag` with no excluded subvariety.
-/

import TruthMines.DelPezzoDegreeOne.Balance
import Mathlib.NumberTheory.FLT.Three

open Real Finset MvPolynomial
open scoped Classical BigOperators
noncomputable section

namespace TruthMines.DelPezzoDegreeOne

/-- Quartic coefficient `g(U, V) = 0` of `X_diag`. -/
def diagG : BinaryForm := 0

/-- Sextic coefficient `h(U, V) = -432 (U⁶ + 31 U⁴ V² + 31 U² V⁴ + V⁶)` of `X_diag`. -/
def diagH : BinaryForm :=
  C (-432 : ℤ) *
    ((X 0 : BinaryForm) ^ 6 + C 31 * (X 0) ^ 4 * (X 1) ^ 2 +
      C 31 * (X 0) ^ 2 * (X 1) ^ 4 + (X 1) ^ 6)

private lemma diagG_isHomogeneous : diagG.IsHomogeneous 4 :=
  isHomogeneous_zero (Fin 2) ℤ 4

private lemma diagH_isHomogeneous : diagH.IsHomogeneous 6 := by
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

private lemma onDP1_diag_iff (p : DP1Point) :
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

/-- Every point on `X_diag` lies outside all accumulating curves: `X_diag` has neither `ℚ`-rational
`(-1)`-curves nor `ℚ`-rational singular Weierstrass fibres. -/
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

/-- Non-vacuity and specialization witness for `manin_degree_one_upper` on
`X_diag : y² = x³ - 432 (u⁶ + 31 u⁴ v² + 31 u² v⁴ + v⁶) ⊂ ℙ(1, 1, 2, 3)`:
all surface hypotheses hold (`IsHomogeneous 4`, `IsHomogeneous 6`, `SmoothDP1`), the surface
contains pairwise `ℙ(1, 1, 2, 3)(ℚ)`-inequivalent nonzero integral rational points
(`![2, 3, 192, 684]` and `![3, 4, 489, 8163]`) satisfying `WeightedSmallDP1 23`, `OnDP1`, and
`OffAccumulatingDP1`, and `manin_degree_one_upper` applies across all rational points of `X_diag`
with no excluded curve or subvariety. -/
theorem diagonalDP1_nonvacuous :
    diagG.IsHomogeneous 4 ∧
    diagH.IsHomogeneous 6 ∧
    SmoothDP1 diagG diagH ∧
    (∃ s : Finset DP1Point, 2 ≤ #s ∧ WeightedSeparatedDP1 s ∧
      ∀ p ∈ s, p ≠ 0 ∧ WeightedSmallDP1 23 p ∧
        OnDP1 diagG diagH p ∧ OffAccumulatingDP1 diagG diagH p) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ B : ℕ, 0 < B → ∀ s : Finset DP1Point, WeightedSeparatedDP1 s →
        (∀ p ∈ s, p ≠ 0 ∧ WeightedSmallDP1 B p ∧ OnDP1 diagG diagH p) →
          (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)) := by
  refine ⟨diagG_isHomogeneous, diagH_isHomogeneous, diagonalDP1_smooth, ?_, ?_⟩
  · let p₁ : DP1Point := ![2, 3, 192, 684]
    let p₂ : DP1Point := ![3, 4, 489, 8163]
    have hne12 : p₁ ≠ p₂ := fun h => absurd (congrFun h 0) (by decide)
    refine ⟨{p₁, p₂}, ?_, ?_, ?_⟩
    · rw [card_pair hne12]
    · intro q₁ hq₁ q₂ hq₂ ⟨c, _, h0, h1, _, _⟩
      simp only [mem_insert, mem_singleton] at hq₁ hq₂
      rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
      · rfl
      · exfalso
        simp only [p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat] at h0 h1
        linarith
      · exfalso
        simp only [p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat] at h0 h1
        linarith
      · rfl
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · refine ⟨fun h => absurd (congrFun h 0) (by decide), ⟨by decide, by decide, by decide⟩,
          ?_, diagonalDP1_offAccumulating p₁⟩
        rw [onDP1_diag_iff]; norm_num [p₁]
      · refine ⟨fun h => absurd (congrFun h 0) (by decide), ⟨by decide, by decide, by decide⟩,
          ?_, diagonalDP1_offAccumulating p₂⟩
        rw [onDP1_diag_iff]; norm_num [p₂]
  · intro ε hε
    obtain ⟨C, hC, hmanin⟩ :=
      manin_degree_one_upper diagG_isHomogeneous diagH_isHomogeneous diagonalDP1_smooth hε
    exact ⟨C, hC, fun B hB s hsep hpts => hmanin B hB s hsep fun p hp =>
      ⟨(hpts p hp).1, (hpts p hp).2.1, (hpts p hp).2.2, diagonalDP1_offAccumulating p⟩⟩

end TruthMines.DelPezzoDegreeOne

end
