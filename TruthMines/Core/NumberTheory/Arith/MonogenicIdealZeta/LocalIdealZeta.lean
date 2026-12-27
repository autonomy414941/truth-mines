-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.ColonMarkovZeta

/-!
# Analytic Evaluation of the All-Rank Local Averaged Reduced Ideal-Zeta Series

Deduces from the formal power-series identity `prod_mul_averagedReducedIdealSeries_eq`:
1. Exact formal inverse factorization
   `mk (averagedLocalReducedIdealCoeff R n c rep) =
     polyToPowerSeries (localReducedIdealNumPoly q e (n - 1)) * ∏_{j = 2}^n geomStepSeries j`.
2. Polynomial coefficient growth `‖A_k‖ ≤ C * (k + 1)^(n - 1)` for general `e`, and uniform
   `q`-independent unramified (`e = 0`) bounds `A_0 = 1`, `A_1 = -q⁻¹`, and
   `‖A_k‖ ≤ 2^(n - 1) * (k + 1)^(n - 1)` for global Euler-product convergence on `Re(z) > 1 / 2`.
3. Proof of the local averaged ideal-zeta identity across all DVRs `R`, all ranks
   `n ≥ 2`, all `c ≠ 0`, all coset sections `rep`, and all `Re(z) > 0`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial
open scoped BigOperators Classical Polynomial

/-! ### 1. Formal Geometric Inverse Factors & Coefficient Growth Bounds -/

/-- Formal geometric series `(1 - X^j)⁻¹ = ∑_{m ≥ 0} X^{j m} ∈ PowerSeries ℂ`. -/
def geomStepSeries (j : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => if j ∣ k then (1 : ℂ) else 0)

private lemma coeff_X_pow_mul_series (j k : ℕ) (G : PowerSeries ℂ) :
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℂ) ^ j * G) =
      if j ≤ k then PowerSeries.coeff (k - j) G else 0 := by
  induction j generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    cases k with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, ih k]
      by_cases hmk : m ≤ k
      · have h1 : m + 1 ≤ k + 1 := by omega
        simp only [hmk, h1, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
      · have h1 : ¬ m + 1 ≤ k + 1 := by omega
        simp only [hmk, h1, ↓reduceIte]

theorem one_sub_X_pow_mul_geomStepSeries {j : ℕ} (hj : 1 ≤ j) :
    (1 - (PowerSeries.X : PowerSeries ℂ) ^ j) * geomStepSeries j = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_series]
  cases k with
  | zero =>
    have hnot : ¬ j ≤ 0 := by omega
    simp only [hnot, ↓reduceIte, sub_zero, geomStepSeries, PowerSeries.coeff_mk, dvd_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one]
  | succ k =>
    rw [PowerSeries.coeff_one]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, geomStepSeries, PowerSeries.coeff_mk]
    by_cases hjk : j ≤ k + 1
    · simp only [hjk, ↓reduceIte]
      have hdvd_iff : j ∣ (k + 1) ↔ j ∣ (k + 1 - j) := by
        constructor
        · rintro ⟨m, hm⟩
          have hm1 : 1 ≤ m := by
            by_contra hm0
            have hmz : m = 0 := by omega
            rw [hmz, mul_zero] at hm
            omega
          refine ⟨m - 1, ?_⟩
          rw [Nat.mul_sub_one, ← hm]
        · rintro ⟨m, hm⟩
          refine ⟨m + 1, ?_⟩
          rw [mul_add, mul_one, ← hm, Nat.sub_add_cancel hjk]
      by_cases hd : j ∣ (k + 1)
      · have hd' : j ∣ (k + 1 - j) := hdvd_iff.mp hd
        simp [hd, hd']
      · have hd' : ¬ j ∣ (k + 1 - j) := fun h => hd (hdvd_iff.mpr h)
        simp [hd, hd']
    · simp only [hjk, ↓reduceIte, sub_zero]
      have hndvd : ¬ j ∣ (k + 1) := by
        intro hd
        have hle := Nat.le_of_dvd (Nat.succ_pos k) hd
        omega
      simp [hndvd]

/-- Explicit formal factorization of `mk (averagedLocalReducedIdealCoeff R n c rep)` in `PowerSeries ℂ`. -/
theorem averagedReducedIdealSeries_eq_mul_geomProd {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ} (hn : 2 ≤ n) {c : R} (hc : c ≠ 0)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (hrep : ∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) :
    PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep) =
      polyToPowerSeries
        (localReducedIdealNumPoly (residueCard R)
          (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) (n - 1)) *
      ∏ j ∈ Finset.Icc 2 n, geomStepSeries j := by
  have hinv :
      (∏ j ∈ Finset.Icc 2 n, geomStepSeries j) *
        (∏ j ∈ Finset.Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [mul_comm]
    exact one_sub_X_pow_mul_geomStepSeries (by omega)
  calc
    PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep)
      = 1 * PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep) := (one_mul _).symm
    _ = ((∏ j ∈ Finset.Icc 2 n, geomStepSeries j) *
          (∏ j ∈ Finset.Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j))) *
          PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep) := by rw [hinv]
    _ = (∏ j ∈ Finset.Icc 2 n, geomStepSeries j) *
          ((∏ j ∈ Finset.Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) *
            PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep)) := by rw [mul_assoc]
    _ = (∏ j ∈ Finset.Icc 2 n, geomStepSeries j) *
          polyToPowerSeries
            (localReducedIdealNumPoly (residueCard R)
              (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) (n - 1)) := by
          rw [prod_mul_averagedReducedIdealSeries_eq hn hc rep hrep]
    _ = _ := mul_comm _ _

private lemma norm_coeff_geomStepSeries_le_one (j k : ℕ) :
    ‖PowerSeries.coeff k (geomStepSeries j)‖ ≤ 1 := by
  simp only [geomStepSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma norm_coeff_mul_geomStepProd_le (S : Finset ℕ) (F : PowerSeries ℂ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hF : ∀ k : ℕ, ‖PowerSeries.coeff k F‖ ≤ C₀) :
    ∀ k : ℕ,
      ‖PowerSeries.coeff k (F * ∏ j ∈ S, geomStepSeries j)‖ ≤
        C₀ * ((k + 1 : ℕ) : ℝ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simpa using hF k
  | @insert j S hj ih =>
    intro k
    have hcomm :
        F * ∏ i ∈ insert j S, geomStepSeries i =
          (F * ∏ i ∈ S, geomStepSeries i) * geomStepSeries j := by
      rw [Finset.prod_insert hj]
      ring
    rw [hcomm, PowerSeries.coeff_mul, Finset.card_insert_of_notMem hj, pow_succ]
    calc
      ‖∑ p ∈ Finset.antidiagonal k,
          PowerSeries.coeff p.1 (F * ∏ i ∈ S, geomStepSeries i) *
            PowerSeries.coeff p.2 (geomStepSeries j)‖
        ≤ ∑ p ∈ Finset.antidiagonal k,
            ‖PowerSeries.coeff p.1 (F * ∏ i ∈ S, geomStepSeries i) *
              PowerSeries.coeff p.2 (geomStepSeries j)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ Finset.antidiagonal k, (C₀ * ((k + 1 : ℕ) : ℝ) ^ S.card) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [norm_mul]
          have hp1 : p.1 ≤ k := by
            have hmem := Finset.mem_antidiagonal.mp hp
            omega
          have h1 : ‖PowerSeries.coeff p.1 (F * ∏ i ∈ S, geomStepSeries i)‖ ≤
              C₀ * ((k + 1 : ℕ) : ℝ) ^ S.card := by
            refine (ih p.1).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
            exact pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast Nat.add_le_add_right hp1 1) S.card
          have h2 := norm_coeff_geomStepSeries_le_one j p.2
          calc
            ‖PowerSeries.coeff p.1 (F * ∏ i ∈ S, geomStepSeries i)‖ *
                ‖PowerSeries.coeff p.2 (geomStepSeries j)‖
              ≤ (C₀ * ((k + 1 : ℕ) : ℝ) ^ S.card) * 1 :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = C₀ * ((k + 1 : ℕ) : ℝ) ^ S.card := mul_one _
      _ = C₀ * (((k + 1 : ℕ) : ℝ) ^ S.card * ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          ring

/-- General polynomial growth bound on `averagedLocalReducedIdealCoeff R n c rep k` for any `c ≠ 0`. -/
theorem exists_norm_averagedLocalReducedIdealCoeff_le {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ} (hn : 2 ≤ n) {c : R} (hc : c ≠ 0)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (hrep : ∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k : ℕ,
      ‖averagedLocalReducedIdealCoeff R n c rep k‖ ≤ C₀ * ((k + 1 : ℕ) : ℝ) ^ (n - 1) := by
  let P := localReducedIdealNumPoly (residueCard R)
    (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) (n - 1)
  let C₀ : ℝ := ∑ m ∈ P.support, ‖P.coeff m‖
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hP_le : ∀ k : ℕ, ‖PowerSeries.coeff k (polyToPowerSeries P)‖ ≤ C₀ := by
    intro k
    rw [coeff_polyToPowerSeries]
    by_cases hk : k ∈ P.support
    · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) hk
    · rw [Polynomial.notMem_support_iff.mp hk, norm_zero]
      exact hC₀_nonneg
  refine ⟨C₀, hC₀_nonneg, fun k => ?_⟩
  have hcoeff : averagedLocalReducedIdealCoeff R n c rep k =
      PowerSeries.coeff k (PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep)) :=
    (PowerSeries.coeff_mk k _).symm
  rw [hcoeff, averagedReducedIdealSeries_eq_mul_geomProd hn hc rep hrep]
  have hcard_Icc : (Finset.Icc 2 n).card = n - 1 := by
    rw [Nat.card_Icc]
    omega
  calc
    ‖PowerSeries.coeff k
        (polyToPowerSeries P * ∏ j ∈ Finset.Icc 2 n, geomStepSeries j)‖
      ≤ C₀ * ((k + 1 : ℕ) : ℝ) ^ (Finset.Icc 2 n).card :=
        norm_coeff_mul_geomStepProd_le (Finset.Icc 2 n) (polyToPowerSeries P) hC₀_nonneg hP_le k
    _ = C₀ * ((k + 1 : ℕ) : ℝ) ^ (n - 1) := by rw [hcard_Icc]

/-- Unramified (`e = 0`) uniform coefficient bound `‖A_k‖ ≤ 2 ^ (n - 1) * (k + 1) ^ (n - 1)`
and low-degree coefficients `A_0 = 1`, `A_1 = -q⁻¹`. -/
theorem averagedLocalReducedIdealCoeff_zero {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ} (hn : 2 ≤ n) {c : R} (hc : c ≠ 0)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (hrep : ∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) :
    averagedLocalReducedIdealCoeff R n c rep 0 = 1 := by
  have hid := congrArg PowerSeries.constantCoeff
    (prod_mul_averagedReducedIdealSeries_eq hn hc rep hrep)
  rw [map_mul, map_prod] at hid
  have hprod1 : (∏ j ∈ Finset.Icc 2 n,
      PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  rw [hprod1, one_mul, PowerSeries.constantCoeff_mk, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_polyToPowerSeries, Polynomial.coeff_zero_eq_eval_zero,
    eval_localReducedIdealNumPoly] at hid
  rw [hid]
  have hr1 : (∏ r ∈ Finset.Icc 1 (n - 1), (1 - (residueCard R : ℂ)⁻¹ * (0 : ℂ) ^ r)) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    rw [zero_pow (by omega), mul_zero, sub_zero]
  rw [hr1, one_mul, qBinom_eq_sum_simplex]
  let d₀ : Fin ((n - 1) + 1) → ℕ :=
    fun i => if i = 0 then multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c}) else 0
  have hd₀_mem : d₀ ∈ simplexFinset
      (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) (n - 1) := by
    rw [mem_simplexFinset_iff]
    rw [Finset.sum_eq_single (0 : Fin ((n - 1) + 1))]
    · simp [d₀]
    · intro i _ hi0
      simp [d₀, hi0]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [Finset.sum_eq_single d₀]
  · have hexp0 : (∑ i : Fin ((n - 1) + 1), (i : ℕ) * d₀ i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [d₀]
      split_ifs with hi
      · subst hi; simp
      · rw [mul_zero]
    rw [hexp0, pow_zero]
  · intro d hd hne_d
    have hexp_pos : (∑ i : Fin ((n - 1) + 1), (i : ℕ) * d i) ≠ 0 := by
      intro hsum0
      rw [Finset.sum_eq_zero_iff] at hsum0
      apply hne_d
      funext i
      by_cases hi0 : i = 0
      · subst hi0
        have hsum_d := (mem_simplexFinset_iff.mp hd)
        have htail : ∀ j : Fin ((n - 1) + 1), j ≠ 0 → d j = 0 := by
          intro j hj0
          have hj_nat : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
          have hmul0 := hsum0 j (Finset.mem_univ j)
          exact (mul_eq_zero.mp hmul0).resolve_left hj_nat
        rw [Finset.sum_eq_single (0 : Fin ((n - 1) + 1))] at hsum_d
        · simpa [d₀] using hsum_d
        · intro j _ hj0; exact htail j hj0
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · have hi_nat : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
        have hmul0 := hsum0 i (Finset.mem_univ i)
        have hdi0 : d i = 0 := (mul_eq_zero.mp hmul0).resolve_left hi_nat
        simp [d₀, hi0, hdi0]
    exact zero_pow hexp_pos
  · intro hnot; exact (hnot hd₀_mem).elim

theorem averagedLocalReducedIdealCoeff_unramified_props {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ} (hn : 2 ≤ n) {c : R} (hc : c ≠ 0)
    (he0 : multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c}) = 0)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (hrep : ∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) :
    averagedLocalReducedIdealCoeff R n c rep 1 = -((residueCard R : ℂ)⁻¹) ∧
      ∀ k : ℕ,
        ‖averagedLocalReducedIdealCoeff R n c rep k‖ ≤
          (2 : ℝ) ^ (n - 1) * ((k + 1 : ℕ) : ℝ) ^ (n - 1) := by
  let q := residueCard R
  have hq1 : 1 < q := by unfold q residueCard; exact Finite.one_lt_card
  have hinv_le1 : ‖((q : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hant1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  -- Helper: constant and degree-1 coefficients of `∏_{j ∈ S} (1 - C α * X^j)` when `∀ j ∈ S, 2 ≤ j`
  have hhigh_prod : ∀ (S : Finset ℕ) (α : ℂ), (∀ j ∈ S, 2 ≤ j) →
      (∏ j ∈ S, (1 - Polynomial.C α * (Polynomial.X : ℂ[X]) ^ j)).coeff 0 = 1 ∧
        (∏ j ∈ S, (1 - Polynomial.C α * (Polynomial.X : ℂ[X]) ^ j)).coeff 1 = 0 := by
    intro S α hS
    induction S using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert j S hj ih =>
      have hj2 : 2 ≤ j := hS j (Finset.mem_insert_self j S)
      have ihS := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
      rw [Finset.prod_insert hj]
      have hc0 : (1 - Polynomial.C α * (Polynomial.X : ℂ[X]) ^ j).coeff 0 = 1 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        have hne : 0 ≠ j := by omega
        simp [hne]
      have hc1 : (1 - Polynomial.C α * (Polynomial.X : ℂ[X]) ^ j).coeff 1 = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have h10 : ((1 : ℂ[X]).coeff 1) = 0 := by
          rw [Polynomial.coeff_one]
          simp
        have hne : 1 ≠ j := by omega
        simp [h10, hne]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.mul_coeff_zero, hc0, ihS.1, mul_one]
      · rw [Polynomial.coeff_mul, hant1]
        simp only [Finset.sum_insert, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one,
          one_ne_zero, and_self, not_false_eq_true, Finset.sum_singleton,
          hc0, hc1, ihS.1, ihS.2, mul_zero, zero_mul, add_zero]
  refine ⟨?_, ?_⟩
  · have hid := prod_mul_averagedReducedIdealSeries_eq hn hc rep hrep
    rw [he0] at hid
    have hL_poly : (∏ j ∈ Finset.Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) =
        polyToPowerSeries
          (∏ j ∈ Finset.Icc 2 n, (1 - Polynomial.C (1 : ℂ) * (Polynomial.X : ℂ[X]) ^ j)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp
    have hL_c := hhigh_prod (Finset.Icc 2 n) 1 (fun j hj => (Finset.mem_Icc.mp hj).1)
    have hcoeff1 := congrArg (PowerSeries.coeff 1) hid
    rw [hL_poly, PowerSeries.coeff_mul, hant1] at hcoeff1
    simp only [Finset.sum_insert, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, one_ne_zero,
      and_self, not_false_eq_true, Finset.sum_singleton, coeff_polyToPowerSeries,
      PowerSeries.coeff_mk, hL_c.1, hL_c.2, one_mul, zero_mul, add_zero] at hcoeff1
    rw [hcoeff1]
    unfold localReducedIdealNumPoly
    rw [qBinomPoly_zero_left, mul_one]
    have hsplit_Icc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : 1 ∉ Finset.Icc 2 (n - 1) := by simp
    rw [hsplit_Icc, Finset.prod_insert h1_not]
    have hR_c := hhigh_prod (Finset.Icc 2 (n - 1)) ((q : ℂ)⁻¹)
      (fun j hj => (Finset.mem_Icc.mp hj).1)
    dsimp only [q] at hR_c
    rw [Polynomial.coeff_mul, hant1]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, hR_c.1, hR_c.2]
  · intro k
    -- Bound all coefficients of `localReducedIdealNumPoly q 0 (n - 1)` by `2 ^ (n - 1)`
    have hnum_le : ∀ (m : ℕ) (j : ℕ),
        ‖(∏ r ∈ Finset.Icc 1 m,
          (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)).coeff j‖ ≤
          (2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero =>
        intro j
        have hempty : Finset.Icc 1 0 = ∅ := by ext x; simp
        rw [hempty, Finset.prod_empty, pow_zero, Polynomial.coeff_one]
        split_ifs <;> simp
      | succ m ihm =>
        intro j
        have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
        rw [hset, Finset.prod_insert hnot, sub_mul, one_mul, Polynomial.coeff_sub,
          mul_assoc, Polynomial.coeff_C_mul]
        have hXpow : ((Polynomial.X : ℂ[X]) ^ (m + 1) *
            ∏ r ∈ Finset.Icc 1 m, (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)).coeff j =
            if m + 1 ≤ j then
              (∏ r ∈ Finset.Icc 1 m,
                (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)).coeff (j - (m + 1))
            else 0 := by
          rw [mul_comm, Polynomial.coeff_mul_X_pow']
        rw [hXpow, pow_succ']
        calc
          ‖(∏ r ∈ Finset.Icc 1 m,
              (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)).coeff j -
            (q : ℂ)⁻¹ *
              if m + 1 ≤ j then
                (∏ r ∈ Finset.Icc 1 m,
                  (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)).coeff (j - (m + 1))
              else 0‖
            ≤ ‖(∏ r ∈ Finset.Icc 1 m,
                (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)).coeff j‖ +
              ‖(q : ℂ)⁻¹‖ *
                ‖if m + 1 ≤ j then
                  (∏ r ∈ Finset.Icc 1 m,
                    (1 - Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X : ℂ[X]) ^ r)).coeff (j - (m + 1))
                else 0‖ := by
                rw [← norm_mul]
                exact norm_sub_le _ _
          _ ≤ (2 : ℝ) ^ m + 1 * (2 : ℝ) ^ m := by
                refine add_le_add (ihm j) (mul_le_mul hinv_le1 ?_ (norm_nonneg _) zero_le_one)
                split_ifs
                · exact ihm _
                · rw [norm_zero]; positivity
          _ = 2 * (2 : ℝ) ^ m := by ring
    have hcoeff : averagedLocalReducedIdealCoeff R n c rep k =
        PowerSeries.coeff k (PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep)) :=
      (PowerSeries.coeff_mk k _).symm
    rw [hcoeff, averagedReducedIdealSeries_eq_mul_geomProd hn hc rep hrep, he0]
    have hcard_Icc : (Finset.Icc 2 n).card = n - 1 := by rw [Nat.card_Icc]; omega
    calc
      ‖PowerSeries.coeff k
          (polyToPowerSeries (localReducedIdealNumPoly (residueCard R) 0 (n - 1)) *
            ∏ j ∈ Finset.Icc 2 n, geomStepSeries j)‖
        ≤ (2 : ℝ) ^ (n - 1) * ((k + 1 : ℕ) : ℝ) ^ (Finset.Icc 2 n).card := by
          refine norm_coeff_mul_geomStepProd_le (Finset.Icc 2 n)
            (polyToPowerSeries (localReducedIdealNumPoly (residueCard R) 0 (n - 1)))
            (by positivity) (fun j => ?_) k
          rw [coeff_polyToPowerSeries]
          unfold localReducedIdealNumPoly
          rw [qBinomPoly_zero_left, mul_one]
          exact hnum_le (n - 1) j
      _ = (2 : ℝ) ^ (n - 1) * ((k + 1 : ℕ) : ℝ) ^ (n - 1) := by rw [hcard_Icc]

/-! ### 2. Analytic Evaluation on `Re(z) > 0` (the local averaged ideal-zeta identity) -/

private lemma hasSum_one_sub_X_pow_mul (F : PowerSeries ℂ) {x S : ℂ} (j : ℕ)
    (hF : HasSum (fun k : ℕ => PowerSeries.coeff k F * x ^ k) S) :
    HasSum (fun k : ℕ =>
      PowerSeries.coeff k ((1 - (PowerSeries.X : PowerSeries ℂ) ^ j) * F) * x ^ k)
      ((1 - x ^ j) * S) := by
  have hshift_coeff : ∀ k : ℕ,
      PowerSeries.coeff k ((1 - (PowerSeries.X : PowerSeries ℂ) ^ j) * F) * x ^ k =
        PowerSeries.coeff k F * x ^ k -
          (if j ≤ k then x ^ j * (PowerSeries.coeff (k - j) F * x ^ (k - j)) else 0) := by
    intro k
    rw [sub_mul, one_mul, map_sub, sub_mul, coeff_X_pow_mul_series]
    congr 1
    split_ifs with hjk
    · calc
        PowerSeries.coeff (k - j) F * x ^ k
          = PowerSeries.coeff (k - j) F * (x ^ j * x ^ (k - j)) := by
              rw [← pow_add, Nat.add_sub_of_le hjk]
        _ = x ^ j * (PowerSeries.coeff (k - j) F * x ^ (k - j)) := by ring
    · rw [zero_mul]
  let g : ℕ → ℂ := fun k =>
    if j ≤ k then x ^ j * (PowerSeries.coeff (k - j) F * x ^ (k - j)) else 0
  have hg : HasSum g (x ^ j * S) := by
    have hinit : (∑ i ∈ Finset.range j, g i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hnot : ¬ j ≤ i := by omega
      simp [g, hnot]
    rw [← hasSum_nat_add_iff' j, hinit, sub_zero]
    have hshift_g : (fun k : ℕ => g (k + j)) =
        fun k : ℕ => x ^ j * (PowerSeries.coeff k F * x ^ k) := by
      funext k
      have hle : j ≤ k + j := Nat.le_add_left j k
      simp [g, hle]
    rw [hshift_g]
    exact hF.mul_left (x ^ j)
  have hsub := hF.sub hg
  rw [show S - x ^ j * S = (1 - x ^ j) * S from by ring] at hsub
  exact hsub.congr_fun fun k => by dsimp only [g]; exact hshift_coeff k

private lemma hasSum_prod_one_sub_X_pow_mul (T : Finset ℕ) (F : PowerSeries ℂ) {x S : ℂ}
    (hF : HasSum (fun k : ℕ => PowerSeries.coeff k F * x ^ k) S) :
    HasSum (fun k : ℕ =>
      PowerSeries.coeff k
        ((∏ j ∈ T, (1 - (PowerSeries.X : PowerSeries ℂ) ^ j)) * F) * x ^ k)
      ((∏ j ∈ T, (1 - x ^ j)) * S) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa using hF
  | @insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, mul_assoc, mul_assoc]
    exact hasSum_one_sub_X_pow_mul _ j ih

private lemma summable_of_poly_growth {A : ℕ → ℂ} {C₀ : ℝ} {d : ℕ}
    (hA : ∀ k : ℕ, ‖A k‖ ≤ C₀ * ((k + 1 : ℕ) : ℝ) ^ d)
    {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => A k * x ^ k) := by
  let r := ‖x‖
  have hr_nonneg : 0 ≤ r := norm_nonneg x
  have hshift_sum : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ d) * r ^ (k + 1)) := by
    rw [summable_nat_add_iff (f := fun m : ℕ => (m : ℝ) ^ d * r ^ m) 1]
    exact summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hr_nonneg])
  have hmaj_base : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * r ^ k) := by
    by_cases hr0 : r = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      rw [Finset.mem_singleton] at hk
      rw [hr0, zero_pow hk, mul_zero]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * r ^ k) =
          fun k : ℕ => r⁻¹ * (((k + 1 : ℕ) : ℝ) ^ d * r ^ (k + 1)) := by
        funext k
        rw [pow_succ']
        field_simp [hr_pos.ne']
      rw [heq]
      exact hshift_sum.mul_left r⁻¹
  refine Summable.of_norm_bounded (hmaj_base.mul_left C₀) fun k => ?_
  rw [norm_mul, norm_pow]
  calc
    ‖A k‖ * r ^ k ≤ (C₀ * ((k + 1 : ℕ) : ℝ) ^ d) * r ^ k :=
      mul_le_mul_of_nonneg_right (hA k) (pow_nonneg hr_nonneg k)
    _ = C₀ * (((k + 1 : ℕ) : ℝ) ^ d * r ^ k) := mul_assoc _ _ _

/-- **Proof of the local averaged ideal-zeta identity**:
Over every DVR `R` with finite residue field of size `q = residueCard R`, for every rank `n ≥ 2`,
every `c ≠ 0`, every family of coset sections `rep`, and every `z ∈ ℂ` with `Re(z) > 0`, the
averaged reduced monogenic ideal-zeta Dirichlet series converges absolutely to the exact
Gaussian `q`-binomial rational formula. -/
theorem all_rank_local_averaged_monogenic_ideal_zeta_holds :
  ∀ (R : Type) [CommRing R] [IsDomain R] (dvr : IsDiscreteValuationRing R),
    letI : IsDiscreteValuationRing R := dvr
    ∀ [Finite (IsLocalRing.ResidueField R)] {n : ℕ}, 2 ≤ n →
    ∀ {c : R}, c ≠ 0 →
      ∀ (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R),
        (∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
          Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) →
        let q := residueCard R
        let e := multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})
        ∀ z : ℂ, 0 < z.re →
          HasSum
            (fun k : ℕ =>
              (((q : ℂ) ^ ((n - 1) * k))⁻¹ *
                ∑' α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
                  (localReducedIdealCoeff R n (fun i => rep k (α i)) c k : ℂ)) *
                (q : ℂ) ^ (-(k : ℂ) * z))
            ((∏ j ∈ Finset.Icc 2 n,
                (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
                  (1 - (q : ℂ) ^ (-((j : ℂ) * z)))) *
              qBinom e (n - 1) ((q : ℂ) ^ (-z))) := by
  intro R _ _ dvr
  letI : IsDiscreteValuationRing R := dvr
  intro _ n hn c hc rep hrep q e z hz
  have hq1 : 1 < q := by unfold q residueCard; exact Finite.one_lt_card
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let x : ℂ := (q : ℂ) ^ (-z)
  have hx_norm_eq : ‖x‖ = (q : ℝ) ^ (-z.re) := by
    dsimp only [x]
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < q), Complex.neg_re]
  have hx_norm_lt1 : ‖x‖ < 1 := by
    rw [hx_norm_eq]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt1_real (neg_lt_zero.mpr hz)
  have hx_pow : ∀ k : ℕ, x ^ k = (q : ℂ) ^ (-(k : ℂ) * z) := by
    intro k
    dsimp only [x]
    rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      ← Complex.exp_nat_mul]
    congr 1
    ring
  have hinv_mul_xpow : ∀ r : ℕ,
      (q : ℂ)⁻¹ * x ^ r = (q : ℂ) ^ (-(((r : ℂ) * z) + 1)) := by
    intro r
    have hq_inv : (q : ℂ)⁻¹ = Complex.exp (-Complex.log (q : ℂ)) := by
      rw [Complex.exp_neg, Complex.exp_log hq_ne]
    rw [hx_pow r, hq_inv, Complex.cpow_def_of_ne_zero hq_ne,
      Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_add]
    congr 1
    ring
  -- Summability of `A_k * x^k`
  obtain ⟨C₀, _, hA_bound⟩ := exists_norm_averagedLocalReducedIdealCoeff_le hn hc rep hrep
  have hsumA : Summable (fun k : ℕ => averagedLocalReducedIdealCoeff R n c rep k * x ^ k) :=
    summable_of_poly_growth hA_bound hx_norm_lt1
  have hhasA : HasSum (fun k : ℕ =>
      PowerSeries.coeff k (PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep)) * x ^ k)
      (∑' k : ℕ, averagedLocalReducedIdealCoeff R n c rep k * x ^ k) := by
    simpa only [PowerSeries.coeff_mk] using hsumA.hasSum
  -- Multiply by `∏_{j = 2}^n (1 - X^j)` and match with `localReducedIdealNumPoly`
  have hhas_prod := hasSum_prod_one_sub_X_pow_mul (Finset.Icc 2 n)
    (PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep)) hhasA
  rw [prod_mul_averagedReducedIdealSeries_eq hn hc rep hrep] at hhas_prod
  let P := localReducedIdealNumPoly (residueCard R)
    (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})) (n - 1)
  have hhas_poly : HasSum (fun k : ℕ => PowerSeries.coeff k (polyToPowerSeries P) * x ^ k)
      (P.eval x) := by
    simp_rw [coeff_polyToPowerSeries]
    rw [Polynomial.eval_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hprod_eq : (∏ j ∈ Finset.Icc 2 n, (1 - x ^ j)) *
      (∑' k : ℕ, averagedLocalReducedIdealCoeff R n c rep k * x ^ k) = P.eval x :=
    hhas_prod.unique hhas_poly
  have hden_ne : ∀ j ∈ Finset.Icc 2 n, 1 - x ^ j ≠ 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    intro h0
    have hxj1 : x ^ j = 1 := sub_eq_zero.mp h0 |>.symm
    have hnorm1 : ‖x‖ ^ j = 1 := by rw [← norm_pow, hxj1, norm_one]
    have hlt1 : ‖x‖ ^ j < 1 := pow_lt_one₀ (norm_nonneg x) hx_norm_lt1 (by omega)
    linarith
  have hden_prod_ne : (∏ j ∈ Finset.Icc 2 n, (1 - x ^ j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hden_ne
  -- Match `P.eval x / ∏_{j = 2}^n (1 - x^j)` with the closed-form RHS
  have hrhs_match :
      P.eval x / (∏ j ∈ Finset.Icc 2 n, (1 - x ^ j)) =
        (∏ j ∈ Finset.Icc 2 n,
          (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
            (1 - (q : ℂ) ^ (-((j : ℂ) * z)))) *
        qBinom e (n - 1) x := by
    dsimp only [P]
    rw [eval_localReducedIdealNumPoly]
    change ((∏ r ∈ Finset.Icc 1 (n - 1), (1 - (q : ℂ)⁻¹ * x ^ r)) * qBinom e (n - 1) x) /
        (∏ j ∈ Finset.Icc 2 n, (1 - x ^ j)) = _
    -- Reindex `r ∈ Icc 1 (n - 1)` to `j = r + 1 ∈ Icc 2 n` (`r = j - 1`)
    have hnum_reindex :
        (∏ r ∈ Finset.Icc 1 (n - 1), (1 - (q : ℂ)⁻¹ * x ^ r)) =
        ∏ j ∈ Finset.Icc 2 n, (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) := by
      refine Finset.prod_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Icc] at hr ⊢
        omega
      · intro r₁ _ r₂ _ hEq
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r _
        rw [Nat.add_sub_cancel, hinv_mul_xpow r]
    have hden_match :
        (∏ j ∈ Finset.Icc 2 n, (1 - x ^ j)) =
        ∏ j ∈ Finset.Icc 2 n, (1 - (q : ℂ) ^ (-((j : ℂ) * z))) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hx_pow j, neg_mul]
    rw [hnum_reindex, hden_match, mul_div_right_comm, Finset.prod_div_distrib]
  have htsum_eq :
      (∑' k : ℕ, averagedLocalReducedIdealCoeff R n c rep k * x ^ k) =
        (∏ j ∈ Finset.Icc 2 n,
          (1 - (q : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
            (1 - (q : ℂ) ^ (-((j : ℂ) * z)))) *
        qBinom e (n - 1) x := by
    rw [← hrhs_match, eq_div_iff hden_prod_ne, mul_comm, hprod_eq]
  rw [← htsum_eq]
  refine hsumA.hasSum.congr_fun fun k => ?_
  rw [hx_pow k]
  rfl

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
