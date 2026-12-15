-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-deepmind/formal-papers (PaperLib, commit 6fbdced1be) for TruthMines.Core.
-- Copyright (c) 2026 The PaperLib contributors. Released under Apache 2.0 license.
-- Modified for Truth Mines to build with Lean and Mathlib v4.35.0.
module

public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Effective Chebyshev Bounds on $\psi(x)$ and $\theta(x)$

This module proves completely explicit bounds for Chebyshev's prime-counting functions
$\psi(x) = \sum_{n \le x} \Lambda(n)$ and $\theta(x) = \sum_{p \le x} \log p$ using
Chebyshev's 1852 five-term factorial identity
$U(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)$, together with the prime-interval
$\theta$-difference identity on $(a, b]$.

## Main declarations

* `TruthMines.Core.NumberTheory.ExplicitPrimeBounds.chebyshevConst`: the Chebyshev constant
  $A = \frac{1}{2}\log 2 + \frac{1}{3}\log 3 + \frac{1}{5}\log 5 - \frac{1}{30}\log 30$.
* `TruthMines.Core.NumberTheory.ExplicitPrimeBounds.chebyshevConst_ge`:
  explicit numerical lower bound $921/1000 \le A$.
* `TruthMines.Core.NumberTheory.ExplicitPrimeBounds.chebyshev_psi_ge`, `TruthMines.Core.NumberTheory.ExplicitPrimeBounds.chebyshev_psi_le`:
  effective Chebyshev bounds $A x - 5\log(x + 1) - 1 \le \psi(x)$ for $x \ge 30$ and
  $\psi(x) \le \frac{6}{5} A x + \frac{5}{2}(\log(x + 1))^2$ for $x \ge 0$.
* `TruthMines.Core.NumberTheory.ExplicitPrimeBounds.chebyshev_theta_error_bounds`:
  explicit linear lower and upper bounds on $\theta(x)$ uniformly over $x \le Q$ for $Q \ge 15500$.
* `TruthMines.Core.NumberTheory.ExplicitPrimeBounds.sum_primes_Ioc_eq_theta_sub`:
  $\sum_{p \in (a, b]\text{ prime}} \log p = \theta(b) - \theta(a)$ for $0 \le a \le b$.

## References

* P. L. Chebyshev, "Mémoire sur les nombres premiers", *J. Math. Pures Appl.* **17** (1852),
  366–390.
* J. B. Rosser and L. Schoenfeld, "Approximate formulas for some functions of prime numbers",
  *Illinois J. Math.* **6** (1962), no. 1, 64–94.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics, vol. 97, Cambridge University Press, 2007.
-/

public section

open Finset ArithmeticFunction

namespace TruthMines.Core.NumberTheory.ExplicitPrimeBounds

/-! ### Chebyshev constant and elementary logarithm bounds -/

/-- Chebyshev's 1852 constant
$A = \frac{1}{2}\log 2 + \frac{1}{3}\log 3 + \frac{1}{5}\log 5 - \frac{1}{30}\log 30$. -/
noncomputable def chebyshevConst : ℝ :=
  (1 / 2 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + (1 / 5 : ℝ) * Real.log 5 -
    (1 / 30 : ℝ) * Real.log 30

private lemma thirty_mul_chebyshevConst :
    30 * chebyshevConst = Real.log (1007769600000 : ℝ) := by
  have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hfac : (1007769600000 : ℝ) = (2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5 := by norm_num
  rw [hfac, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, chebyshevConst, h30]
  ring

/-- Explicit lower bound $921/1000 \le A$ on Chebyshev's constant. -/
theorem chebyshevConst_ge : (921 / 1000 : ℝ) ≤ chebyshevConst := by
  have h240 : (2 : ℝ) ^ 40 = 1099511627776 := by norm_num
  have hsplit : Real.log (1007769600000 : ℝ) =
      40 * Real.log 2 - Real.log ((1099511627776 : ℝ) / 1007769600000) := by
    rw [← h240, Real.log_div (by positivity) (by positivity), Real.log_pow]
    ring
  have hratio : Real.log ((1099511627776 : ℝ) / 1007769600000) ≤
      (1099511627776 : ℝ) / 1007769600000 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h30 := thirty_mul_chebyshevConst
  linarith [Real.log_two_gt_d9]

private lemma chebyshevConst_le_tight : chebyshevConst ≤ 9215 / 10000 := by
  have h240 : (2 : ℝ) ^ 40 = 1099511627776 := by norm_num
  have hsplit : Real.log (1007769600000 : ℝ) =
      40 * Real.log 2 + Real.log ((1007769600000 : ℝ) / 1099511627776) := by
    rw [← h240, Real.log_div (by positivity) (by positivity), Real.log_pow]
    ring
  have hratio : Real.log ((1007769600000 : ℝ) / 1099511627776) ≤
      (1007769600000 : ℝ) / 1099511627776 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h30 := thirty_mul_chebyshevConst
  linarith [Real.log_two_lt_d9]

private lemma log_five_ge : (8 / 5 : ℝ) ≤ Real.log 5 := by
  have hexp : Real.exp (8 / 5 : ℝ) ≤ 5 := by
    have hpow : Real.exp 1 ^ 8 ≤ (5 : ℝ) ^ 5 := by
      have h1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 1 ^ 8 ≤ (272 / 100 : ℝ) ^ 8 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le h1 8
        _ ≤ (5 : ℝ) ^ 5 := by norm_num
    have h5 : Real.exp (8 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 8 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    have hle5 : Real.exp (8 / 5 : ℝ) ^ 5 ≤ (5 : ℝ) ^ 5 := h5.symm ▸ hpow
    by_contra hlt
    push Not at hlt
    have : (5 : ℝ) ^ 5 < Real.exp (8 / 5 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by decide)
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at hlog

/-! ### Chebyshev's 1852 factorial identity and elementary Stirling bounds -/

private noncomputable def logFactSum (N : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 N, Real.log (k : ℝ)

private lemma logFactSum_eq_sum_div_vonMangoldt (N : ℕ) :
    logFactSum N = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
  unfold logFactSum
  have h1 : ∀ k ∈ Icc 1 N, Real.log (k : ℝ) = ∑ d ∈ k.divisors, Λ d := fun k _ =>
    (ArithmeticFunction.vonMangoldt_sum).symm
  rw [sum_congr rfl h1]
  have hswap : ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, Λ d =
      ∑ d ∈ Icc 1 N, ∑ k ∈ (Icc 1 N).filter (d ∣ ·), Λ d := by
    calc ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, Λ d
        = ∑ k ∈ Icc 1 N, ∑ d ∈ (Icc 1 N).filter (· ∣ k), Λ d := by
          refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
          ext d
          simp only [Nat.mem_divisors, mem_filter, mem_Icc]
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          have hkN : k ≤ N := (mem_Icc.mp hk).2
          constructor
          · rintro ⟨hdvd, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hk1, (Nat.le_of_dvd hk1 hdvd).trans hkN⟩, hdvd⟩
          · rintro ⟨_, hdvd⟩
            exact ⟨hdvd, by omega⟩
      _ = ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ k then Λ d else 0 := by
          refine sum_congr rfl fun k _ => sum_filter _ _
      _ = ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 N, if d ∣ k then Λ d else 0 := sum_comm
      _ = ∑ d ∈ Icc 1 N, ∑ k ∈ (Icc 1 N).filter (d ∣ ·), Λ d := by
          refine sum_congr rfl fun d _ => (sum_filter _ _).symm
  rw [hswap]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 1
  have hd_pos : 0 < d := (mem_Icc.mp hd).1
  have hcard : ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
    have hbij : ((Icc 1 N).filter (d ∣ ·)) = (Icc 1 (N / d)).image (d * ·) := by
      ext k
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hk1, hkN⟩, m, rfl⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · by_contra hm0; push Not at hm0; have : m = 0 := by omega
          subst this; simp at hk1
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hkN)
      · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd_pos hm1,
          by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd_pos).mp hmN⟩, ⟨m, rfl⟩⟩
    rw [hbij, card_image_of_injective _ (mul_right_injective₀ hd_pos.ne'), Nat.card_Icc]
    simp
  exact_mod_cast hcard

private def chebWeight (q : ℕ) : ℤ :=
  (q : ℤ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)

private lemma chebWeight_bounds (q : ℕ) : 0 ≤ chebWeight q ∧ chebWeight q ≤ 1 := by
  unfold chebWeight
  omega

private lemma chebWeight_eq_one_of_pos_le_five {q : ℕ} (hq1 : 1 ≤ q) (hq5 : q ≤ 5) :
    chebWeight q = 1 := by
  unfold chebWeight
  omega

private lemma cheb_U_bounds (N : ℕ) :
    Chebyshev.psi (N : ℝ) - Chebyshev.psi ((N / 6 : ℕ) : ℝ) ≤
      logFactSum N - logFactSum (N / 2) - logFactSum (N / 3) - logFactSum (N / 5) +
        logFactSum (N / 30) ∧
    logFactSum N - logFactSum (N / 2) - logFactSum (N / 3) - logFactSum (N / 5) +
        logFactSum (N / 30) ≤ Chebyshev.psi (N : ℝ) := by
  have hpad : ∀ M : ℕ, M ≤ N →
      logFactSum M = ∑ d ∈ Icc 1 N, ((M / d : ℕ) : ℝ) * Λ d := fun M hMN => by
    rw [logFactSum_eq_sum_div_vonMangoldt]
    refine Finset.sum_subset (f := fun d => ((M / d : ℕ) : ℝ) * Λ d)
      (Icc_subset_Icc_right hMN) fun d hdN hdM => ?_
    have hgt : M < d := by
      simp only [mem_Icc, not_and_or, not_le] at hdM
      have hd1 : 1 ≤ d := (mem_Icc.mp hdN).1
      rcases hdM with h | h <;> omega
    rw [Nat.div_eq_of_lt hgt, Nat.cast_zero, zero_mul]
  have hU : logFactSum N - logFactSum (N / 2) - logFactSum (N / 3) - logFactSum (N / 5) +
      logFactSum (N / 30) = ∑ d ∈ Icc 1 N, (chebWeight (N / d) : ℝ) * Λ d := by
    rw [hpad N le_rfl, hpad (N / 2) (Nat.div_le_self _ _), hpad (N / 3) (Nat.div_le_self _ _),
      hpad (N / 5) (Nat.div_le_self _ _), hpad (N / 30) (Nat.div_le_self _ _)]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    have hdiv : ∀ a : ℕ, N / a / d = N / d / a := fun a => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [hdiv 2, hdiv 3, hdiv 5, hdiv 30]
    unfold chebWeight
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  have hpsi_eq : ∀ M : ℕ, Chebyshev.psi (M : ℝ) = ∑ d ∈ Icc 1 M, Λ d := fun M => by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have h0 : Icc 0 M = insert 0 (Icc 1 M) := by ext d; simp only [mem_Icc, mem_insert]; omega
    rw [h0, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hU, hpsi_eq N, hpsi_eq (N / 6)]
  constructor
  · have hsub : (∑ d ∈ Icc 1 N, Λ d) - (∑ d ∈ Icc 1 (N / 6), Λ d) =
        ∑ d ∈ Icc 1 N, if d ≤ N / 6 then 0 else Λ d := by
      have hpart : Icc 1 N = Icc 1 (N / 6) ∪ (Icc 1 N).filter (fun d => ¬ d ≤ N / 6) := by
        ext d; simp only [mem_Icc, mem_union, mem_filter]; omega
      have hdisj : Disjoint (Icc 1 (N / 6)) ((Icc 1 N).filter (fun d => ¬ d ≤ N / 6)) := by
        rw [Finset.disjoint_left]; intro d hd1 hd2
        simp only [mem_Icc, mem_filter] at hd1 hd2; omega
      have hsplit : ∑ d ∈ Icc 1 N, Λ d =
          (∑ d ∈ Icc 1 (N / 6), Λ d) + ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ N / 6), Λ d := by
        conv_lhs => rw [hpart]
        exact sum_union hdisj
      rw [hsplit, add_sub_cancel_left, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : d ≤ N / 6 <;> simp [h]
    rw [hsub]
    refine sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdN : d ≤ N := (mem_Icc.mp hd).2
    by_cases h6 : d ≤ N / 6
    · simp only [h6, ↓reduceIte]
      have hw0 : (0 : ℝ) ≤ (chebWeight (N / d) : ℝ) := by
        exact_mod_cast (chebWeight_bounds (N / d)).1
      exact mul_nonneg hw0 vonMangoldt_nonneg
    · simp only [h6, ↓reduceIte]
      have hq1 : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd1).mpr (by omega)
      have hq5 : N / d ≤ 5 := by
        by_contra hgt
        push Not at hgt
        have h6d : 6 * d ≤ N := by
          have := Nat.div_mul_le_self N d
          nlinarith
        exact h6 ((Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by linarith))
      rw [chebWeight_eq_one_of_pos_le_five hq1 hq5, Int.cast_one, one_mul]
  · refine sum_le_sum fun d _ => ?_
    have hw1 : (chebWeight (N / d) : ℝ) ≤ 1 := by
      exact_mod_cast (chebWeight_bounds (N / d)).2
    calc (chebWeight (N / d) : ℝ) * Λ d ≤ 1 * Λ d :=
          mul_le_mul_of_nonneg_right hw1 vonMangoldt_nonneg
      _ = Λ d := one_mul _

private lemma logFactSum_nat_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 ≤ logFactSum N ∧
      logFactSum N ≤ (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [logFactSum]
  | succ k hk ih =>
    have hstep : logFactSum (k + 1) = logFactSum k + Real.log ((k + 1 : ℕ) : ℝ) := by
      unfold logFactSum
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp; omega,
        sum_insert (by simp)]
      ring
    rw [hstep]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    constructor
    · have hlog1 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog1
      have hmul := mul_le_mul_of_nonneg_left hlog1 hk_pos.le
      have hsimp : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by field_simp; ring
      rw [hsimp] at hmul
      linarith [ih.1]
    · have hlog2 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog2
      have hmul := mul_le_mul_of_nonneg_left hlog2 hk1_pos.le
      have hsimp : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
      rw [hsimp] at hmul
      linarith [ih.2]

private lemma xlogx_sub_x_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
  rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
  have h1 := mul_le_mul_of_nonneg_left hlog hb_pos.le
  have hsimp : b * (a / b - 1) = a - b := by field_simp
  rw [hsimp] at h1
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha
  have h2 : (b - a) * Real.log a ≥ 0 := mul_nonneg (sub_nonneg.mpr hab) hloga
  nlinarith

private lemma logFactSum_floor_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x + 1 - Real.log (x + 1) ≤ logFactSum ⌊x⌋₊ ∧
      logFactSum ⌊x⌋₊ ≤ x * Real.log x - x + 1 + Real.log x := by
  have hN1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hx)
  have hN_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_real : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN1
  constructor
  · have hsucc := (logFactSum_nat_bounds (N := ⌊x⌋₊ + 1) (by omega)).1
    have hstep : logFactSum (⌊x⌋₊ + 1) = logFactSum ⌊x⌋₊ + Real.log ((⌊x⌋₊ : ℝ) + 1) := by
      unfold logFactSum
      rw [show Icc 1 (⌊x⌋₊ + 1) = insert (⌊x⌋₊ + 1) (Icc 1 ⌊x⌋₊) by ext k; simp; omega,
        sum_insert (by simp)]
      push_cast; ring
    rw [hstep] at hsucc
    have hcast : ((⌊x⌋₊ + 1 : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hsucc
    have hmono := xlogx_sub_x_mono hx hx_lt.le
    have hlog_le : Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log (x + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  · have hhi := (logFactSum_nat_bounds hN1).2
    have hmono := xlogx_sub_x_mono hN1_real hN_le
    have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le
    linarith

private lemma floor_div_natCast {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 0 < a) :
    ⌊x / (a : ℝ)⌋₊ = ⌊x⌋₊ / a := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  refine le_antisymm ?_ ?_
  · rw [Nat.le_div_iff_mul_le ha]
    refine (Nat.le_floor_iff hx).mpr ?_
    have h1 : (⌊x / (a : ℝ)⌋₊ : ℝ) ≤ x / (a : ℝ) := Nat.floor_le (div_nonneg hx haR.le)
    rw [le_div_iff₀ haR] at h1
    exact_mod_cast h1
  · refine (Nat.le_floor_iff (div_nonneg hx haR.le)).mpr ?_
    rw [le_div_iff₀ haR]
    have h1 : ((⌊x⌋₊ / a * a : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ a
    push_cast at h1
    exact h1.trans (Nat.floor_le hx)

private lemma cheb_U_real_bounds {x : ℝ} (hx : 30 ≤ x) :
    let N := ⌊x⌋₊
    chebyshevConst * x - 5 * Real.log (x + 1) - 1 ≤
      logFactSum N - logFactSum (N / 2) - logFactSum (N / 3) - logFactSum (N / 5) +
        logFactSum (N / 30) ∧
    logFactSum N - logFactSum (N / 2) - logFactSum (N / 3) - logFactSum (N / 5) +
        logFactSum (N / 30) ≤ chebyshevConst * x + 5 * Real.log (x + 1) := by
  intro N
  have hx_nonneg : 0 ≤ x := by linarith
  have hfl : ∀ a : ℕ, 0 < a → ⌊x / (a : ℝ)⌋₊ = N / a := fun a ha =>
    floor_div_natCast hx_nonneg ha
  have h1 := logFactSum_floor_bounds (x := x) (by linarith)
  have h2 := logFactSum_floor_bounds (x := x / 2) (by linarith)
  have h3 := logFactSum_floor_bounds (x := x / 3) (by linarith)
  have h5 := logFactSum_floor_bounds (x := x / 5) (by linarith)
  have h30 := logFactSum_floor_bounds (x := x / 30) (by linarith)
  rw [show ⌊x / 2⌋₊ = N / 2 from by simpa using hfl 2 (by decide)] at h2
  rw [show ⌊x / 3⌋₊ = N / 3 from by simpa using hfl 3 (by decide)] at h3
  rw [show ⌊x / 5⌋₊ = N / 5 from by simpa using hfl 5 (by decide)] at h5
  rw [show ⌊x / 30⌋₊ = N / 30 from by simpa using hfl 30 (by decide)] at h30
  have hx_pos : 0 < x := by linarith
  have hmain : x * Real.log x - x - (x / 2 * Real.log (x / 2) - x / 2) -
      (x / 3 * Real.log (x / 3) - x / 3) - (x / 5 * Real.log (x / 5) - x / 5) +
      (x / 30 * Real.log (x / 30) - x / 30) = chebyshevConst * x := by
    rw [Real.log_div hx_pos.ne' (by norm_num), Real.log_div hx_pos.ne' (by norm_num),
      Real.log_div hx_pos.ne' (by norm_num), Real.log_div hx_pos.ne' (by norm_num),
      chebyshevConst]
    ring
  have hl1 : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hx_pos (by linarith)
  have hl2 : Real.log (x / 2) ≤ Real.log (x + 1) := Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (x / 3) ≤ Real.log (x + 1) := Real.log_le_log (by linarith) (by linarith)
  have hl5 : Real.log (x / 5) ≤ Real.log (x + 1) := Real.log_le_log (by linarith) (by linarith)
  have hl30 : Real.log (x / 30) ≤ Real.log (x + 1) := Real.log_le_log (by linarith) (by linarith)
  have hl2p : Real.log (x / 2 + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl3p : Real.log (x / 3 + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl5p : Real.log (x / 5 + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl30p : Real.log (x / 30 + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  constructor <;> linarith

/-- **Effective Chebyshev lower bound for $\psi(x)$** (Chebyshev 1852):
for every real $x \ge 30$, $A x - 5 \log(x + 1) - 1 \le \psi(x)$. -/
theorem chebyshev_psi_ge {x : ℝ} (hx : 30 ≤ x) :
    chebyshevConst * x - 5 * Real.log (x + 1) - 1 ≤ Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact (cheb_U_real_bounds hx).1.trans (cheb_U_bounds ⌊x⌋₊).2

private lemma lcmUpto_base_bound :
    ∀ n : Fin 30, (Nat.lcmUpto n.1) ^ 2 ≤ 2 ^ (3 * n.1) * (n.1 + 1) ^ 5 := by
  decide

private lemma chebyshev_psi_le_nat (N : ℕ) :
    Chebyshev.psi (N : ℝ) ≤
      (6 / 5 : ℝ) * chebyshevConst * (N : ℝ) + (5 / 2 : ℝ) * (Real.log ((N : ℝ) + 1)) ^ 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN30 : N < 30
    · by_cases hN2 : N < 2
      · have hzero : Chebyshev.psi (N : ℝ) = 0 :=
          Chebyshev.psi_eq_zero_of_lt_two (by exact_mod_cast hN2)
        rw [hzero]
        have hA : 0 ≤ chebyshevConst := by linarith [chebyshevConst_ge]
        positivity
      · rw [Chebyshev.psi_eq_log_lcmUpto]
        have hnat := lcmUpto_base_bound ⟨N, hN30⟩
        have hcast : ((Nat.lcmUpto N : ℝ) ^ 2) ≤
            (2 : ℝ) ^ (3 * N) * ((N : ℝ) + 1) ^ 5 := by
          exact_mod_cast hnat
        have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (Nat.lcmUpto_pos N)) 2) hcast
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at hlog
        have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        have hlogN1 : (1 : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
          one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
        have hsq : Real.log ((N : ℝ) + 1) ≤ (Real.log ((N : ℝ) + 1)) ^ 2 := by nlinarith
        have hc : (3 / 2 : ℝ) * Real.log 2 ≤ (6 / 5 : ℝ) * chebyshevConst := by
          linarith [Real.log_two_lt_d9, chebyshevConst_ge]
        have hmul : (3 / 2 : ℝ) * Real.log 2 * (N : ℝ) ≤ (6 / 5 : ℝ) * chebyshevConst * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        push_cast at hlog
        linarith
    · have hN_ge : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 30 ≤ N)
      have hU1 := (cheb_U_bounds N).1
      have hU2 := (cheb_U_real_bounds hN_ge).2
      rw [Nat.floor_natCast] at hU2
      have hih := ih (N / 6) (Nat.div_lt_self (by omega) (by decide))
      have hdiv_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
        have : (N / 6 : ℕ) * 6 ≤ N := Nat.div_mul_le_self N 6
        have hcast : ((N / 6 : ℕ) : ℝ) * 6 ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hlog_div : Real.log (((N / 6 : ℕ) : ℝ) + 1) ≤ Real.log ((N : ℝ) / 6 + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog_div_nn : 0 ≤ Real.log (((N / 6 : ℕ) : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (N / 6)])
      have hsq_div : (Real.log (((N / 6 : ℕ) : ℝ) + 1)) ^ 2 ≤
          (Real.log ((N : ℝ) / 6 + 1)) ^ 2 :=
        pow_le_pow_left₀ hlog_div_nn hlog_div 2
      have hA_nn : 0 ≤ chebyshevConst := by linarith [chebyshevConst_ge]
      have hdiff_log : (8 / 5 : ℝ) ≤ Real.log ((N : ℝ) + 1) - Real.log ((N : ℝ) / 6 + 1) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        refine log_five_ge.trans (Real.log_le_log (by norm_num) ?_)
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsum_log : (3 / 2 : ℝ) * Real.log ((N : ℝ) + 1) ≤
          Real.log ((N : ℝ) + 1) + Real.log ((N : ℝ) / 6 + 1) := by
        have hsq_le : (N : ℝ) + 1 ≤ ((N : ℝ) / 6 + 1) ^ 2 := by nlinarith
        have hl := Real.log_le_log (by positivity) hsq_le
        rw [Real.log_pow] at hl
        push_cast at hl
        linarith
      have hlog_pos : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hsq_diff : (12 / 5 : ℝ) * Real.log ((N : ℝ) + 1) ≤
          (Real.log ((N : ℝ) + 1)) ^ 2 - (Real.log ((N : ℝ) / 6 + 1)) ^ 2 := by
        have hprod := mul_le_mul hdiff_log hsum_log (by positivity) (by linarith)
        nlinarith
      have hlin_div : (6 / 5 : ℝ) * chebyshevConst * ((N / 6 : ℕ) : ℝ) ≤
          (1 / 5 : ℝ) * chebyshevConst * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ (6 / 5 : ℝ) * chebyshevConst)
        linarith
      linarith

/-- **Effective Chebyshev upper bound for $\psi(x)$** (Chebyshev 1852):
for every real $x \ge 0$,
$\psi(x) \le \frac{6}{5} A x + \frac{5}{2} (\log(x + 1))^2$. -/
theorem chebyshev_psi_le {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤
      (6 / 5 : ℝ) * chebyshevConst * x + (5 / 2 : ℝ) * (Real.log (x + 1)) ^ 2 := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  have hnat := chebyshev_psi_le_nat ⌊x⌋₊
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hA_nn : 0 ≤ chebyshevConst := by linarith [chebyshevConst_ge]
  have hlog : Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsq : (Real.log ((⌊x⌋₊ : ℝ) + 1)) ^ 2 ≤ (Real.log (x + 1)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊])) hlog 2
  have hlin : (6 / 5 : ℝ) * chebyshevConst * (⌊x⌋₊ : ℝ) ≤ (6 / 5 : ℝ) * chebyshevConst * x :=
    mul_le_mul_of_nonneg_left hfl (by positivity)
  linarith

/-! ### Effective error bounds for $\theta(x)$ and prime-interval $\theta$-differences -/

private lemma log_15501_le : Real.log 15501 ≤ 971 / 100 := by
  have hle : Real.log (15501 : ℝ) ≤ Real.log ((2 : ℝ) ^ 14) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hle
  push_cast at hle
  linarith [Real.log_two_lt_d9]

private lemma log_128_le : Real.log 128 ≤ 486 / 100 := by
  have h : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
  rw [h, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

private lemma log_32_le : Real.log 32 ≤ 347 / 100 := by
  have h : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
  rw [h, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

private lemma log_mul_u_le {C u : ℝ} (hC : Real.exp 1 ≤ C) (hu : 1 ≤ u) :
    Real.log (C * u) ≤ Real.log C * u := by
  have hC_pos : 0 < C := (Real.exp_pos 1).trans_le hC
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hlogC : 1 ≤ Real.log C := by
    have := Real.log_le_log (Real.exp_pos 1) hC
    rwa [Real.log_exp] at this
  rw [Real.log_mul hC_pos.ne' hu_pos.ne']
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  nlinarith

private lemma log_mul_u_sq_le {C u : ℝ} (hC : Real.exp 2 ≤ C) (hu : 1 ≤ u) :
    (Real.log (C * u)) ^ 2 ≤ (Real.log C) ^ 2 * u := by
  have hC_pos : 0 < C := (Real.exp_pos 2).trans_le hC
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hlogC : 2 ≤ Real.log C := by
    have := Real.log_le_log (Real.exp_pos 2) hC
    rwa [Real.log_exp] at this
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
  have hsqrt_ge : 1 ≤ Real.sqrt u := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hu
  have hlu : Real.log u ≤ 2 * (Real.sqrt u - 1) := by
    have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      rw [Real.log_sqrt hu_pos.le]; ring
    have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
    linarith
  rw [Real.log_mul hC_pos.ne' hu_pos.ne']
  have hlin : Real.log C + Real.log u ≤ Real.log C * Real.sqrt u := by nlinarith
  have hnn : 0 ≤ Real.log C + Real.log u := by
    have : 0 ≤ Real.log u := Real.log_nonneg hu
    linarith
  calc (Real.log C + Real.log u) ^ 2
      ≤ (Real.log C * Real.sqrt u) ^ 2 := pow_le_pow_left₀ hnn hlin 2
    _ = (Real.log C) ^ 2 * (Real.sqrt u) ^ 2 := by ring
    _ = (Real.log C) ^ 2 * u := by rw [Real.sq_sqrt hu_pos.le]

private lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc Real.exp 1 ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 2
    _ ≤ 8 := by norm_num

theorem chebyshev_theta_error_bounds {Q : ℝ} (hQ : 15500 ≤ Q) :
    (∀ x : ℝ, 30 ≤ x → x ≤ Q → chebyshevConst * x - (25 / 1000 : ℝ) * Q ≤ Chebyshev.theta x) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ Q → Chebyshev.theta x ≤ (1106 / 1000 : ℝ) * x + (16 / 1000 : ℝ) * Q) := by
  set u : ℝ := Q / 15500
  have hu : 1 ≤ u := (one_le_div (by norm_num : (0 : ℝ) < 15500)).mpr hQ
  have hQ_eq : Q = 15500 * u := by simp only [u]; ring
  have hQ_pos : 0 < Q := by linarith
  have hsqrt_u : 1 ≤ Real.sqrt u := by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hu
  have hsqrt_le : Real.sqrt u ≤ u := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u)]
  have hc_hi : (6 / 5 : ℝ) * chebyshevConst ≤ 1106 / 1000 := by linarith [chebyshevConst_le_tight]
  have hlogQ1 : Real.log (Q + 1) ≤ (971 / 100 : ℝ) * u := by
    have hle : Q + 1 ≤ 15501 * u := by nlinarith
    calc Real.log (Q + 1) ≤ Real.log (15501 * u) := Real.log_le_log (by positivity) hle
      _ ≤ Real.log 15501 * u := log_mul_u_le (by linarith [Real.exp_one_lt_d9]) hu
      _ ≤ (971 / 100 : ℝ) * u := mul_le_mul_of_nonneg_right log_15501_le (by linarith)
  have hlogQ1_sq : (Real.log (Q + 1)) ^ 2 ≤ (971 / 100 : ℝ) ^ 2 * u := by
    have hle : Q + 1 ≤ 15501 * u := by nlinarith
    have h1 : Real.log (Q + 1) ≤ Real.log (15501 * u) := Real.log_le_log (by positivity) hle
    calc (Real.log (Q + 1)) ^ 2 ≤ (Real.log (15501 * u)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 2
      _ ≤ (Real.log 15501) ^ 2 * u := log_mul_u_sq_le (by linarith [exp_two_le_eight]) hu
      _ ≤ (971 / 100 : ℝ) ^ 2 * u := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) log_15501_le 2) (by linarith)
  have hsqrtQ_le : Q ^ (2 : ℝ)⁻¹ ≤ 125 * Real.sqrt u := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hQ_eq, Real.sqrt_mul (by norm_num)]
    have h125 : Real.sqrt 15500 ≤ 125 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right h125 (Real.sqrt_nonneg u)
  have hcbrtQ_le : Q ^ (3 : ℝ)⁻¹ ≤ 25 * Real.sqrt u := by
    have h3 : (Q ^ (3 : ℝ)⁻¹) ^ 3 ≤ (25 * Real.sqrt u) ^ 3 := by
      rw [← Real.rpow_natCast (Q ^ (3 : ℝ)⁻¹) 3, ← Real.rpow_mul hQ_pos.le]
      norm_num
      have hsu3 : u ≤ (Real.sqrt u) ^ 3 := by
        calc u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ ≤ (Real.sqrt u) ^ 2 * Real.sqrt u := by nlinarith
          _ = (Real.sqrt u) ^ 3 := by ring
      calc Q = 15500 * u := hQ_eq
        _ ≤ 15625 * (Real.sqrt u) ^ 3 := by nlinarith
        _ = (25 * Real.sqrt u) ^ 3 := by ring
    by_contra hlt
    push Not at hlt
    have : (25 * Real.sqrt u) ^ 3 < (Q ^ (3 : ℝ)⁻¹) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  have hpsi_sqrt : Chebyshev.psi (Q ^ (2 : ℝ)⁻¹) ≤
      (1106 / 1000 : ℝ) * (125 * u) + (5 / 2 : ℝ) * (486 / 100 : ℝ) ^ 2 * u := by
    have hle := chebyshev_psi_le (Real.rpow_nonneg hQ_pos.le (2 : ℝ)⁻¹)
    have hlin : (6 / 5 : ℝ) * chebyshevConst * Q ^ (2 : ℝ)⁻¹ ≤ (1106 / 1000 : ℝ) * (125 * u) := by
      have h1 : Q ^ (2 : ℝ)⁻¹ ≤ 125 * u := hsqrtQ_le.trans (by nlinarith)
      exact mul_le_mul hc_hi h1 (Real.rpow_nonneg hQ_pos.le _) (by norm_num)
    have hlog_sq : (Real.log (Q ^ (2 : ℝ)⁻¹ + 1)) ^ 2 ≤ (486 / 100 : ℝ) ^ 2 * u := by
      have hle1 : Q ^ (2 : ℝ)⁻¹ + 1 ≤ 128 * Real.sqrt u := by nlinarith
      have h1 : Real.log (Q ^ (2 : ℝ)⁻¹ + 1) ≤ Real.log (128 * Real.sqrt u) :=
        Real.log_le_log (by positivity) hle1
      have h2 := log_mul_u_le (C := 128) (by linarith [Real.exp_one_lt_d9]) hsqrt_u
      have h3 : Real.log (Q ^ (2 : ℝ)⁻¹ + 1) ≤ (486 / 100 : ℝ) * Real.sqrt u :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_right log_128_le (by positivity)))
      calc (Real.log (Q ^ (2 : ℝ)⁻¹ + 1)) ^ 2
          ≤ ((486 / 100 : ℝ) * Real.sqrt u) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.rpow_nonneg hQ_pos.le (2 : ℝ)⁻¹]))
              h3 2
        _ = (486 / 100 : ℝ) ^ 2 * (Real.sqrt u) ^ 2 := by ring
        _ = (486 / 100 : ℝ) ^ 2 * u := by rw [Real.sq_sqrt (by linarith)]
    linarith
  have hpsi_cbrt : Chebyshev.psi (Q ^ (3 : ℝ)⁻¹) ≤
      (1106 / 1000 : ℝ) * (25 * u) + (5 / 2 : ℝ) * (347 / 100 : ℝ) ^ 2 * u := by
    have hle := chebyshev_psi_le (Real.rpow_nonneg hQ_pos.le (3 : ℝ)⁻¹)
    have hlin : (6 / 5 : ℝ) * chebyshevConst * Q ^ (3 : ℝ)⁻¹ ≤ (1106 / 1000 : ℝ) * (25 * u) := by
      have h1 : Q ^ (3 : ℝ)⁻¹ ≤ 25 * u := hcbrtQ_le.trans (by nlinarith)
      exact mul_le_mul hc_hi h1 (Real.rpow_nonneg hQ_pos.le _) (by norm_num)
    have hlog_sq : (Real.log (Q ^ (3 : ℝ)⁻¹ + 1)) ^ 2 ≤ (347 / 100 : ℝ) ^ 2 * u := by
      have hle1 : Q ^ (3 : ℝ)⁻¹ + 1 ≤ 32 * Real.sqrt u := by nlinarith
      have h1 : Real.log (Q ^ (3 : ℝ)⁻¹ + 1) ≤ Real.log (32 * Real.sqrt u) :=
        Real.log_le_log (by positivity) hle1
      have h2 := log_mul_u_le (C := 32) (by linarith [Real.exp_one_lt_d9]) hsqrt_u
      have h3 : Real.log (Q ^ (3 : ℝ)⁻¹ + 1) ≤ (347 / 100 : ℝ) * Real.sqrt u :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_right log_32_le (by positivity)))
      calc (Real.log (Q ^ (3 : ℝ)⁻¹ + 1)) ^ 2
          ≤ ((347 / 100 : ℝ) * Real.sqrt u) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.rpow_nonneg hQ_pos.le (3 : ℝ)⁻¹]))
              h3 2
        _ = (347 / 100 : ℝ) ^ 2 * (Real.sqrt u) ^ 2 := by ring
        _ = (347 / 100 : ℝ) ^ 2 * u := by rw [Real.sq_sqrt (by linarith)]
    linarith
  refine ⟨?_, ?_⟩
  · intro x hx30 hxQ
    have hpsi := chebyshev_psi_ge hx30
    have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have hx_ge1 : 1 ≤ x := by linarith
    have h53 : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    have h2Q : x ^ (2 : ℝ)⁻¹ ≤ Q ^ (2 : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by linarith) hxQ (by norm_num)
    have h3Q : x ^ (3 : ℝ)⁻¹ ≤ Q ^ (3 : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by linarith) hxQ (by norm_num)
    have hpsi5 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ Chebyshev.psi (Q ^ (3 : ℝ)⁻¹) :=
      Chebyshev.psi_mono (h53.trans h3Q)
    have hpsi3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ Chebyshev.psi (Q ^ (3 : ℝ)⁻¹) :=
      Chebyshev.psi_mono h3Q
    have hpsi2 : Chebyshev.psi (x ^ (2 : ℝ)⁻¹) ≤ Chebyshev.psi (Q ^ (2 : ℝ)⁻¹) :=
      Chebyshev.psi_mono h2Q
    have hlogx : Real.log (x + 1) ≤ Real.log (Q + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    nlinarith
  · intro x hx0 hxQ
    have h1 := (Chebyshev.theta_le_psi x).trans (chebyshev_psi_le hx0)
    have hlogx : Real.log (x + 1) ≤ Real.log (Q + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hsqx : (Real.log (x + 1)) ^ 2 ≤ (Real.log (Q + 1)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogx 2
    have hlin : (6 / 5 : ℝ) * chebyshevConst * x ≤ (1106 / 1000 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hc_hi hx0
    nlinarith

theorem sum_primes_Ioc_eq_theta_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Icc (1 : ℕ) ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), Real.log (p : ℝ) =
      Chebyshev.theta b - Chebyshev.theta a := by
  have hIcc01 : ∀ n : ℕ, (Icc (0 : ℕ) n).filter Nat.Prime = (Icc (1 : ℕ) n).filter Nat.Prime := by
    intro n; ext p; simp only [mem_filter, mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.one_le, h2⟩, hp⟩,
      fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨Nat.zero_le _, h2⟩, hp⟩⟩
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, hIcc01, hIcc01]
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hsplit : (Icc (1 : ℕ) ⌊b⌋₊).filter Nat.Prime =
      (Icc (1 : ℕ) ⌊a⌋₊).filter Nat.Prime ∪
        (Icc (1 : ℕ) ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨hp1, hpb⟩, hpr⟩
      by_cases hpa : a < (p : ℝ)
      · exact Or.inr ⟨⟨hp1, hpb⟩, hpr, hpa⟩
      · push Not at hpa
        exact Or.inl ⟨⟨hp1, (Nat.le_floor_iff ha).mpr hpa⟩, hpr⟩
    · rintro (⟨⟨hp1, hpa⟩, hpr⟩ | ⟨⟨hp1, hpb⟩, hpr, _⟩)
      · exact ⟨⟨hp1, hpa.trans hfl⟩, hpr⟩
      · exact ⟨⟨hp1, hpb⟩, hpr⟩
  have hdisj : Disjoint ((Icc (1 : ℕ) ⌊a⌋₊).filter Nat.Prime)
      ((Icc (1 : ℕ) ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter, mem_Icc] at hp1 hp2
    have hle : (p : ℝ) ≤ a := (Nat.le_floor_iff ha).mp hp1.1.2
    linarith [hp2.2.2]
  have hsum : ∑ p ∈ (Icc (1 : ℕ) ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) =
      (∑ p ∈ (Icc (1 : ℕ) ⌊a⌋₊).filter Nat.Prime, Real.log (p : ℝ)) +
        ∑ p ∈ (Icc (1 : ℕ) ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a < (p : ℝ)), Real.log (p : ℝ) := by
    conv_lhs => rw [hsplit]
    exact sum_union hdisj
  linarith


end TruthMines.Core.NumberTheory.ExplicitPrimeBounds
