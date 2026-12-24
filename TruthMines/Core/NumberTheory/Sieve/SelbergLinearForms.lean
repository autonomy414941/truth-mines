-- SPDX-License-Identifier: Apache-2.0
-- Adapted from google-deepmind/formal-papers (PaperLib, commit 6fbdced1be) for TruthMines.Core.
-- Copyright (c) 2026 The PaperLib contributors. Released under Apache 2.0 license.
-- Modified for Truth Mines to build with Lean and Mathlib v4.35.0.
module

public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.NatDivisors
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds

/-!
# Selberg $\Lambda^2$ Upper-Bound Sieve for One and Two Integer Linear Forms

Adapted from `PaperLib.NumberTheory.Sieve.{Defs, Basic, LinearFormSieve, TwoStepPrime}` and
`PaperLib.NumberTheory.SmoothNumbers.DivisorTotient` (`google-deepmind/formal-papers`, commit
`6fbdced1be`, Apache-2.0) to Lean and Mathlib `v4.35.0`.

Provides:
* Cutoff-$z$ Selberg $\Lambda^2$-sieve minimization on Mathlib's `BoundingSieve`
  (`selbergSum`, `selbergWeight`, `abs_selbergWeight_le_one`, `siftedSum_le_div_selbergSum_add`).
* Simultaneous prime-value sifting for $g$ integer linear forms $L_i(n) = a_i n + b_i$ on
  $[1, \lfloor y \rfloor_+]$ (`linearFormSolutionCount`, `linearFormsPrimeCount`,
  `linearFormsSiftedCount_le_div_selbergSum_add`).
* Unconditional single-linear-form Selberg Brun--Titchmarsh upper bound at arbitrary cutoff
  (`log_add_one_le_div_totient_mul_selbergSum`, `linearFormsPrimeCount_one_le_of_cutoff`).
* Unconditional two-linear-form Selberg $\Lambda^2$ upper bound (`twoLinearFormsPrimeCount_le`)
  with remainder controlled via `sum_pow_cardDistinctFactors_le_self_mul_log_pow`, together with
  finite squarefree Euler-product expansion and $3/2$-power reciprocal telescoping bounds.
-/

public noncomputable section

open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

namespace TruthMines.Core.NumberTheory.Sieve

/-! ### 1. Finite Euler-product expansion and $3/2$-power telescoping bounds -/

/-- Telescoping tail bound `∑_{n=D+1}^M (n √n)⁻¹ ≤ 2 / √D` for every `D ≥ 1` and `M : ℕ`. -/
lemma sum_tail_inv_mul_sqrt_le {D M : ℕ} (hD : 1 ≤ D) :
    ∑ n ∈ Finset.Icc (D + 1) M, ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ ≤ 2 / Real.sqrt (D : ℝ) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ ≤
        2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := fun n hn ↦ by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hn1]
    have hs1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by linarith),
        Real.sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)]
    have hle_sum : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hle_prod : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by linarith)]
    rw [div_sub_div _ _ hs1.ne' hs2.ne', inv_eq_one_div,
      div_le_div_iff₀ (mul_pos (by linarith) hs2) (mul_pos hs1 hs2)]
    have hmul : (n : ℝ) * Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ) - 2 * Real.sqrt ((n : ℝ) - 1)) =
        2 * (n : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by ring
    have hge1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤
        2 * (n : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by
      have hpos_d : 0 < Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by linarith),
          Real.sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)]
      have hmul2 : (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) *
          (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ)) ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
        nlinarith [mul_le_mul hle_sum hle_prod (by positivity) (by positivity)]
      nlinarith
    linarith
  have htel : ∀ M : ℕ, D ≤ M →
      ∑ n ∈ Finset.Icc (D + 1) M, ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ ≤
        2 / Real.sqrt (D : ℝ) - 2 / Real.sqrt (M : ℝ) := by
    intro M hDM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hDm : D ≤ m
      · have heq : Finset.Icc (D + 1) (m + 1) = insert (m + 1) (Finset.Icc (D + 1) m) := by
          ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [heq, Finset.sum_insert (by simp)]
        have hs := hstep (m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        linarith [ih hDm]
      · have : m + 1 = D := by omega
        subst this; simp
  by_cases hDM : D ≤ M
  · exact (htel M hDM).trans (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (M : ℝ))])
  · have : Finset.Icc (D + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity

/-- Telescoping upper bound `∑_{m=2}^M 1 / (m √m) ≤ 2` for every `M : ℕ`. -/
theorem sum_Icc_two_inv_mul_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, 1 / ((m : ℝ) * Real.sqrt m) ≤ 2 := by
  simpa only [one_div, Nat.cast_one, Real.sqrt_one, div_one] using
    sum_tail_inv_mul_sqrt_le (D := 1) (M := M) le_rfl

/-- Finite Euler-product expansion over squarefree divisors of `n ≠ 0`: for any function
`g : ℕ → α` into a commutative semiring,
`∏_{p ∈ n.primeFactors} (1 + g p) = ∑_{d ∈ n.divisors, Squarefree d} ∏_{p ∈ d.primeFactors} g p`. -/
theorem prod_primeFactors_one_add_eq_sum_filter_squarefree {α : Type*} [CommSemiring α]
    (g : ℕ → α) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + g p) =
      ∑ d ∈ n.divisors.filter Squarefree, ∏ p ∈ d.primeFactors, g p := by
  have hnorm : (UniqueFactorizationMonoid.normalizedFactors n).toFinset = n.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  rw [Finset.prod_one_add, Nat.sum_divisors_filter_squarefree hn, hnorm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_powerset] at hs
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp)
  rw [s.prod_val, Function.id_def, Nat.primeFactors_prod hs_prime]

/-- Finite Euler-product expansion over squarefree divisors: for `c : ℝ` and `d ≠ 0`,
`∏_{p ∈ d.primeFactors} (1 + c / p) = ∑_{a ∈ d.divisors, Squarefree a} c^{ω(a)} / a`. -/
theorem prod_primeFactors_one_add_div_eq_sum_filter_squarefree (c : ℝ) {d : ℕ} (hd : d ≠ 0) :
    ∏ p ∈ d.primeFactors, (1 + c / (p : ℝ)) =
      ∑ a ∈ d.divisors.filter Squarefree, c ^ a.primeFactors.card / (a : ℝ) := by
  rw [prod_primeFactors_one_add_eq_sum_filter_squarefree (fun p ↦ c / (p : ℝ)) hd]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2]

private lemma filter_dvd_Icc_eq_image_mul {a : ℕ} (ha : 0 < a) (M : ℕ) :
    (Finset.Icc 1 M).filter (a ∣ ·) = (Finset.Icc 1 (M / a)).image (a * ·) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk1, hkM⟩, m, rfl⟩
    refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le ha).mpr (by simpa [mul_comm] using hkM)⟩, rfl⟩
    by_contra hm0; push Not at hm0; have : m = 0 := by omega
    subst this; simp at hk1
  · rintro ⟨m, ⟨hm1, hmM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos ha hm1, by simpa [mul_comm] using (Nat.le_div_iff_mul_le ha).mp hmM⟩,
      ⟨m, rfl⟩⟩

private lemma sum_Icc_sum_divisors {β : Type*} [AddCommMonoid β] (M : ℕ) (F : ℕ → ℕ → β) :
    ∑ d ∈ Finset.Icc 1 M, ∑ a ∈ d.divisors, F a (d / a) =
      ∑ a ∈ Finset.Icc 1 M, ∑ q ∈ Finset.Icc 1 (M / a), F a q := by
  have h1 : ∀ d ∈ Finset.Icc 1 M,
      ∑ a ∈ d.divisors, F a (d / a) =
        ∑ a ∈ Finset.Icc 1 M, if a ∣ d then F a (d / a) else 0 := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdM⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨had, _⟩ ↦
      ⟨⟨Nat.pos_of_dvd_of_pos had hd1, (Nat.le_of_dvd hd1 had).trans hdM⟩, had⟩,
      fun ⟨_, had⟩ ↦ ⟨had, by omega⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
  rw [← Finset.sum_filter, filter_dvd_Icc_eq_image_mul ha_pos M,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ ha_pos.ne' h)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Nat.mul_div_cancel_left q ha_pos]

open scoped Pointwise in
private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-! ### 2. Cutoff-$z$ Selberg $\Lambda^2$-sieve minimization on `BoundingSieve` -/

/-- Möbius divisor-sum indicator `∑_{d ∣ n} μ(d) = [n = 1]` in `ℝ`. -/
lemma mobius_indicator {n : ℕ} :
    ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  have he : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  exact_mod_cast he

lemma sum_moebius_divisors_dvd_dvd {P l m : ℕ} (hP : Squarefree P) (hm : m ∈ P.divisors) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if m = l then (μ l : ℝ) else 0 := by
  rcases Nat.mem_divisors.mp hm with ⟨hmP, hP0⟩
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hmP
  by_cases hlm : l ∣ m
  · have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hlm
    let q := m / l
    have hmq : l * q = m := Nat.mul_div_cancel' hlm
    have hsub : P.divisors.filter (fun d ↦ l ∣ d ∧ d ∣ m) = q.divisors.image (l * ·) := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      exact ⟨fun ⟨_, hld, hdm⟩ ↦ ⟨d / l, ⟨(mul_dvd_mul_iff_left hl0).mp
        (by rwa [Nat.mul_div_cancel' hld, hmq]), fun hq0 ↦ hm0 (by rw [← hmq, hq0, mul_zero])⟩,
        Nat.mul_div_cancel' hld⟩, fun ⟨k, ⟨hk, _⟩, hlk⟩ ↦ hlk ▸
          ⟨⟨(hmq ▸ mul_dvd_mul_left l hk).trans hmP, hP0⟩, dvd_mul_right l k,
            hmq ▸ mul_dvd_mul_left l hk⟩⟩
    have hmul : ∀ k ∈ q.divisors, (μ (l * k) : ℝ) = (μ l : ℝ) * (μ k : ℝ) := fun k hk ↦ by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (Nat.squarefree_mul_iff.mp ((hP.squarefree_of_dvd hmP).squarefree_of_dvd
          (hmq ▸ mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hk)))).1
    rw [← Finset.sum_filter, hsub, Finset.sum_image fun a _ b _ hab ↦ mul_left_cancel₀ hl0 hab,
      Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    rw [mobius_indicator, mul_ite, mul_one, mul_zero]
    simp [q, Nat.div_eq_iff_eq_mul_left (Nat.pos_of_ne_zero hl0) hlm]
  · rw [ite_eq_right_iff.mpr (by rintro rfl; exact False.elim (hlm dvd_rfl))]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h
      · exact False.elim (hlm (h.1.trans h.2))
      · rfl

/-- Truncated Selberg main-term denominator `S(z) := ∑_{l ∣ P, l ≤ z} g(l)`. -/
@[expose] def selbergSum (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (fun l ↦ l ≤ z), s.selbergTerms l

/-- Optimal cutoff-$z$ Selberg $\Lambda^2$-sieve weight $w_z(d)$. -/
def selbergWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    ((μ d : ℝ) / (s.nu d * selbergSum s z)) *
      ∑ m ∈ s.prodPrimes.divisors.filter (fun m ↦ d ∣ m ∧ m ≤ z), s.selbergTerms m
  else 0

/-- For any `BoundingSieve` `s` and cutoff `z ≥ 1`, `1 ≤ selbergSum s z`. -/
theorem one_le_selbergSum (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : 1 ≤ selbergSum s z := by
  rw [← s.selbergTerms_isMultiplicative.map_one, selbergSum]
  exact Finset.single_le_sum
    (fun l hl ↦ (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le)
    (by simp [s.prodPrimes_ne_zero, hz])

lemma selbergWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    selbergWeight s z 1 = 1 := by
  simp only [selbergWeight, one_dvd, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, s.nu_mult.map_one, one_mul, one_div, true_and]
  exact inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (one_le_selbergSum s hz)).ne'

lemma selbergWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (h : z < d) :
    selbergWeight s z d = 0 := by
  rw [selbergWeight]; split_ifs with hd
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm ↦ ?_)
    rcases Finset.mem_filter.mp hm with ⟨hmP, hdm, _⟩
    have := Nat.le_of_dvd (Nat.pos_of_mem_divisors hmP) hdm; omega
  · rfl

lemma sum_divisors_ite_dvd_nu_mul_selbergWeight (s : BoundingSieve) (z : ℕ) {l : ℕ}
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
      if l ≤ z then (μ l : ℝ) * s.selbergTerms l / selbergSum s z else 0 := by
  have hrew : ∀ d ∈ s.prodPrimes.divisors,
      (if l ∣ d then s.nu d * selbergWeight s z d else 0) =
        ∑ m ∈ s.prodPrimes.divisors.filter (fun m ↦ m ≤ z),
          if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / selbergSum s z else 0 :=
    fun d hd ↦ by
      have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
      have hnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      simp only [selbergWeight, hdP, ↓reduceIte]
      have hcancel : s.nu d * ((μ d : ℝ) / (s.nu d * selbergSum s z)) =
          (μ d : ℝ) / selbergSum s z := by field_simp
      rw [← mul_assoc, hcancel, Finset.mul_sum]
      by_cases hld : l ∣ d
      · simp only [hld, ↓reduceIte, true_and, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hdm : d ∣ m <;> by_cases hmz : m ≤ z <;>
          simp only [hdm, hmz, and_self, and_false, false_and, ↓reduceIte]; ring
      · simp [hld]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ m ∈ s.prodPrimes.divisors.filter (fun m : ℕ ↦ m ≤ z),
      (∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / selbergSum s z else 0) =
      if m = l then (μ l : ℝ) * s.selbergTerms l / selbergSum s z else 0 := fun m hm ↦ by
    have hfac : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m / selbergSum s z else 0) =
          (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) * (s.selbergTerms m / selbergSum s z) :=
      fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul,
      sum_moebius_divisors_dvd_dvd s.prodPrimes_squarefree (Finset.mem_filter.mp hm).1]
    split_ifs with hml
    · subst hml; ring
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp [hl]

lemma mainSum_lambdaSquared_selbergWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergWeight s z)) = (selbergSum s z)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hterm : ∀ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) ^ 2 =
        if l ≤ z then s.selbergTerms l * ((selbergSum s z) ^ 2)⁻¹ else 0 := fun l hl ↦ by
    rw [sum_divisors_ite_dvd_nu_mul_selbergWeight s z hl]
    split_ifs with hlz
    · have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
      have hmu : (μ l : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, ← Int.cast_abs,
          ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hlP),
          Int.cast_one, one_pow]
      have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
      calc (s.selbergTerms l)⁻¹ * ((μ l : ℝ) * s.selbergTerms l / selbergSum s z) ^ 2
          = (s.selbergTerms l)⁻¹ * (1 * (s.selbergTerms l) ^ 2 / (selbergSum s z) ^ 2) := by
            rw [div_pow, mul_pow, hmu]
        _ = s.selbergTerms l * ((selbergSum s z) ^ 2)⁻¹ := by field_simp
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul, ← selbergSum]
  have hS : selbergSum s z ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_selbergSum s hz)).ne'
  field_simp

private lemma sum_filter_dvd_selbergTerms_le_nu_mul_selbergSum (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ m ∈ s.prodPrimes.divisors.filter (fun m ↦ d ∣ m ∧ m ≤ z), s.selbergTerms m) ≤
      s.nu d * selbergSum s z := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  let Q := s.prodPrimes / d
  have hQd : d * Q = s.prodPrimes := Nat.mul_div_cancel' hd
  have hcop_P : d.Coprime Q := (Nat.squarefree_mul_iff.mp (hQd.symm ▸ s.prodPrimes_squarefree)).1
  have hsub : s.prodPrimes.divisors.filter (fun m : ℕ ↦ d ∣ m ∧ m ≤ z) =
      (Q.divisors.filter (fun r : ℕ ↦ d * r ≤ z)).image (d * ·) := by
    ext m; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    exact ⟨fun ⟨⟨hmP, hP0⟩, hdm, hmz⟩ ↦ ⟨m / d, ⟨⟨(mul_dvd_mul_iff_left hd0).mp
      (by rwa [Nat.mul_div_cancel' hdm, hQd]), fun hr0 ↦ hP0 (by rw [← hQd, hr0, mul_zero])⟩,
      by rwa [Nat.mul_div_cancel' hdm]⟩, Nat.mul_div_cancel' hdm⟩, fun ⟨r, ⟨⟨hr, _⟩, hdr⟩, hrm⟩ ↦
        hrm ▸ ⟨⟨hQd ▸ mul_dvd_mul_left d hr, s.prodPrimes_ne_zero⟩, dvd_mul_right d r, hdr⟩⟩
  have hfac : (∑ m ∈ s.prodPrimes.divisors.filter (fun m ↦ d ∣ m ∧ m ≤ z), s.selbergTerms m) =
      s.selbergTerms d * ∑ r ∈ Q.divisors.filter (fun r ↦ d * r ≤ z), s.selbergTerms r := by
    rw [hsub, Finset.sum_image fun a _ b _ hab ↦ mul_left_cancel₀ hd0 hab, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ s.selbergTerms_isMultiplicative.map_mul_of_coprime
      (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes
        (hQd ▸ mul_dvd_mul_left d (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)))).1
  rw [← inv_mul_le_iff₀ (s.nu_pos_of_dvd_prodPrimes hd), hfac, ← mul_assoc, mul_comm (s.nu d)⁻¹,
    ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd, ← Finset.sum_filter,
    Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
      ↑(d.divisors ×ˢ (Q.divisors.filter (fun r : ℕ ↦ d * r ≤ z))) := fun x hx y hy hxy ↦ by
    dsimp only at hxy
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
    have hgcd : ∀ {a b : ℕ}, a ∈ d.divisors → b ∈ Q.divisors.filter (fun r ↦ d * r ≤ z) →
        a = d.gcd (a * b) := fun ha hb ↦ by
      rw [(hcop_P.coprime_dvd_right
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)).symm.gcd_mul_right_cancel_right,
        Nat.gcd_eq_right (Nat.dvd_of_mem_divisors ha)]
    have hx1_eq : x.1 = y.1 := by rw [hgcd hx1 hx2, hgcd hy1 hy2, hxy]
    exact Prod.ext hx1_eq (mul_left_cancel₀ (Nat.pos_of_mem_divisors hx1).ne' (hx1_eq ▸ hxy))
  rw [Finset.sum_congr rfl fun x hx ↦ (s.selbergTerms_isMultiplicative.map_mul_of_coprime
    ((hcop_P.coprime_dvd_left
      (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).1))).symm,
    ← Finset.sum_image hinj, selbergSum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l hl _ ↦
    (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le
  rcases Finset.mem_image.mp hl with ⟨⟨k, r⟩, hkr, rfl⟩
  rcases Finset.mem_product.mp hkr with ⟨hk, hr⟩
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hQd ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors hk)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1), s.prodPrimes_ne_zero⟩,
    (Nat.mul_le_mul_right r (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0)
      (Nat.dvd_of_mem_divisors hk))).trans (Finset.mem_filter.mp hr).2⟩

/-- Uniform bound `|selbergWeight s z d| ≤ 1` for all `z, d : ℕ`. -/
theorem abs_selbergWeight_le_one (s : BoundingSieve) (z d : ℕ) : |selbergWeight s z d| ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [selbergWeight, s.prodPrimes_ne_zero]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [selbergWeight_eq_zero_of_lt s (Nat.pos_of_ne_zero hd0), abs_zero]; exact zero_le_one
  rw [selbergWeight]
  split_ifs with hd
  · have hnu : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd
    have hS : 0 < selbergSum s z :=
      lt_of_lt_of_le zero_lt_one (one_le_selbergSum s (Nat.one_le_iff_ne_zero.mpr hz0))
    have hsum_nn : 0 ≤ ∑ m ∈ s.prodPrimes.divisors.filter (fun m ↦ d ∣ m ∧ m ≤ z),
        s.selbergTerms m :=
      Finset.sum_nonneg fun m hm ↦
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hnu hS), abs_of_nonneg hsum_nn]
    have hmu : |(μ d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs,
        ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd),
        Int.cast_one]
    have hpart := sum_filter_dvd_selbergTerms_le_nu_mul_selbergSum s z hd
    calc |(μ d : ℝ)| / (s.nu d * selbergSum s z) *
          ∑ m ∈ s.prodPrimes.divisors.filter (fun m ↦ d ∣ m ∧ m ≤ z), s.selbergTerms m
        ≤ 1 / (s.nu d * selbergSum s z) * (s.nu d * selbergSum s z) := by gcongr
      _ = 1 := one_div_mul_cancel (mul_pos hnu hS).ne'
  · simp

/-- Weighted Selberg $\Lambda^2$ upper bound for arbitrary weights `w` with `w 1 = 1` and
`w d = 0` for `d > z`. -/
theorem siftedSum_le_mainSum_add_weighted (s : BoundingSieve) {w : ℕ → ℝ} {z : ℕ}
    (hw1 : w 1 = 1) (hw_supp : ∀ d, z < d → w d = 0) :
    s.siftedSum ≤ s.totalMass * s.mainSum (BoundingSieve.lambdaSquared w) +
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z),
          |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| := by
  have hmain := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared w hw1)
  refine hmain.trans (add_le_add_right ?_ _)
  rw [BoundingSieve.errSum]
  have herr_term : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
        ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d₁ ↦ d₁ ≤ z),
          ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d₂ ↦ d₂ ≤ z),
            if d = d₁.lcm d₂ then |w d₁| * |w d₂| * |s.rem (d₁.lcm d₂)| else 0 := fun d hd ↦ by
    have htri : |BoundingSieve.lambdaSquared w d| ≤
        ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
          if d₁ ≤ z ∧ d₂ ≤ z ∧ d = d₁.lcm d₂ then |w d₁| * |w d₂| else 0 := by
      rw [BoundingSieve.lambdaSquared]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ ↦ ?_)
      by_cases hlcm : d = d₁.lcm d₂
      · by_cases h1 : d₁ ≤ z
        · by_cases h2 : d₂ ≤ z
          · simp [hlcm, h1, h2, abs_mul]
          · simp [hlcm, h1, h2, hw_supp d₂ (not_le.mp h2)]
        · simp [hlcm, h1, hw_supp d₁ (not_le.mp h1)]
      · simp [hlcm]
    refine (mul_le_mul_of_nonneg_right htri (abs_nonneg _)).trans ?_
    have hdP := Nat.mem_divisors.mp hd
    simp_rw [Finset.sum_mul, ite_mul, zero_mul, ← Nat.divisors_filter_dvd_of_dvd hdP.2 hdP.1,
      Finset.sum_filter]
    refine le_of_eq (Finset.sum_congr rfl fun d₁ _ ↦ ?_)
    by_cases hd₁ : d₁ ∣ d <;> by_cases h1z : d₁ ≤ z <;> simp only [hd₁, h1z, ↓reduceIte]
    · exact Finset.sum_congr rfl fun d₂ _ ↦ by
        rcases eq_or_ne d (d₁.lcm d₂) with rfl | hlcm
        · simp [Nat.dvd_lcm_right]
        · simp [hlcm]
    · exact Finset.sum_eq_zero fun d₂ _ ↦ by
        rcases eq_or_ne d (d₁.lcm d₂) with rfl | hlcm <;> simp [*]
    · exact (Finset.sum_eq_zero fun d₂ _ ↦ by
        by_cases hlcm : d = d₁.lcm d₂
        · exact False.elim (hd₁ (hlcm ▸ Nat.dvd_lcm_left d₁ d₂))
        · simp [hlcm]).symm
  refine (Finset.sum_le_sum herr_term).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d₂ hd₂ ↦ Finset.sum_ite_eq_of_mem' s.prodPrimes.divisors
    (d₁.lcm d₂) _ (Nat.mem_divisors.mpr ⟨Nat.lcm_dvd
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1), s.prodPrimes_ne_zero⟩)

/-- Fundamental Selberg $\Lambda^2$-sieve upper bound for any `BoundingSieve` `s` and `z ≥ 1`. -/
theorem siftedSum_le_div_selbergSum_add (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / selbergSum s z +
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun d ↦ d ≤ z), |s.rem (d₁.lcm d₂)| := by
  have h := siftedSum_le_mainSum_add_weighted s (selbergWeight_one s hz)
    (fun _ hd ↦ selbergWeight_eq_zero_of_lt s hd)
  rw [mainSum_lambdaSquared_selbergWeight s hz, ← div_eq_mul_inv] at h
  refine h.trans (add_le_add_right (Finset.sum_le_sum fun d₁ _ ↦ Finset.sum_le_sum fun d₂ _ ↦ ?_) _)
  have h1 := abs_selbergWeight_le_one s z d₁
  have h2 := abs_selbergWeight_le_one s z d₂
  have hm : |selbergWeight s z d₁| * |selbergWeight s z d₂| ≤ 1 := by
    nlinarith [abs_nonneg (selbergWeight s z d₁)]
  nlinarith [abs_nonneg (s.rem (d₁.lcm d₂))]

/-! ### 3. Simultaneous $g$-linear-form sifting on $[1, \lfloor y \rfloor_+]$ -/

/-- Local congruence solution count `ρ(m)` in `[0, m)` for `∏_i (a_i n + b_i) ≡ 0 (mod m)`. -/
@[expose] def linearFormSolutionCount (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card

/-- `ρ(m)` counts the roots of `∏_i (a_i x + b_i)` in `ZMod m`. -/
lemma linearFormSolutionCount_eq_card_zmod (g : ℕ) (a b : Fin g → ℤ) (m : ℕ) [NeZero m] :
    linearFormSolutionCount g a b m = (Finset.univ.filter
      fun x : ZMod m ↦ ∏ i : Fin g, ((a i : ZMod m) * x + (b i : ZMod m)) = 0).card := by
  rw [linearFormSolutionCount]
  refine Finset.card_bij (fun n _ ↦ (n : ZMod m)) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) ?_
  · simp only [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn; simpa using hn.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hn₁.1, ZMod.val_natCast_of_lt hn₂.1] at hval
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_range, ZMod.val_lt, true_and,
      ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [ZMod.natCast_zmod_val] using hx

/-- Chinese Remainder Theorem multiplicativity `ρ(m k) = ρ(m) ρ(k)` for coprime `m, k`. -/
theorem linearFormSolutionCount_mul_of_coprime (g : ℕ) (a b : Fin g → ℤ) {m k : ℕ}
    (hcop : m.Coprime k) : linearFormSolutionCount g a b (m * k) =
      linearFormSolutionCount g a b m * linearFormSolutionCount g a b k := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp [linearFormSolutionCount]
  rcases eq_or_ne k 0 with rfl | hk0; · simp [linearFormSolutionCount]
  have : NeZero m := ⟨hm0⟩; have : NeZero k := ⟨hk0⟩
  have : NeZero (m * k) := ⟨mul_ne_zero hm0 hk0⟩
  rw [linearFormSolutionCount_eq_card_zmod, linearFormSolutionCount_eq_card_zmod,
    linearFormSolutionCount_eq_card_zmod, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  have hiff : ∀ x : ZMod (m * k),
      (∏ i : Fin g, ((a i : ZMod (m * k)) * x + (b i : ZMod (m * k))) = 0) ↔
        (∏ i : Fin g, ((a i : ZMod m) * (e x).1 + (b i : ZMod m)) = 0) ∧
          (∏ i : Fin g, ((a i : ZMod k) * (e x).2 + (b i : ZMod k)) = 0) := fun x ↦ by
    let P0 := ∏ i : Fin g, ((a i : ZMod (m * k)) * x + (b i : ZMod (m * k)))
    have h0 : P0 = 0 ↔ ((RingHom.fst _ _).comp e.toRingHom) P0 = 0 ∧
        ((RingHom.snd _ _).comp e.toRingHom) P0 = 0 :=
      ⟨fun h ↦ by simp [h], fun ⟨h1, h2⟩ ↦ e.injective (by rw [map_zero]; exact Prod.ext h1 h2)⟩
    simpa [P0, e, map_prod] using h0
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ by simpa [hiff x] using hx)
    (fun _ _ _ _ h ↦ e.injective h) fun ⟨y, z⟩ hyz ↦ ⟨e.symm (y, z), ?_, e.apply_symm_apply _⟩
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
  rwa [hiff, e.apply_symm_apply]

/-- Integers `n ∈ [1, ⌊y⌋₊]` where every `a_i n + b_i` is a positive prime. -/
def linearFormsPrimeFinset (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : Finset ℕ := by
  classical exact (Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ ∀ i, ∃ q : ℕ, q.Prime ∧ a i * ↑n + b i = ↑q

@[simp] lemma mem_linearFormsPrimeFinset_iff {g : ℕ} {a b : Fin g → ℤ} {y : ℝ} {n : ℕ} :
    n ∈ linearFormsPrimeFinset g a b y ↔
      (1 ≤ n ∧ n ≤ ⌊y⌋₊) ∧ ∀ i : Fin g, ∃ q : ℕ, q.Prime ∧ a i * ↑n + b i = ↑q := by
  rw [linearFormsPrimeFinset]; classical simp

/-- Integer-argument simultaneous prime count `N(g, a, b; y)`. -/
@[expose] def linearFormsPrimeCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) : ℕ :=
  (linearFormsPrimeFinset g a b y).card

private def linearFormsCongruenceCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (m : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0).card

/-- Sifted count `S(A_{a,b}(y), P)` on `[1, ⌊y⌋₊]`. -/
@[expose] def linearFormsSiftedCount (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)).natAbs.gcd P = 1).card

private lemma prod_emod_eq_zero_mod (g : ℕ) (a b : Fin g → ℤ) (m n : ℕ) :
    ((∏ i : Fin g, (a i * ↑(n % m) + b i)) % ↑m = 0) ↔
      ((∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0) := by
  simp only [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp

private lemma mul_linearFormSolutionCount_le_linearFormsCongruenceCount (g : ℕ) (a b : Fin g → ℤ)
    (y : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (⌊y⌋₊ / m) * linearFormSolutionCount g a b m ≤ linearFormsCongruenceCount g a b y m := by
  rw [linearFormsCongruenceCount, linearFormSolutionCount,
    ← Finset.card_range (⌊y⌋₊ / m), ← Finset.card_product]
  have hmod : ∀ q r, r < m → (q * m + if r = 0 then m else r) % m = r := fun q r hr ↦ by
    rcases eq_or_ne r 0 with rfl | hr0 <;> simp [*, Nat.mod_eq_of_lt hr]
  refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1 * m + if p.2 = 0 then m else p.2)
    (fun ⟨q, r⟩ hqr ↦ ?_) fun ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq ↦ ?_
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      Finset.mem_Icc] at hqr ⊢
    have hqm := (Nat.mul_le_mul_right m hqr.1).trans (Nat.div_mul_le_self ⌊y⌋₊ m)
    have hr_le : (if r = 0 then m else r) ≤ m := by split_ifs <;> omega
    have hr_pos : 1 ≤ (if r = 0 then m else r) := by split_ifs <;> omega
    refine ⟨⟨by omega, by nlinarith⟩, (prod_emod_eq_zero_mod g a b m _).mp ?_⟩
    rw [hmod q r hqr.2.1]; exact hqr.2.2
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h₁ h₂
    dsimp only at heq
    have hr : r₁ = r₂ := by rw [← hmod q₁ r₁ h₁.2.1, heq, hmod q₂ r₂ h₂.2.1]
    subst hr; exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel heq)) rfl

private lemma linearFormsCongruenceCount_le_nat (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    linearFormsCongruenceCount g a b y m ≤ (⌊y⌋₊ / m + 1) * linearFormSolutionCount g a b m := by
  rw [linearFormsCongruenceCount, linearFormSolutionCount,
    ← Finset.card_range (⌊y⌋₊ / m + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun n ↦ (n / m, n % m)) (fun n hn ↦ ?_)
    fun n₁ _ n₂ _ h ↦ ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
      Finset.mem_range] at hn ⊢
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2), Nat.mod_lt n hm,
      (prod_emod_eq_zero_mod g a b m n).mpr hn.2⟩
  · rw [Prod.mk.injEq] at h; rw [← Nat.div_add_mod n₁ m, h.1, h.2, Nat.div_add_mod n₂ m]

private lemma abs_linearFormsCongruenceCount_sub_le (g : ℕ) (a b : Fin g → ℤ) {y : ℝ} (hy : 0 ≤ y)
    {m : ℕ} (hm : 1 ≤ m) : |(linearFormsCongruenceCount g a b y m : ℝ) -
      (y / (m : ℝ)) * (linearFormSolutionCount g a b m : ℝ)| ≤ linearFormSolutionCount g a b m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlow : ((⌊y⌋₊ / m : ℕ) : ℝ) * linearFormSolutionCount g a b m ≤
      linearFormsCongruenceCount g a b y m := by
    exact_mod_cast mul_linearFormSolutionCount_le_linearFormsCongruenceCount g a b y hm
  have hhigh : (linearFormsCongruenceCount g a b y m : ℝ) ≤
      (((⌊y⌋₊ / m : ℕ) : ℝ) + 1) * linearFormSolutionCount g a b m := by
    exact_mod_cast linearFormsCongruenceCount_le_nat g a b y hm
  have hy_low : ((⌊y⌋₊ / m : ℕ) : ℝ) ≤ y / m := (le_div_iff₀ hm_pos).mpr <|
    (by exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ m : ((⌊y⌋₊ / m : ℕ) : ℝ) * m ≤ ⌊y⌋₊).trans
      (Nat.floor_le hy)
  have hy_high : y / m ≤ ((⌊y⌋₊ / m : ℕ) : ℝ) + 1 := (div_le_iff₀ hm_pos).mpr <| by
    have hle_m : (⌊y⌋₊ : ℝ) + 1 ≤ (((⌊y⌋₊ / m + 1) * m : ℕ) : ℝ) := by
      exact_mod_cast (by rw [add_mul, one_mul, mul_comm]; exact Nat.lt_mul_div_succ ⌊y⌋₊ hm)
    push_cast at hle_m; linarith [Nat.lt_floor_add_one y]
  have hnn : (0 : ℝ) ≤ linearFormSolutionCount g a b m := Nat.cast_nonneg _
  rw [abs_le]; constructor <;>
    linarith [mul_le_mul_of_nonneg_right hy_low hnn, mul_le_mul_of_nonneg_right hy_high hnn]

private def linearFormNu (g : ℕ) (a b : Fin g → ℤ) : ArithmeticFunction ℝ where
  toFun d := if d = 0 then (0 : ℝ) else ↑(linearFormSolutionCount g a b d) / ↑d
  map_zero' := rfl

private lemma isMultiplicative_linearFormNu (g : ℕ) (a b : Fin g → ℤ) :
    (linearFormNu g a b).IsMultiplicative := by
  refine ⟨by simp [linearFormNu, linearFormSolutionCount], fun {m k} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp [linearFormNu]
  rcases eq_or_ne k 0 with rfl | hk0; · simp [linearFormNu]
  simp only [linearFormNu, ArithmeticFunction.coe_mk, hm0, hk0, mul_ne_zero hm0 hk0, ↓reduceIte,
    linearFormSolutionCount_mul_of_coprime g a b hcop, Nat.cast_mul]; field_simp

/-- Pushed-forward `BoundingSieve` for `g` integer linear forms on `[1, ⌊y⌋₊]`. -/
def linearFormsBoundingSieve (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) : BoundingSieve where
  support := (Finset.Icc 1 ⌊y⌋₊).image fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights m :=
    (((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs = m).card : ℝ)
  weights_nonneg _ := Nat.cast_nonneg _
  totalMass := max y 0
  nu := linearFormNu g a b
  nu_mult := isMultiplicative_linearFormNu g a b
  nu_pos_of_prime p hp hpP := by
    simp only [linearFormNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    exact div_pos (by exact_mod_cast hpos p hp hpP) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hpP := by
    simp only [linearFormNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
    rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hlt p hp hpP

/-- The sifting primes of the linear-forms sieve are the prime factors of `P`. -/
lemma linearFormsBoundingSieve_prodPrimes (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).prodPrimes = P := by
  rfl

/-- The approximate unsifted mass of the existing linear-forms sieve. -/
lemma linearFormsBoundingSieve_totalMass (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).totalMass = max y 0 := by rfl

/-- The density of the linear-forms sieve at `d ≠ 0` is `ρ(d) / d`. -/
lemma linearFormsBoundingSieve_nu_apply (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) {d : ℕ} (hd : d ≠ 0) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).nu d =
      (linearFormSolutionCount g a b d : ℝ) / d := by
  simp [linearFormsBoundingSieve, linearFormNu, hd]

/-- The total mass of the linear-forms sieve is `max y 0`. -/
lemma linearFormsBoundingSieve_totalMass (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).totalMass = max y 0 := by
  simp [linearFormsBoundingSieve]

private lemma sum_filter_image_card_eq (s : Finset ℕ) (F : ℕ → ℕ) (Q : ℕ → Prop)
    [DecidablePred Q] :
    ∑ m ∈ (s.image F).filter Q, ((s.filter fun n ↦ F n = m).card : ℝ) =
      ((s.filter fun n ↦ Q (F n)).card : ℝ) := by
  let A : Finset ℕ := s.filter fun n ↦ Q (F n)
  rw [Finset.card_eq_sum_card_image F A, Nat.cast_sum, show (s.image F).filter Q = A.image F by
    ext m; simp only [A, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨n, hn, hFn⟩, hQ⟩ ↦ ⟨n, ⟨hn, hFn ▸ hQ⟩, hFn⟩,
      fun ⟨n, ⟨hn, hQ⟩, hFn⟩ ↦ ⟨⟨n, hn, hFn⟩, hFn ▸ hQ⟩⟩]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨n₀, hn₀, hFn₀⟩ := Finset.mem_image.mp hm
  have hQ₀ : Q (F n₀) := (Finset.mem_filter.mp hn₀).2
  congr 1; congr 1; ext n; simp only [A, Finset.mem_filter]
  exact ⟨fun ⟨hn, hFn⟩ ↦ ⟨⟨hn, hFn ▸ hFn₀ ▸ hQ₀⟩, hFn⟩, fun ⟨⟨hn, _⟩, hFn⟩ ↦ ⟨hn, hFn⟩⟩

lemma linearFormsBoundingSieve_siftedSum (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) :
    (linearFormsBoundingSieve g a b y P hP hpos hlt).siftedSum =
      (linearFormsSiftedCount g a b y P : ℝ) := by
  rw [BoundingSieve.siftedSum, ← Finset.sum_filter]
  change ∑ m ∈ ((Finset.Icc 1 ⌊y⌋₊).image fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs).filter
      (Nat.Coprime P),
    (((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs = m).card : ℝ) =
    (((Finset.Icc 1 ⌊y⌋₊).filter
      fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)).natAbs.gcd P = 1).card : ℝ)
  rw [sum_filter_image_card_eq]
  congr 2; ext n; simp [Nat.Coprime, Nat.gcd_comm]

lemma abs_linearFormsBoundingSieve_rem_le (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) {d : ℕ} (hd : 1 ≤ d) :
    |(linearFormsBoundingSieve g a b y P hP hpos hlt).rem d| ≤
      (linearFormSolutionCount g a b d : ℝ) := by
  rw [BoundingSieve.rem, BoundingSieve.multSum, ← Finset.sum_filter]
  have hd0 : d ≠ 0 := by omega
  change |∑ m ∈ ((Finset.Icc 1 ⌊y⌋₊).image fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs).filter
        (d ∣ ·),
      (((Finset.Icc 1 ⌊y⌋₊).filter fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs = m).card : ℝ) -
      (if d = 0 then (0 : ℝ) else ↑(linearFormSolutionCount g a b d) / ↑d) * max y 0| ≤
    (linearFormSolutionCount g a b d : ℝ)
  simp only [hd0, ↓reduceIte]
  rw [sum_filter_image_card_eq]
  have hcong : ((Finset.Icc 1 ⌊y⌋₊).filter
      fun n : ℕ ↦ d ∣ (∏ i : Fin g, (a i * ↑n + b i)).natAbs).card =
      linearFormsCongruenceCount g a b (max y 0) d := by
    rw [linearFormsCongruenceCount]
    have hfl : ⌊y⌋₊ = ⌊max y 0⌋₊ := by
      by_cases hy : 0 ≤ y
      · rw [max_eq_left hy]
      · rw [max_eq_right (not_le.mp hy).le, Nat.floor_of_nonpos (not_le.mp hy).le, Nat.floor_zero]
    rw [hfl]; congr 1; ext n
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _; rw [← Int.natCast_dvd, Int.dvd_iff_emod_eq_zero]
  rw [hcong, show ((linearFormSolutionCount g a b d : ℝ) / (d : ℝ)) * max y 0 =
      (max y 0 / (d : ℝ)) * (linearFormSolutionCount g a b d : ℝ) by ring]
  exact abs_linearFormsCongruenceCount_sub_le g a b (le_max_right y 0) hd

private lemma nat_prime_dvd_natAbs_prod {ι : Type*} {s : Finset ι} {f : ι → ℤ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ (∏ i ∈ s, f i).natAbs) : ∃ i ∈ s, p ∣ (f i).natAbs := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [hp.not_dvd_one] at hdvd
  | cons a t _ ih =>
    rw [Finset.prod_cons, Int.natAbs_mul] at hdvd
    exact (hp.dvd_mul.mp hdvd).elim (⟨a, Finset.mem_cons_self a t, ·⟩)
      fun h ↦ let ⟨b, hb, hbp⟩ := ih h; ⟨b, Finset.mem_cons_of_mem hb, hbp⟩

/-- Sifting-product reduction `N(g, a, b; y) ≤ g z + S(A_{a,b}(y), P)` when every prime factor of
`P` is at most `z` and `a_i ≠ 0`. -/
theorem linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le (g : ℕ) {a b : Fin g → ℤ}
    (ha : ∀ i : Fin g, a i ≠ 0) (y : ℝ) {z P : ℕ} (hP : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ z) :
    linearFormsPrimeCount g a b y ≤ g * z + linearFormsSiftedCount g a b y P := by
  classical
  let B := (linearFormsPrimeFinset g a b y).filter
    fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs.gcd P ≠ 1
  refine (Finset.card_le_card (t := B ∪ (Finset.Icc 1 ⌊y⌋₊).filter
      (fun n : ℕ ↦ (∏ i, (a i * ↑n + b i)).natAbs.gcd P = 1)) fun n hn ↦ ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  · simp only [B, Finset.mem_union, Finset.mem_filter]
    exact if h : (∏ i, (a i * ↑n + b i)).natAbs.gcd P = 1
      then Or.inr ⟨Finset.mem_Icc.mpr (mem_linearFormsPrimeFinset_iff.mp hn).1, h⟩
      else Or.inl ⟨hn, h⟩
  · refine (Finset.card_le_card (t := Finset.univ.biUnion fun i : Fin g ↦
        (linearFormsPrimeFinset g a b y).filter (fun n : ℕ ↦ (a i * ↑n + b i).natAbs ∈
          Finset.Icc 1 z)) fun n hn ↦ ?_).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum
        (g := fun _ ↦ z) fun i _ ↦ ?_).trans (by simp)))
    · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (Finset.mem_filter.mp hn).2
      obtain ⟨i, _, hi⟩ := nat_prime_dvd_natAbs_prod hp (hp_dvd.trans (Nat.gcd_dvd_left _ _))
      obtain ⟨q, hq, hqi⟩ := (mem_linearFormsPrimeFinset_iff.mp (Finset.mem_filter.mp hn).1).2 i
      have hpq := ((hq.dvd_iff_eq hp.ne_one).mp (by rwa [hqi, Int.natAbs_natCast] at hi)).symm
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hn).1, Finset.mem_Icc.mpr ?_⟩⟩
      rw [hqi, Int.natAbs_natCast, ← hpq]
      exact ⟨hp.pos, hP p hp (hp_dvd.trans (Nat.gcd_dvd_right _ _))⟩
    · refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 z)
        (fun n : ℕ ↦ (a i * ↑n + b i).natAbs)
        (fun n hn ↦ (Finset.mem_filter.mp hn).2) fun n₁ hn₁ n₂ hn₂ heq ↦ ?_).trans
        (by simp : (Finset.Icc 1 z).card ≤ z)
      obtain ⟨q₁, _, hq₁⟩ := (mem_linearFormsPrimeFinset_iff.mp (Finset.mem_filter.mp hn₁).1).2 i
      obtain ⟨q₂, _, hq₂⟩ := (mem_linearFormsPrimeFinset_iff.mp (Finset.mem_filter.mp hn₂).1).2 i
      dsimp only at heq; rw [hq₁, hq₂, Int.natAbs_natCast, Int.natAbs_natCast] at heq; subst heq
      exact Int.ofNat_inj.mp (mul_left_cancel₀ (ha i) (by linarith))

/-- Unconditional Selberg $\Lambda^2$-sieve upper bound for `g` integer linear forms (`z ≥ 1`). -/
theorem linearFormsSiftedCount_le_div_selbergSum_add (g : ℕ) (a b : Fin g → ℤ) (y : ℝ) (P : ℕ)
    (hP : Squarefree P) (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < linearFormSolutionCount g a b p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → linearFormSolutionCount g a b p < p) {z : ℕ} (hz : 1 ≤ z) :
    (linearFormsSiftedCount g a b y P : ℝ) ≤
      max y 0 / selbergSum (linearFormsBoundingSieve g a b y P hP hpos hlt) z +
        ∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
            (linearFormSolutionCount g a b (d₁.lcm d₂) : ℝ) := by
  have hmain := siftedSum_le_div_selbergSum_add
    (linearFormsBoundingSieve g a b y P hP hpos hlt) hz
  rw [linearFormsBoundingSieve_siftedSum] at hmain
  dsimp only [linearFormsBoundingSieve] at hmain
  exact hmain.trans (add_le_add_right (Finset.sum_le_sum fun d₁ hd₁ ↦
    Finset.sum_le_sum fun d₂ hd₂ ↦ abs_linearFormsBoundingSieve_rem_le g a b y P hP hpos hlt
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero (Nat.lcm_dvd
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1))))) _)

/-! ### 4. Single-linear-form Selberg Brun--Titchmarsh bounds -/

lemma sum_inv_primeFactors_subset_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    (∑ u ∈ (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ S), (u : ℝ)⁻¹) ≤
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  let F : (∀ p ∈ S, ℕ) → ℕ := fun f ↦ ∏ p ∈ S.attach, p.1 ^ f p.1 p.2
  have hsub : (Finset.Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ S) ⊆
      (S.pi fun _ ↦ Finset.range (z + 1)).image F := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨huIcc, huS⟩
    rcases Finset.mem_Icc.mp huIcc with ⟨hu1, huz⟩
    refine Finset.mem_image.mpr ⟨fun p _ ↦ u.factorization p, Finset.mem_pi.mpr fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (((Nat.lt_pow_self (hS p hp).one_lt).le.trans
        (Nat.le_of_dvd hu1 (Nat.ordProj_dvd u p))).trans huz)), ?_⟩
    dsimp [F]; rw [Finset.prod_attach S (fun p ↦ p ^ u.factorization p),
      ← Finset.prod_subset huS fun p _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]]
    exact (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    ((Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity).trans ?_)
  rw [show (∑ f ∈ S.pi fun _ ↦ Finset.range (z + 1), (F f : ℝ)⁻¹) =
      ∏ p ∈ S, ∑ e ∈ Finset.range (z + 1), ((p : ℝ)⁻¹) ^ e by
    rw [Finset.prod_sum]; exact Finset.sum_congr rfl fun f _ ↦ by
      dsimp [F]; rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.cast_pow, inv_pow]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (hS p hp).one_lt)
  rw [geom_sum_eq hlt.ne, show (((p : ℝ)⁻¹) ^ (z + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
    (1 - ((p : ℝ)⁻¹) ^ (z + 1)) / (1 - (p : ℝ)⁻¹) by
      rw [div_eq_div_iff (sub_ne_zero.mpr hlt.ne) (sub_ne_zero.mpr hlt.ne')]; ring,
    inv_eq_one_div (1 - (p : ℝ)⁻¹)]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) (sub_nonneg.mpr hlt.le)

/-- A single form `q n + a` has exactly one root modulo `m` when `m` is coprime to `q`. -/
lemma linearFormSolutionCount_one_eq_one_of_coprime {q m : ℕ} (hm : 1 ≤ m)
    (hcop : m.Coprime q) (a : ℤ) :
    linearFormSolutionCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) m = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime q hcop.symm
  have hu : (u : ZMod m) = (q : ZMod m) := ZMod.coe_unitOfCoprime q hcop.symm
  rw [show (Finset.univ.filter
      fun x : ZMod m ↦ ∏ i : Fin 1, (((q : ℤ) : ZMod m) * x + (a : ZMod m)) = 0) =
      {-(↑u⁻¹ * (a : ZMod m))} by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.prod_univ_one,
      Int.cast_natCast, Finset.mem_singleton, ← hu]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ by rw [mul_neg, ← mul_assoc, Units.mul_inv, one_mul,
      neg_add_cancel]⟩
    have hmul : (↑u⁻¹ : ZMod m) * ((u : ZMod m) * x + (a : ZMod m)) = 0 := by rw [hx, mul_zero]
    rwa [mul_add, ← mul_assoc, Units.inv_mul, one_mul, add_eq_zero_iff_eq_neg] at hmul,
    Finset.card_singleton]

private lemma prod_primeFactors_inv_one_sub_inv_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, ((1 : ℝ) - 1 / ↑p)⁻¹) = ↑q / ↑q.totient := by
  have htot : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, ((1 : ℝ) - 1 / ↑p) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [Finset.prod_inv_distrib, inv_eq_one_div, div_eq_div_iff
    (right_ne_zero_of_mul (htot ▸ htot_pos.ne')) htot_pos.ne', htot, one_mul, mul_comm]

/-- Harmonic lower bound `log(z + 1) ≤ (q / φ(q)) * selbergSum` for a single linear form. -/
theorem log_add_one_le_div_totient_mul_selbergSum {q : ℕ} (hq : 1 ≤ q) (a : ℤ) (y : ℝ) {P : ℕ}
    (hP : Squarefree P) (hcop_P : P.Coprime q)
    (hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p)
    (hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p < p)
    {z : ℕ} (hPz : ∀ p, p.Prime → p ≤ z → ¬ p ∣ q → p ∣ P) :
    Real.log ((z : ℝ) + 1) ≤ ((q : ℝ) / (q.totient : ℝ)) *
      selbergSum (linearFormsBoundingSieve 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P hP hpos hlt) z := by
  classical
  let s := linearFormsBoundingSieve 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) y P hP hpos hlt
  have hlog_inv : Real.log ((z : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 z, (m : ℝ)⁻¹ := by
    simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_sum_inv z
  refine hlog_inv.trans ?_
  let L : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors \ q.primeFactors, p
  have hL_mem : ∀ m ∈ Finset.Icc 1 z, L m ∈ P.divisors.filter (· ≤ z) ∧ L m ∣ m ∧
      (m / L m).primeFactors ⊆ q.primeFactors ∪ (L m).primeFactors := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmz⟩
    have hLm : L m ∣ m := (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans
      (Nat.prod_primeFactors_dvd m)
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id
      fun p hp ↦ ?_).trans (Nat.prod_primeFactors_dvd P), hP.ne_zero⟩,
      (Nat.le_of_dvd hm1 hLm).trans hmz⟩, hLm, fun p hp ↦ ?_⟩
    · rcases Finset.mem_sdiff.mp hp with ⟨hpm, hpq⟩; have hp' := Nat.prime_of_mem_primeFactors hpm
      exact Nat.mem_primeFactors.mpr ⟨hp', hPz p hp' ((Nat.le_of_dvd hm1
        (Nat.dvd_of_mem_primeFactors hpm)).trans hmz) fun hd ↦ hpq
          (Nat.mem_primeFactors.mpr ⟨hp', hd, by omega⟩), hP.ne_zero⟩
    · have hpm := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hLm), by omega⟩
      exact if hpq : p ∈ q.primeFactors then Finset.mem_union_left _ hpq else
        Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hpm, hpq⟩),
          ne_zero_of_dvd_ne_zero (by omega) hLm⟩)
  have hsP : s.prodPrimes = P := rfl
  rw [← Finset.sum_fiberwise_of_maps_to fun m hm ↦ (hL_mem m hm).1, selbergSum, hsP, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl0 : l ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hl).1).ne'
  have hcop_lq := hcop_P.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)
  have hnu : ∀ d ≠ 0, d.Coprime q → s.nu d = (d : ℝ)⁻¹ := fun d hd0 hcd ↦ by
    dsimp only [s, linearFormsBoundingSieve, linearFormNu]
    simp only [ArithmeticFunction.coe_mk, hd0, ↓reduceIte,
      linearFormSolutionCount_one_eq_one_of_coprime (Nat.pos_of_ne_zero hd0) hcd a,
      Nat.cast_one, one_div]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := ((Finset.Icc 1 z).filter fun u : ℕ ↦
      u.primeFactors ⊆ q.primeFactors ∪ l.primeFactors).image (l * ·)) (fun m hm ↦ ?_)
    fun _ _ _ ↦ by positivity).trans ?_
  · rcases Finset.mem_filter.mp hm with ⟨hmIcc, hL_eq⟩
    rcases hL_mem m hmIcc with ⟨_, hLm, hu_pf⟩; rw [hL_eq] at hLm hu_pf
    have hm_mul : l * (m / l) = m := Nat.mul_div_cancel' hLm
    exact Finset.mem_image.mpr ⟨m / l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hm_mul; have := (Finset.mem_Icc.mp hmIcc).1; omega,
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl0)).trans
          (hm_mul.symm ▸ (Finset.mem_Icc.mp hmIcc).2)⟩, hu_pf⟩, hm_mul⟩
  rw [Finset.sum_image fun x _ x' _ hxx ↦ mul_left_cancel₀ hl0 hxx,
    Finset.sum_congr rfl fun u _ ↦ by push_cast; rw [mul_inv], ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_primeFactors_subset_le (fun p hp ↦ by
      rcases Finset.mem_union.mp hp with hpq | hpl <;> exact Nat.prime_of_mem_primeFactors ‹_›) z)
    (by positivity)).trans (le_of_eq ?_)
  have htot := prod_primeFactors_inv_one_sub_inv_eq_div_totient hq; simp only [one_div] at htot
  have hnu_p : (∏ p ∈ l.primeFactors, (1 - s.nu p)⁻¹) = ∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
    Finset.prod_congr rfl fun p hp ↦ by rw [hnu p (Nat.prime_of_mem_primeFactors hp).ne_zero
      (hcop_lq.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))]
  rw [Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop_lq.symm),
    BoundingSieve.selbergTerms_apply, hnu l hl0 hcop_lq, htot, hnu_p]; ring

/-- Parametric single-linear-form Selberg Brun--Titchmarsh bound (`q ≥ 1`, `y ≥ 0`, `z ≥ 1`):
`N(1, (q), (a); y) ≤ (q / φ(q)) * (y / log(z + 1)) + z + z^2`. -/
theorem linearFormsPrimeCount_one_le_of_cutoff {q : ℕ} (hq : 1 ≤ q) (a : ℤ)
    {y : ℝ} (hy : 0 ≤ y) {z : ℕ} (hz : 1 ≤ z) :
    (linearFormsPrimeCount 1 (fun _ ↦ (q : ℤ)) (fun _ ↦ a) y : ℝ) ≤
      ((q : ℝ) / q.totient) * (y / Real.log ((z : ℝ) + 1)) + (z : ℝ) + (z : ℝ) ^ 2 := by
  classical
  let S := (Finset.Icc 1 z).filter fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ q
  let P := ∏ p ∈ S, p
  have hP_sq : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp r hr hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hr).2.1).mpr hne))
    fun p hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree
  have hcop_P : P.Coprime q := Nat.Coprime.prod_left fun p hp ↦
    ((Finset.mem_filter.mp hp).2.1.coprime_iff_not_dvd).mpr (Finset.mem_filter.mp hp).2.2
  have hsol_one : ∀ d ≠ 0, d ∣ P → linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) d = 1 :=
    fun d hd0 hdP ↦ linearFormSolutionCount_one_eq_one_of_coprime (Nat.pos_of_ne_zero hd0)
      (hcop_P.coprime_dvd_left hdP) a
  have hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p :=
    fun p hp hpP ↦ by rw [hsol_one p hp.ne_zero hpP]; exact zero_lt_one
  have hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p < p :=
    fun p hp hpP ↦ by rw [hsol_one p hp.ne_zero hpP]; exact hp.one_lt
  let s := linearFormsBoundingSieve 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P hP_sq hpos hlt
  have hsifted : (linearFormsSiftedCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P : ℝ) ≤
      y / selbergSum s z + (z : ℝ) ^ 2 := by
    have hmain := linearFormsSiftedCount_le_div_selbergSum_add 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P
      hP_sq hpos hlt hz
    rw [max_eq_left hy] at hmain
    refine hmain.trans (add_le_add_right ?_ _)
    have hcard : ((P.divisors.filter (· ≤ z)).card : ℝ) ≤ z := by
      exact_mod_cast (Finset.card_le_card (t := Finset.Icc 1 z) fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩).trans
        (by simp)
    refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
      fun d₂ hd₂ ↦ ?_).trans (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← sq]; gcongr)
    have hdvd := Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1)
    rw [hsol_one _ (ne_zero_of_dvd_ne_zero hP_sq.ne_zero hdvd) hdvd, Nat.cast_one]
  have hharm := log_add_one_le_div_totient_mul_selbergSum hq a y hP_sq hcop_P hpos hlt
    fun p hp hpz hpq ↦ Finset.dvd_prod_of_mem id
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpz⟩, hp, hpq⟩)
  have hlogz_pos : 0 < Real.log ((z : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < z + 1))
  have hS_pos : 0 < selbergSum s z := zero_lt_one.trans_le (one_le_selbergSum s hz)
  have hmain_term : y / selbergSum s z ≤
      ((q : ℝ) / q.totient) * (y / Real.log ((z : ℝ) + 1)) := by
    rw [div_le_iff₀ hS_pos]
    calc y = (y / Real.log ((z : ℝ) + 1)) * Real.log ((z : ℝ) + 1) := by field_simp [hlogz_pos.ne']
      _ ≤ (y / Real.log ((z : ℝ) + 1)) * (((q : ℝ) / q.totient) * selbergSum s z) :=
        mul_le_mul_of_nonneg_left hharm (div_nonneg hy hlogz_pos.le)
      _ = ((q : ℝ) / q.totient) * (y / Real.log ((z : ℝ) + 1)) * selbergSum s z := by ring
  have hcount : (linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y : ℝ) ≤
      z + linearFormsSiftedCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P := by
    simpa only [one_mul, Nat.cast_add] using Nat.cast_le (α := ℝ).mpr
      (linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 1 (b := fun _ ↦ a)
        (fun _ ↦ by exact_mod_cast Nat.ne_of_gt hq) y fun p hp hpP ↦ by
          rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
            ((((Finset.mem_filter.mp hrS).2.1.dvd_iff_eq hp.ne_one).mp hpr).symm ▸ hrS)).1).2)
  linarith

/-! ### 5. General two-linear-form Selberg $\Lambda^2$ upper-bound sieve -/

private lemma sum_range_add_one_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (z : ℕ) :
    (∑ e ∈ range (z + 1), ((e + 1 : ℕ) : ℝ) * x ^ e) ≤ (1 - x)⁻¹ ^ 2 := by
  have hid : ∀ n : ℕ, (1 - x) ^ 2 * (∑ e ∈ range (n + 1), ((e + 1 : ℕ) : ℝ) * x ^ e) =
      1 - ((n + 2 : ℕ) : ℝ) * x ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * x ^ (n + 2) := fun n ↦ by
    induction n with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, pow_one]; norm_num; ring
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (sub_pos.mpr hx1) 2), mul_comm, hid z,
    show 1 - ((z + 2 : ℕ) : ℝ) * x ^ (z + 1) + ((z + 1 : ℕ) : ℝ) * x ^ (z + 2) =
      1 - x ^ (z + 1) * (1 + ((z + 1 : ℕ) : ℝ) * (1 - x)) by push_cast; ring]
  have hrem_nn : 0 ≤ x ^ (z + 1) * (1 + ((z + 1 : ℕ) : ℝ) * (1 - x)) := by
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le; positivity
  linarith only [hrem_nn]

private lemma sum_range_add_two_mul_pow_succ_le {p : ℕ} (hp : 3 ≤ p) (z : ℕ) :
    (∑ e ∈ range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) ≤
      (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [show (∑ e ∈ range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) =
      (∑ k ∈ range (z + 2), ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k) - 1 by
    rw [Finset.sum_range_succ' (fun k ↦ ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k) (z + 1)]
    simp only [zero_add, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right]]
  refine (sub_le_sub_right (sum_range_add_one_mul_pow_le (by positivity) hinv_lt1 (z + 1)) 1).trans
    ?_
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h1_sub_inv : (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    have : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := by linarith [hinv_lt1]
    have : (p : ℝ) ≠ 0 := hp_pos.ne'; have : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
    field_simp; ring
  have h2_rhs : (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹ = 2 / ((p : ℝ) - 2) := by
    have : (1 : ℝ) - 2 / (p : ℝ) ≠ 0 := by
      linarith [(div_lt_one hp_pos).mpr (by linarith : (2 : ℝ) < p)]
    have : (p : ℝ) ≠ 0 := hp_pos.ne'; have : (p : ℝ) - 2 ≠ 0 := hp2_pos.ne'
    field_simp
  rw [h1_sub_inv, h2_rhs, div_le_div_iff₀ (pow_pos hp1_pos 2) hp2_pos]; nlinarith only [hp3]

private lemma filter_primeFactors_subset_empty_subset (z : ℕ) :
    (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ ∅) ⊆ {1} := fun u hu ↦ by
  rcases mem_filter.mp hu with ⟨huI, hpf⟩
  have hu1 : 1 ≤ u := (mem_Icc.mp huI).1
  rw [mem_singleton]; by_contra hne
  obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  exact Finset.notMem_empty p (hpf (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩))

private lemma sum_filter_primeFactors_cons_mul_le {p : ℕ} (hp : p.Prime) {T : Finset ℕ}
    (hpT : p ∉ T) (k b z : ℕ) :
    (∑ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ cons p T hpT),
      (((p ^ k * b) * u).divisors.card : ℝ) / (((p ^ k * b) * u : ℕ) : ℝ)) ≤
      (∑ e ∈ range (z + 1), ((e + k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + k)) *
        (∑ v ∈ (Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors ⊆ T),
          ((b * v).divisors.card : ℝ) / ((b * v : ℕ) : ℝ)) := by
  let U_T := (Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors ⊆ T)
  have hsub : (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ cons p T hpT) ⊆
      (range (z + 1) ×ˢ U_T).image (fun ev : ℕ × ℕ ↦ p ^ ev.1 * ev.2) := fun u hu ↦ by
    rcases mem_filter.mp hu with ⟨huI, hpf⟩
    rcases mem_Icc.mp huI with ⟨hu1, huz⟩
    let e : ℕ := u.factorization p
    have hdvd_pe : p ^ e ∣ u := Nat.ordProj_dvd u p
    let v : ℕ := u / p ^ e
    have huv : p ^ e * v = u := Nat.mul_div_cancel' hdvd_pe
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 ↦ by rw [hv0, mul_zero] at huv; omega
    have hv_le : v ≤ z := (Nat.le_mul_of_pos_left v (pow_pos hp.pos e)).trans (huv ▸ huz)
    have he_lt : e < z + 1 := by
      have hpe_le : p ^ e ≤ z := (Nat.le_of_dvd hu1 hdvd_pe).trans huz
      have he_le_pe : e < 2 ^ e := Nat.lt_pow_self (by decide)
      have h2p : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e; omega
    have hv_not_dvd : ¬ p ∣ v := Nat.not_dvd_ordCompl hp (by omega)
    have hv_pf : v.primeFactors ⊆ T := fun q hq ↦ by
      have hqu : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd_pe), by omega⟩
      exact (mem_cons.mp (hpf hqu)).resolve_left fun hqp ↦
        hv_not_dvd (hqp ▸ Nat.dvd_of_mem_primeFactors hq)
    exact mem_image.mpr ⟨(e, v), mem_product.mpr ⟨mem_range.mpr he_lt,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hv_pos, hv_le⟩, hv_pf⟩⟩, huv⟩
  calc (∑ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ cons p T hpT),
        (((p ^ k * b) * u).divisors.card : ℝ) / (((p ^ k * b) * u : ℕ) : ℝ))
      ≤ ∑ ev ∈ range (z + 1) ×ˢ U_T, (((p ^ k * b * (p ^ ev.1 * ev.2)).divisors.card : ℝ) /
          ((p ^ k * b * (p ^ ev.1 * ev.2) : ℕ) : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
    _ ≤ ∑ ev ∈ range (z + 1) ×ˢ U_T, ((((ev.1 + k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (ev.1 + k)) *
          (((b * ev.2).divisors.card : ℝ) / ((b * ev.2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun ⟨e, v⟩ _ ↦ by
          have hcard : ((p ^ (e + k) * (b * v)).divisors.card : ℝ) ≤
              ((e + k + 1 : ℕ) : ℝ) * (b * v).divisors.card := by
            have h1 := card_divisors_mul_le (p ^ (e + k)) (b * v)
            rw [Nat.divisors_prime_pow hp, card_map, card_range] at h1; exact_mod_cast h1
          rw [show p ^ k * b * (p ^ e * v) = p ^ (e + k) * (b * v) by ring, Nat.cast_mul,
            Nat.cast_pow, show (((e + k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + k)) *
              (((b * v).divisors.card : ℝ) / ((b * v : ℕ) : ℝ)) =
              (((e + k + 1 : ℕ) : ℝ) * (b * v).divisors.card) /
                ((p : ℝ) ^ (e + k) * ((b * v : ℕ) : ℝ)) by rw [inv_pow]; ring]
          exact div_le_div_of_nonneg_right hcard (by positivity)
    _ = (∑ e ∈ range (z + 1), ((e + k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + k)) *
          (∑ v ∈ U_T, ((b * v).divisors.card : ℝ) / ((b * v : ℕ) : ℝ)) := by
        rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_divisors_card_div_primeFactors_subset_le {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    (∑ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ S),
      (u.divisors.card : ℝ) / (u : ℝ)) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [prod_empty]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (filter_primeFactors_subset_empty_subset z)
      fun _ _ _ ↦ by positivity).trans (by simp)
  | cons p T hpT ih =>
    rw [prod_cons]
    have hp : p.Prime := hS p (mem_cons_self p T)
    have hstep := sum_filter_primeFactors_cons_mul_le hp hpT 0 1 z
    simp only [pow_zero, one_mul, add_zero] at hstep
    exact hstep.trans (mul_le_mul (sum_range_add_one_mul_pow_le (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) z)
      (ih fun q hq ↦ hS q (mem_cons_of_mem hq))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))

private lemma sum_divisors_card_div_mul_primeFactors_subset_le {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) (z : ℕ) :
    (∑ w ∈ (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ T),
      (((∏ p ∈ T, p) * w).divisors.card : ℝ) / (((∏ p ∈ T, p) * w : ℕ) : ℝ)) ≤
      ∏ p ∈ T, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
  induction T using Finset.cons_induction with
  | empty =>
    rw [prod_empty, prod_empty]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (filter_primeFactors_subset_empty_subset z)
      fun _ _ _ ↦ by positivity).trans (by simp)
  | cons p R hpR ih =>
    rw [prod_cons, prod_cons]
    have hp : p.Prime := (hT p (mem_cons_self p R)).1
    have hp3 : 3 ≤ p := (hT p (mem_cons_self p R)).2
    have hstep := sum_filter_primeFactors_cons_mul_le hp hpR 1 (∏ q ∈ R, q) z
    simp only [pow_one] at hstep
    have hp_gt2 : 2 / (p : ℝ) < 1 :=
      (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast (by omega : 2 < p))
    exact hstep.trans (mul_le_mul (sum_range_add_two_mul_pow_succ_le hp3 z)
      (ih fun q hq ↦ hT q (mem_cons_of_mem hq))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))))

private lemma log_sqrt_add_one_sq_le_sum_Icc_card_divisors_div (z : ℕ) :
    (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 ≤
      ∑ m ∈ Icc 1 z, (m.divisors.card : ℝ) / (m : ℝ) := by
  let z₀ : ℕ := ⌊Real.sqrt z⌋₊
  have hz₀_sq : z₀ * z₀ ≤ z := by
    have hmul := _root_.mul_self_le_mul_self (Nat.cast_nonneg z₀)
      (Nat.floor_le (Real.sqrt_nonneg z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z)] at hmul; exact_mod_cast hmul
  have hz₀_le : z₀ ≤ z := (Nat.le_mul_self z₀).trans hz₀_sq
  have hlog_nn : 0 ≤ Real.log ((z₀ : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) z₀])
  have hlog_inv : Real.log ((z₀ : ℝ) + 1) ≤ ∑ a ∈ Icc 1 z₀, (a : ℝ)⁻¹ := by
    simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_sum_inv z₀
  rw [show (∑ m ∈ Icc 1 z, (m.divisors.card : ℝ) / (m : ℝ)) =
      ∑ a ∈ Icc 1 z, ∑ q ∈ Icc 1 (z / a), (a : ℝ)⁻¹ * (q : ℝ)⁻¹ by
    rw [← sum_Icc_sum_divisors z (fun a q ↦ (a : ℝ)⁻¹ * (q : ℝ)⁻¹)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (∑ a ∈ m.divisors, (a : ℝ)⁻¹ * ((m / a : ℕ) : ℝ)⁻¹) = ∑ _a ∈ m.divisors, (m : ℝ)⁻¹ by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]]
    simp [div_eq_mul_inv]]
  calc (Real.log ((z₀ : ℝ) + 1)) ^ 2
      ≤ (∑ a ∈ Icc 1 z₀, (a : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_inv 2
    _ = ∑ a ∈ Icc 1 z₀, ∑ q ∈ Icc 1 z₀, (a : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ Icc 1 z₀, ∑ q ∈ Icc 1 (z / a), (a : ℝ)⁻¹ * (q : ℝ)⁻¹ :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right ((Nat.le_div_iff_mul_le (mem_Icc.mp ha).1).mpr
            (mul_comm z₀ a ▸ (Nat.mul_le_mul_right z₀ (mem_Icc.mp ha).2).trans hz₀_sq)))
          fun _ _ _ ↦ by positivity
    _ ≤ ∑ a ∈ Icc 1 z, ∑ q ∈ Icc 1 (z / a), (a : ℝ)⁻¹ * (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hz₀_le)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma linearFormSolutionCount_pair_eq_two_of_prime
    {a₀ b₀ a₁ b₁ : ℤ} {p : ℕ} (hp : p.Prime)
    (hpa₀ : ¬ p ∣ a₀.natAbs) (hpa₁ : ¬ p ∣ a₁.natAbs)
    (hpdet : ¬ p ∣ (a₀ * b₁ - a₁ * b₀).natAbs) :
    linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  have ha₀ : (a₀ : ZMod p) ≠ 0 := fun h0 ↦
    hpa₀ (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a₀ p).mp h0))
  have ha₁ : (a₁ : ZMod p) ≠ 0 := fun h0 ↦
    hpa₁ (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a₁ p).mp h0))
  have hdet : (a₀ : ZMod p) * (b₁ : ZMod p) - (a₁ : ZMod p) * (b₀ : ZMod p) ≠ 0 := fun h0 ↦ by
    have hz : ((a₀ * b₁ - a₁ * b₀ : ℤ) : ZMod p) = 0 := by push_cast; exact h0
    exact hpdet (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz))
  let x₀ : ZMod p := -(b₀ : ZMod p) * (a₀ : ZMod p)⁻¹
  let x₁ : ZMod p := -(b₁ : ZMod p) * (a₁ : ZMod p)⁻¹
  have hne : x₀ ≠ x₁ := fun heq ↦ hdet <| by
    have hmul : (a₀ : ZMod p) * (a₁ : ZMod p) * x₀ = (a₀ : ZMod p) * (a₁ : ZMod p) * x₁ := by
      rw [heq]
    have hL : (a₀ : ZMod p) * (a₁ : ZMod p) * x₀ = -(a₁ : ZMod p) * (b₀ : ZMod p) := by
      dsimp only [x₀]
      calc (a₀ : ZMod p) * (a₁ : ZMod p) * (-(b₀ : ZMod p) * (a₀ : ZMod p)⁻¹)
          = -((a₁ : ZMod p) * (b₀ : ZMod p)) * ((a₀ : ZMod p) * (a₀ : ZMod p)⁻¹) := by ring
        _ = -(a₁ : ZMod p) * (b₀ : ZMod p) := by rw [mul_inv_cancel₀ ha₀]; ring
    have hR : (a₀ : ZMod p) * (a₁ : ZMod p) * x₁ = -(a₀ : ZMod p) * (b₁ : ZMod p) := by
      dsimp only [x₁]
      calc (a₀ : ZMod p) * (a₁ : ZMod p) * (-(b₁ : ZMod p) * (a₁ : ZMod p)⁻¹)
          = -((a₀ : ZMod p) * (b₁ : ZMod p)) * ((a₁ : ZMod p) * (a₁ : ZMod p)⁻¹) := by ring
        _ = -(a₀ : ZMod p) * (b₁ : ZMod p) := by rw [mul_inv_cancel₀ ha₁]; ring
    rw [hL, hR] at hmul; linear_combination hmul
  have hset : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p ↦
      ∏ i : Fin 2, ((![a₀, a₁] i : ZMod p) * x + (![b₀, b₁] i : ZMod p)) = 0) = {x₀, x₁} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_eq_zero, mem_insert, mem_singleton]
    refine ⟨fun h ↦ h.imp (fun h0 ↦ ?_) (fun h1 ↦ ?_), fun h ↦ h.imp (fun h0 ↦ ?_) (fun h1 ↦ ?_)⟩
    · rw [← inv_mul_cancel_left₀ ha₀ x, eq_neg_of_add_eq_zero_left h0]; dsimp only [x₀]; ring
    · rw [← inv_mul_cancel_left₀ ha₁ x, eq_neg_of_add_eq_zero_left h1]; dsimp only [x₁]; ring
    · rw [h0]; dsimp only [x₀]
      calc (a₀ : ZMod p) * (-(b₀ : ZMod p) * (a₀ : ZMod p)⁻¹) + (b₀ : ZMod p)
          = -((b₀ : ZMod p) * ((a₀ : ZMod p) * (a₀ : ZMod p)⁻¹)) + (b₀ : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ ha₀, mul_one, neg_add_cancel]
    · rw [h1]; dsimp only [x₁]
      calc (a₁ : ZMod p) * (-(b₁ : ZMod p) * (a₁ : ZMod p)⁻¹) + (b₁ : ZMod p)
          = -((b₁ : ZMod p) * ((a₁ : ZMod p) * (a₁ : ZMod p)⁻¹)) + (b₁ : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ ha₁, mul_one, neg_add_cancel]
  rw [hset, Finset.card_pair hne]

private lemma linearFormSolutionCount_pair_eq_two_pow_omega
    {a₀ b₀ a₁ b₁ : ℤ} {d : ℕ} (hd : Squarefree d)
    (hcop : ∀ p ∈ d.primeFactors,
      ¬ p ∣ a₀.natAbs ∧ ¬ p ∣ a₁.natAbs ∧ ¬ p ∣ (a₀ * b₁ - a₁ * b₀).natAbs) :
    linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] d = 2 ^ (ω d) ∧
      d.divisors.card = 2 ^ (ω d) := by
  have hpf : ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ a₀.natAbs ∧ ¬ p ∣ a₁.natAbs ∧
        ¬ p ∣ (a₀ * b₁ - a₁ * b₀).natAbs) →
      linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] (∏ p ∈ S, p) = 2 ^ S.card ∧
        (∏ p ∈ S, p).divisors.card = 2 ^ S.card := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => intro _; simp [linearFormSolutionCount]
    | cons p T hpT ih =>
      intro hST
      have hp_i := hST p (mem_cons_self p T)
      have hT_i := fun q hq ↦ hST q (mem_cons_of_mem hq)
      have hcop_pT : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp_i.1 (hT_i q hq).1).mpr fun heq ↦ hpT (heq ▸ hq)
      rcases ih hT_i with ⟨ih1, ih2⟩
      rw [prod_cons, card_cons, pow_succ', linearFormSolutionCount_mul_of_coprime _ _ _ hcop_pT,
        linearFormSolutionCount_pair_eq_two_of_prime hp_i.1 hp_i.2.1 hp_i.2.2.1 hp_i.2.2.2,
        ih1, hcop_pT.card_divisors_mul, hp_i.1.divisors, Finset.card_pair hp_i.1.ne_one.symm, ih2]
      exact ⟨rfl, rfl⟩
  have key := hpf d.primeFactors fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, (hcop p hp).1, (hcop p hp).2.1, (hcop p hp).2.2⟩
  rw [Nat.prod_primeFactors_of_squarefree hd] at key
  have homega : ω d = d.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  rwa [homega]

private lemma prime_mem_of_dvd_prod_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (f : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q ^ f q) : p ∈ S := by
  rcases (hp.prime.dvd_finsetProd_iff (fun q ↦ q ^ f q)).mp hdvd with ⟨q, hqS, hpq⟩
  exact (((hS q hqS).dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)).symm ▸ hqS

/-- Unconditional Selberg $\Lambda^2$ upper bound for simultaneous prime values of two integer
linear forms `L_0(n) = a₀ n + b₀` and `L_1(n) = a₁ n + b₁` on `[1, ⌊y⌋₊]` (`z ≥ 1`, `y ≥ 0`),
parameterized by any odd-excluding multiple `E` of `2 * |a₀| * |a₁| * |a₀ b₁ - a₁ b₀|`:
`N(2, (a₀, a₁), (b₀, b₁); y) ≤ (E / φ(E))^2 * y / (log(⌊√z⌋₊ + 1))^2 + 2 z + z^2 (1 + log z)^4`. -/
theorem twoLinearFormsPrimeCount_le {a₀ b₀ a₁ b₁ : ℤ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    {E : ℕ} (hE_pos : 1 ≤ E) (hE_even : 2 ∣ E)
    (hE_a₀ : a₀.natAbs ∣ E) (hE_a₁ : a₁.natAbs ∣ E)
    (hE_det : (a₀ * b₁ - a₁ * b₀).natAbs ∣ E) {y : ℝ} (hy : 0 ≤ y) {z : ℕ} (hz : 1 ≤ z) :
    (linearFormsPrimeCount 2 ![a₀, a₁] ![b₀, b₁] y : ℝ) ≤
      ((E : ℝ) / E.totient) ^ 2 * (y / (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2) +
        2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
  classical
  let S := (Finset.Icc 1 z).filter fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ E
  let P := ∏ p ∈ S, p
  have hP : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp r hr hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hr).2.1).mpr hne))
    fun p hp ↦ (Finset.mem_filter.mp hp).2.1.squarefree
  have hp_not_E : ∀ p : ℕ, p.Prime → p ∣ P → ¬ p ∣ E := fun p hp hpP ↦ by
    rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hqS, hpq⟩
    exact ((Finset.mem_filter.mp hqS).2.1.dvd_iff_eq hp.ne_one).mp hpq |>.symm ▸
      (Finset.mem_filter.mp hqS).2.2
  have hp_three : ∀ p : ℕ, p.Prime → p ∣ P → 3 ≤ p := fun p hp hpP ↦ by
    have hnot := hp_not_E p hp hpP
    have hne2 : p ≠ 2 := fun h2 ↦ hnot (h2 ▸ hE_even)
    have := hp.two_le; omega
  have hp_cop : ∀ p : ℕ, p.Prime → p ∣ P →
      ¬ p ∣ a₀.natAbs ∧ ¬ p ∣ a₁.natAbs ∧ ¬ p ∣ (a₀ * b₁ - a₁ * b₀).natAbs :=
    fun p hp hpP ↦ ⟨fun h ↦ hp_not_E p hp hpP (h.trans hE_a₀),
      fun h ↦ hp_not_E p hp hpP (h.trans hE_a₁),
      fun h ↦ hp_not_E p hp hpP (h.trans hE_det)⟩
  have hpos : ∀ p, p.Prime → p ∣ P → 0 < linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] p :=
    fun p hp hpP ↦ by
      rcases hp_cop p hp hpP with ⟨h1, h2, h3⟩
      rw [linearFormSolutionCount_pair_eq_two_of_prime hp h1 h2 h3]; decide
  have hlt : ∀ p, p.Prime → p ∣ P → linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] p < p :=
    fun p hp hpP ↦ by
      rcases hp_cop p hp hpP with ⟨h1, h2, h3⟩
      have hp3 := hp_three p hp hpP
      rw [linearFormSolutionCount_pair_eq_two_of_prime hp h1 h2 h3]; omega
  let s := linearFormsBoundingSieve 2 ![a₀, a₁] ![b₀, b₁] y P hP hpos hlt
  -- Step 1: Quadratic harmonic lower bound on `selbergSum s z`.
  have hharm : (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 ≤
      ((E : ℝ) / E.totient) ^ 2 * selbergSum s z := by
    refine (log_sqrt_add_one_sq_le_sum_Icc_card_divisors_div z).trans ?_
    let L : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors \ E.primeFactors, p
    have hL_info : ∀ m ∈ Icc 1 z, L m ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) ∧
        ∃ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ E.primeFactors),
        ∃ w ∈ (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ (L m).primeFactors),
          m = u * (L m * w) := fun m hm ↦ by
      rcases mem_Icc.mp hm with ⟨hm1, hmz⟩
      have hm_ne0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm1
      have hsubP : m.primeFactors \ E.primeFactors ⊆ P.primeFactors := fun p hp ↦ by
        rcases mem_sdiff.mp hp with ⟨hpm, hpE⟩
        have hp' := Nat.prime_of_mem_primeFactors hpm
        have hp_dvd : p ∣ P := Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_le,
          (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hpm)).trans hmz⟩,
          hp', fun hd ↦ hpE (Nat.mem_primeFactors.mpr ⟨hp', hd, Nat.pos_iff_ne_zero.mp hE_pos⟩)⟩)
        exact Nat.mem_primeFactors.mpr ⟨hp', hp_dvd, hP.ne_zero⟩
      have hLm_dvd_m : L m ∣ m := (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans
        (Nat.prod_primeFactors_dvd m)
      have hLm_mem : L m ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) := mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id hsubP).trans
          (Nat.prod_primeFactors_dvd P), hP.ne_zero⟩, (Nat.le_of_dvd hm1 hLm_dvd_m).trans hmz⟩
      have hm_fac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
        Nat.prod_factorization_pow_eq_self hm_ne0
      let u : ℕ := ∏ p ∈ m.primeFactors ∩ E.primeFactors, p ^ m.factorization p
      let v : ℕ := ∏ p ∈ m.primeFactors \ E.primeFactors, p ^ m.factorization p
      have huv : u * v = m := by
        dsimp only [u, v]
        rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),
          Finset.sdiff_union_inter, hm_fac]
      have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at huv; omega
      have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at huv; omega
      have hLm_dvd_v : L m ∣ v :=
        Finset.prod_dvd_prod_of_dvd id (fun p ↦ p ^ m.factorization p) fun p hp ↦ by
          have hpm := (mem_sdiff.mp hp).1
          exact dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd
            (Nat.prime_of_mem_primeFactors hpm) hm_ne0 (Nat.dvd_of_mem_primeFactors hpm)).ne'
      let w : ℕ := v / L m
      have hvw : L m * w = v := Nat.mul_div_cancel' hLm_dvd_v
      have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hvw; omega
      have hLm_pos : 1 ≤ L m := Nat.pos_of_dvd_of_pos hLm_dvd_v hv_pos
      have hv_le : v ≤ z := (Nat.le_mul_of_pos_left v hu_pos).trans (huv ▸ hmz)
      have hw_le : w ≤ z := (Nat.le_mul_of_pos_left w hLm_pos).trans (hvw ▸ hv_le)
      have hu_pf : u.primeFactors ⊆ E.primeFactors := fun p hp ↦ (mem_inter.mp
        (prime_mem_of_dvd_prod_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1)
          m.factorization (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).2
      have hw_pf : w.primeFactors ⊆ (L m).primeFactors := fun p hp ↦ by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, Finset.dvd_prod_of_mem id
          (prime_mem_of_dvd_prod_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)
            m.factorization hp_pr
            ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hLm_dvd_v))),
          Nat.pos_iff_ne_zero.mp hLm_pos⟩
      exact ⟨hLm_mem, u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos,
        (Nat.le_mul_of_pos_right u hv_pos).trans (huv ▸ hmz)⟩, hu_pf⟩,
        w, mem_filter.mpr ⟨mem_Icc.mpr ⟨hw_pos, hw_le⟩, hw_pf⟩, by rw [hvw, huv]⟩
    have hsP : s.prodPrimes = P := rfl
    rw [← Finset.sum_fiberwise_of_maps_to (fun m hm ↦ (hL_info m hm).1), selbergSum, hsP,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl_dvd_P : l ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
    have hl_sq : Squarefree l := hP.squarefree_of_dvd hl_dvd_P
    let U_E := (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ E.primeFactors)
    let W_l := (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ l.primeFactors)
    have hsub_img : (Icc 1 z).filter (fun m ↦ L m = l) ⊆
        (U_E ×ˢ W_l).image (fun uw : ℕ × ℕ ↦ uw.1 * (l * uw.2)) := fun m hm ↦ by
      rcases mem_filter.mp hm with ⟨hmI, hLm_eq⟩
      rcases (hL_info m hmI).2 with ⟨u, hu, w, hw, hm_eq⟩
      rw [hLm_eq] at hw hm_eq; exact mem_image.mpr ⟨(u, w), mem_product.mpr ⟨hu, hw⟩, hm_eq.symm⟩
    have hterms : s.selbergTerms l = ∏ p ∈ l.primeFactors, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
      rw [BoundingSieve.selbergTerms_apply, Finset.prod_mul_distrib]
      have hl_prod : (∏ p ∈ l.primeFactors, p) = l := Nat.prod_primeFactors_of_squarefree hl_sq
      have hnu_l : s.nu l = ∏ p ∈ l.primeFactors, (2 / (p : ℝ)) := by
        dsimp only [s, linearFormsBoundingSieve, linearFormNu]
        simp only [ArithmeticFunction.coe_mk, hl_sq.ne_zero, ↓reduceIte]
        have h2pow := (linearFormSolutionCount_pair_eq_two_pow_omega hl_sq fun p hp ↦
          hp_cop p (Nat.prime_of_mem_primeFactors hp)
            ((Nat.dvd_of_mem_primeFactors hp).trans hl_dvd_P)).1
        have homega_l : ω l = l.primeFactors.card := by
          rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
        rw [h2pow, homega_l]
        have hc : ((2 ^ l.primeFactors.card : ℕ) : ℝ) = ∏ _p ∈ l.primeFactors, (2 : ℝ) := by simp
        rw [hc, show (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) by
          simpa only [Nat.cast_prod] using (congrArg (Nat.cast : ℕ → ℝ) hl_prod).symm,
          ← Finset.prod_div_distrib]
      have hnu_p : (∏ p ∈ l.primeFactors, (1 - s.nu p)⁻¹) =
          ∏ p ∈ l.primeFactors, (1 - 2 / (p : ℝ))⁻¹ := Finset.prod_congr rfl fun p hp ↦ by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hl_dvd_P
        rcases hp_cop p hp_pr hpP with ⟨h1, h2, h3⟩
        dsimp only [s, linearFormsBoundingSieve, linearFormNu]
        simp only [ArithmeticFunction.coe_mk, hp_pr.ne_zero, ↓reduceIte,
          linearFormSolutionCount_pair_eq_two_of_prime hp_pr h1 h2 h3, Nat.cast_ofNat]
      rw [hnu_l, hnu_p]
    have hE_sq : (∏ p ∈ E.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ^ 2) = ((E : ℝ) / E.totient) ^ 2 := by
      have h1 := prod_primeFactors_inv_one_sub_inv_eq_div_totient hE_pos
      simp only [one_div] at h1; rw [← h1, Finset.prod_pow]
    calc (∑ m ∈ (Icc 1 z).filter (fun m ↦ L m = l), (m.divisors.card : ℝ) / (m : ℝ))
        ≤ ∑ uw ∈ U_E ×ˢ W_l,
            (((uw.1 * (l * uw.2)).divisors.card : ℝ) / ((uw.1 * (l * uw.2) : ℕ) : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity).trans
            (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
      _ ≤ ∑ uw ∈ U_E ×ˢ W_l, (((uw.1.divisors.card : ℝ) / uw.1) *
            (((l * uw.2).divisors.card : ℝ) / ((l * uw.2 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun ⟨u, w⟩ _ ↦ by
            have hcard : ((u * (l * w)).divisors.card : ℝ) ≤
                (u.divisors.card : ℝ) * (l * w).divisors.card := by
              exact_mod_cast card_divisors_mul_le u (l * w)
            rw [Nat.cast_mul, ← mul_div_mul_comm]
            exact div_le_div_of_nonneg_right hcard (by positivity)
      _ = (∑ u ∈ U_E, (u.divisors.card : ℝ) / (u : ℝ)) *
            (∑ w ∈ W_l, ((l * w).divisors.card : ℝ) / ((l * w : ℕ) : ℝ)) := by
          rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ((E : ℝ) / E.totient) ^ 2 * s.selbergTerms l := by
          have h1 : (∑ u ∈ U_E, (u.divisors.card : ℝ) / (u : ℝ)) ≤ ((E : ℝ) / E.totient) ^ 2 :=
            (sum_divisors_card_div_primeFactors_subset_le
              (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) z).trans_eq hE_sq
          have h2 : (∑ w ∈ W_l, ((l * w).divisors.card : ℝ) / ((l * w : ℕ) : ℝ)) ≤
              ∏ p ∈ l.primeFactors, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
            have hsub := sum_divisors_card_div_mul_primeFactors_subset_le (T := l.primeFactors)
              (fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
                hp_three p (Nat.prime_of_mem_primeFactors hp)
                  ((Nat.dvd_of_mem_primeFactors hp).trans hl_dvd_P)⟩) z
            rwa [Nat.prod_primeFactors_of_squarefree hl_sq] at hsub
          rw [hterms]
          exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  -- Step 2: Remainder bound via `sum_pow_cardDistinctFactors_le_self_mul_log_pow`.
  have hrem : (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
        (linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] (d₁.lcm d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
    have hpt : ∀ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
        ∀ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          (linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] (d₁.lcm d₂) : ℝ) ≤
            ((2 : ℝ) ^ (ω d₁)) * ((2 : ℝ) ^ (ω d₂)) := fun d₁ hd₁ d₂ hd₂ ↦ by
      have hdvd : d₁.lcm d₂ ∣ P := Nat.lcm_dvd
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1)
      rcases linearFormSolutionCount_pair_eq_two_pow_omega (hP.squarefree_of_dvd hdvd)
        (fun p hp ↦ hp_cop p (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans hdvd)) with ⟨hsol, hdiv⟩
      have hd₁_eq := (linearFormSolutionCount_pair_eq_two_pow_omega
        (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1))
        (fun p hp ↦ hp_cop p (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans
            (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)))).2
      have hd₂_eq := (linearFormSolutionCount_pair_eq_two_pow_omega
        (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1))
        (fun p hp ↦ hp_cop p (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans
            (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1)))).2
      have hd1_ne : d₁ ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1).ne'
      have hd2_ne : d₂ ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1).ne'
      have hle : linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] (d₁.lcm d₂) ≤
          (2 ^ (ω d₁)) * (2 ^ (ω d₂)) := by
        rw [hsol, ← hdiv, ← hd₁_eq, ← hd₂_eq]
        exact (Finset.card_le_card (Nat.divisors_subset_of_dvd (mul_ne_zero hd1_ne hd2_ne)
          (Nat.lcm_dvd_mul d₁ d₂))).trans (card_divisors_mul_le d₁ d₂)
      exact_mod_cast hle
    have h1d : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (2 : ℝ) ^ (ω d)) ≤
        (z : ℝ) * (1 + Real.log (z : ℝ)) ^ 2 := by
      rw [Finset.sum_filter]
      have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      simpa using sum_pow_cardDistinctFactors_le_self_mul_log_pow (P := P) (h := 2) (z : ℝ) hzR hP
    calc (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
            ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
              (linearFormSolutionCount 2 ![a₀, a₁] ![b₀, b₁] (d₁.lcm d₂) : ℝ))
        ≤ (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (2 : ℝ) ^ (ω d)) ^ 2 := by
          refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (hpt d₁ hd₁)).trans_eq ?_
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ((z : ℝ) * (1 + Real.log (z : ℝ)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) h1d 2
      _ = (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by ring
  -- Step 3: Combine sifting reduction, main term, and remainder.
  have hsifted := linearFormsSiftedCount_le_div_selbergSum_add 2 ![a₀, a₁] ![b₀, b₁] y P
    hP hpos hlt hz
  rw [max_eq_left hy] at hsifted
  have hlog_pos : 0 < (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 := by
    have hz1_sqrt : 1 ≤ ⌊Real.sqrt z⌋₊ := Nat.le_floor <| by
      have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      exact_mod_cast (Real.le_sqrt zero_le_one (Nat.cast_nonneg z)).mpr (by linarith)
    exact sq_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊Real.sqrt z⌋₊ + 1)))
  have hS_pos : 0 < selbergSum s z := zero_lt_one.trans_le (one_le_selbergSum s hz)
  have hmain : y / selbergSum s z ≤
      ((E : ℝ) / E.totient) ^ 2 * (y / (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2) := by
    rw [div_le_iff₀ hS_pos]
    set Lsq := (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2
    have hLsq_ne : Lsq ≠ 0 := hlog_pos.ne'
    calc y = (y / Lsq) * Lsq := by field_simp [hLsq_ne]
      _ ≤ (y / Lsq) * (((E : ℝ) / E.totient) ^ 2 * selbergSum s z) :=
        mul_le_mul_of_nonneg_left hharm (div_nonneg hy hlog_pos.le)
      _ = ((E : ℝ) / E.totient) ^ 2 * (y / Lsq) * selbergSum s z := by ring
  have hcount : (linearFormsPrimeCount 2 ![a₀, a₁] ![b₀, b₁] y : ℝ) ≤
      2 * (z : ℝ) + linearFormsSiftedCount 2 ![a₀, a₁] ![b₀, b₁] y P := by
    have ha_ne : ∀ i : Fin 2, (![a₀, a₁] : Fin 2 → ℤ) i ≠ 0 := by
      intro i; fin_cases i <;> simp [ha₀, ha₁]
    exact_mod_cast linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 2 ha_ne y
      fun p hp hpP ↦ by
        rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨r, hrS, hpr⟩
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
          ((((Finset.mem_filter.mp hrS).2.1.dvd_iff_eq hp.ne_one).mp hpr).symm ▸ hrS)).1).2
  linarith

end TruthMines.Core.NumberTheory.Sieve
