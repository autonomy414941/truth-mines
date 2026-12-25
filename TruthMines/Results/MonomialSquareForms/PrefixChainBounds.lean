module

public import TruthMines.Results.MonomialSquareForms.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Prefix-Product Monomial Square Forms: Exponential Coverage and Density Bounds

Constructs and analyzes the `k`-variable, `k`-monomial **prefix-product square form**
`H_k(X_0, ..., X_{k-1}) = ∑_{i=0}^{k-1} (∏_{j=0}^i X_j)^2 ∈ MvPolynomial (Fin k) ℤ`,
establishing the two opposing quantitative estimates needed to resolve Stefan Maubach's
Open Problem 9 (`arXiv:2611.03057v1`, Section 6, p. 19):

1. **Exponential Initial-Interval Coverage (`represents_prefixSquareForm_of_le_coverBound_proof`,
   `pow2_le_prefixCoverBound_add_2`)**:
   Using the nested Horner factorization
   `H_{k+1}(x_0, ..., x_k) = x_0^2 · (1 + H_k(x_1, ..., x_k))`,
   passing from `k` to `k + 4` monomials stretches any covered initial interval `[0, B]` to
   `[0, 4 B + 7]` via `4 q + r` (`q - 1 ∈ [0, B]`, `a = 2`, followed by `r ∈ {0, 1, 2, 3}`
   applications of `v ↦ 1^2 · (1 + v)`). Hence `H_k` represents every integer in
   `[0, prefixCoverBound k]` with `prefixCoverBound k ≥ max k (2 ^ (k / 2 + 1) - 2)`.
2. **Dyadic Divisor-Product Counting, Natural Density `0`, and Non-Universality
   (`card_prefixValSet_le_proof`, `tendsto_represented_density_prefixSquareForm_proof`,
   `not_isUniversal_prefixSquareForm`)**:
   Whenever `N < (2 ^ L) ^ 2`, dyadic decomposition of `a ∈ [1, 2 ^ L)` into `[2 ^ j, 2 ^ (j + 1))`
   bounds `#([0, N] ∩ H_k(ℤ^k)) ≤ 2 ^ L · (L + 1) ^ k`. Consequently, for every fixed `k ≥ 1`,
   `#([1, X] ∩ H_k(ℤ^k)) / X → 0` as `X → ∞` (with matching `⌊√X⌋` lower bound from `X_0^2`,
   confirming density exponent `1/2`), and `H_k` misses at least one positive integer in
   `[1, 4 ^ ((k + 1) * (k + 4))]`, so `H_k` is never universal.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.MonomialSquareForms

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## Section 1: The Prefix-Product Form `H_k` and Horner Evaluation -/

theorem prefixSubset_nonempty {k : ℕ} (i : Fin k) : (prefixSubset i).Nonempty :=
  ⟨i, by simp [prefixSubset]⟩

theorem prefixSubset_injective {k : ℕ} : Function.Injective (@prefixSubset k) := by
  intro i₁ i₂ h
  have h1 : i₁ ∈ prefixSubset i₂ := by
    rw [← h]
    simp [prefixSubset]
  have h2 : i₂ ∈ prefixSubset i₁ := by
    rw [h]
    simp [prefixSubset]
  simp only [prefixSubset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact Fin.ext (le_antisymm h1 h2)

/-- `prefixSquareForm k` is a `k`-monomial square form in `k` variables. -/
theorem isKMonomialSquareForm_prefixSquareForm (k : ℕ) :
    IsKMonomialSquareForm k (prefixSquareForm k) := by
  refine ⟨prefixFamily k, ?_, ?_, rfl⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact prefixSubset_nonempty i
  · unfold prefixFamily
    rw [Finset.card_image_of_injective _ prefixSubset_injective, Finset.card_fin]

/-- For `k ≥ 1`, `prefixSquareForm k` is a valid monomial square form. -/
theorem isMonomialSquareForm_prefixSquareForm {k : ℕ} (hk : 1 ≤ k) :
    IsMonomialSquareForm (prefixSquareForm k) :=
  ⟨k, hk, isKMonomialSquareForm_prefixSquareForm k⟩

/-- Recursive Horner evaluation of `H_k` on `ℕ^k`:
`prefixEval 0 u = 0` and `prefixEval (k + 1) u = (u 0)^2 * (1 + prefixEval k (u ∘ Fin.succ))`. -/
def prefixEval : ∀ k : ℕ, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, u => (u 0) ^ 2 * (1 + prefixEval k (fun i => u i.succ))

private theorem prefixSubset_0 (k : ℕ) :
    prefixSubset (0 : Fin (k + 1)) = {0} := by
  ext j
  simp only [prefixSubset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hj
    exact Fin.ext (Nat.eq_zero_of_le_zero hj)
  · rintro rfl
    simp

private theorem prefixSubset_succ {k : ℕ} (i : Fin k) :
    prefixSubset i.succ = insert (0 : Fin (k + 1)) ((prefixSubset i).image Fin.succ) := by
  ext j
  simp only [prefixSubset, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_image]
  refine Fin.cases ?_ ?_ j
  · simp
  · intro j'
    simp only [Fin.val_succ, add_le_add_iff_right, Fin.succ_ne_zero, false_or, Fin.succ_inj]
    constructor
    · intro hj'
      exact ⟨j', hj', rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha

/-- Algebraic identity equating the prefix-product sum of squares on `ℕ^k` with `prefixEval k u`. -/
theorem sum_prefixSubset_sq_eq_prefixEval :
    ∀ (k : ℕ) (u : Fin k → ℕ),
      ∑ i : Fin k, (∏ j ∈ prefixSubset i, u j) ^ 2 = prefixEval k u
  | 0, _ => by simp [prefixEval]
  | k + 1, u => by
    rw [Fin.sum_univ_succ, prefixSubset_0, Finset.prod_singleton]
    have h_tail :
        ∑ i : Fin k, (∏ j ∈ prefixSubset i.succ, u j) ^ 2 =
          (u 0) ^ 2 * ∑ i : Fin k, (∏ j ∈ prefixSubset i, u j.succ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [prefixSubset_succ]
      have h0 : (0 : Fin (k + 1)) ∉ (prefixSubset i).image Fin.succ := by
        simp
      rw [Finset.prod_insert h0,
        Finset.prod_image (fun a _ b _ h => Fin.succ_inj.mp h), mul_pow]
    rw [h_tail, sum_prefixSubset_sq_eq_prefixEval k (fun j => u j.succ)]
    simp only [prefixEval]
    ring

/-- Integer representation by `prefixSquareForm k` reduces to `prefixEval k u = m` over `ℕ^k`. -/
theorem represents_prefixSquareForm_iff_prefixEval (k m : ℕ) :
    Represents (prefixSquareForm k) m ↔ ∃ u : Fin k → ℕ, prefixEval k u = m := by
  unfold prefixSquareForm
  rw [represents_monomialSquareForm_iff_nat]
  unfold prefixFamily
  constructor
  · rintro ⟨u, hu⟩
    rw [Finset.sum_image (fun _ _ _ _ h => prefixSubset_injective h),
      sum_prefixSubset_sq_eq_prefixEval] at hu
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h => prefixSubset_injective h),
      sum_prefixSubset_sq_eq_prefixEval]
    exact hu

/-! ## Section 2: Exponential Initial-Interval Coverage -/

/-- `prefixSquareForm k` always represents `0`. -/
theorem represents_prefixSquareForm_0 (k : ℕ) :
    Represents (prefixSquareForm k) 0 := by
  rw [represents_prefixSquareForm_iff_prefixEval]
  refine ⟨fun _ => 0, ?_⟩
  induction k with
  | zero => rfl
  | succ k _ => simp [prefixEval]

/-- Prepending `a` at variable `0` maps any value `m` represented by `H_k` to `a^2 * (1 + m)`
represented by `H_{k+1}`. -/
theorem represents_prefixSquareForm_succ_mul {k m : ℕ}
    (hm : Represents (prefixSquareForm k) m) (a : ℕ) :
    Represents (prefixSquareForm (k + 1)) (a ^ 2 * (1 + m)) := by
  rw [represents_prefixSquareForm_iff_prefixEval] at hm ⊢
  rcases hm with ⟨u, rfl⟩
  refine ⟨Fin.cons a u, ?_⟩
  simp [prefixEval]

/-- Appends a trailing `0` to `u : Fin k → ℕ` without changing `prefixEval`. -/
private def snocZero : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin (k + 1) → ℕ)
  | 0, _ => fun _ => 0
  | _ + 1, u => Fin.cons (u 0) (snocZero (fun i => u i.succ))

private theorem prefixEval_snocZero :
    ∀ {k : ℕ} (u : Fin k → ℕ), prefixEval (k + 1) (snocZero u) = prefixEval k u
  | 0, _ => by simp [snocZero, prefixEval]
  | k + 1, u => by
    change (u 0) ^ 2 * (1 + prefixEval (k + 1) (snocZero (fun i => u i.succ))) =
      (u 0) ^ 2 * (1 + prefixEval k (fun i => u i.succ))
    rw [prefixEval_snocZero (fun i => u i.succ)]

/-- Monotonicity in `k`: every integer represented by `H_{k₁}` is represented by `H_{k₂}` for
`k₁ ≤ k₂`. -/
theorem represents_prefixSquareForm_mono {k₁ k₂ m : ℕ} (hk : k₁ ≤ k₂)
    (hm : Represents (prefixSquareForm k₁) m) :
    Represents (prefixSquareForm k₂) m := by
  induction hk with
  | refl => exact hm
  | @step n _ ih =>
    rw [represents_prefixSquareForm_iff_prefixEval] at ih ⊢
    rcases ih with ⟨u, rfl⟩
    exact ⟨snocZero u, prefixEval_snocZero u⟩

/-- Iterating `v ↦ 1^2 * (1 + v) = v + 1` `r` times shifts any represented value `m` of `H_k`
to `m + r` represented by `H_{k + r}`. -/
theorem represents_prefixSquareForm_add {k m : ℕ}
    (hm : Represents (prefixSquareForm k) m) (r : ℕ) :
    Represents (prefixSquareForm (k + r)) (m + r) := by
  induction r with
  | zero => simpa using hm
  | succ r ih =>
    have h1 := represents_prefixSquareForm_succ_mul ih 1
    have hval : 1 ^ 2 * (1 + (m + r)) = m + (r + 1) := by omega
    rw [hval] at h1
    exact h1

/-- Quaternary recursive initial-coverage bound `B_k` such that `H_k` represents every integer
`0 ≤ m ≤ prefixCoverBound k`:
`B_0 = 0, B_1 = 1, B_2 = 2, B_3 = 6`, and `B_{k+4} = 4 B_k + 7`. -/

private theorem represents_prefixSquareForm_le_3 {m : ℕ} (hm : m ≤ 6) :
    Represents (prefixSquareForm 3) m := by
  have h0_0 : Represents (prefixSquareForm 0) 0 := represents_prefixSquareForm_0 0
  have h1_1 : Represents (prefixSquareForm 1) 1 := by
    simpa using represents_prefixSquareForm_succ_mul h0_0 1
  have h1_4 : Represents (prefixSquareForm 1) 4 := by
    simpa using represents_prefixSquareForm_succ_mul h0_0 2
  have h2_2 : Represents (prefixSquareForm 2) 2 := by
    simpa using represents_prefixSquareForm_succ_mul h1_1 1
  have h2_5 : Represents (prefixSquareForm 2) 5 := by
    simpa using represents_prefixSquareForm_succ_mul h1_4 1
  have h3_3 : Represents (prefixSquareForm 3) 3 := by
    simpa using represents_prefixSquareForm_succ_mul h2_2 1
  have h3_6 : Represents (prefixSquareForm 3) 6 := by
    simpa using represents_prefixSquareForm_succ_mul h2_5 1
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact represents_prefixSquareForm_0 3
  · exact represents_prefixSquareForm_mono (by omega : 1 ≤ 3) h1_1
  · exact represents_prefixSquareForm_mono (by omega : 2 ≤ 3) h2_2
  · exact h3_3
  · exact represents_prefixSquareForm_mono (by omega : 1 ≤ 3) h1_4
  · exact represents_prefixSquareForm_mono (by omega : 2 ≤ 3) h2_5
  · exact h3_6

/-- Every integer `0 ≤ m ≤ prefixCoverBound k` is represented by `prefixSquareForm k`. -/
theorem represents_prefixSquareForm_of_le_coverBound_proof :
    ∀ (k m : ℕ), m ≤ prefixCoverBound k → Represents (prefixSquareForm k) m
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa [prefixCoverBound] using hm
    subst hm0
    exact represents_prefixSquareForm_0 0
  | 1, m, hm => by
    have hm1 : m ≤ 1 := by simpa [prefixCoverBound] using hm
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact represents_prefixSquareForm_0 1
    · simpa using represents_prefixSquareForm_succ_mul (represents_prefixSquareForm_0 0) 1
  | 2, m, hm => by
    have hm2 : m ≤ 2 := by simpa [prefixCoverBound] using hm
    have h1_1 : Represents (prefixSquareForm 1) 1 := by
      simpa using represents_prefixSquareForm_succ_mul (represents_prefixSquareForm_0 0) 1
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · exact represents_prefixSquareForm_0 2
    · exact represents_prefixSquareForm_mono (by omega : 1 ≤ 2) h1_1
    · simpa using represents_prefixSquareForm_succ_mul h1_1 1
  | 3, m, hm => by
    have hm6 : m ≤ 6 := by simpa [prefixCoverBound] using hm
    exact represents_prefixSquareForm_le_3 hm6
  | k + 4, m, hm => by
    simp only [prefixCoverBound] at hm
    by_cases hlt : m < 4
    · exact represents_prefixSquareForm_mono (by omega : 3 ≤ k + 4)
        (represents_prefixSquareForm_le_3 (by omega))
    · let q : ℕ := m / 4
      let r : ℕ := m % 4
      have hq_pos : 1 ≤ q := by omega
      have hq_le : q - 1 ≤ prefixCoverBound k := by omega
      have hr_lt : r < 4 := Nat.mod_lt m (by omega)
      have h_ih : Represents (prefixSquareForm k) (q - 1) :=
        represents_prefixSquareForm_of_le_coverBound_proof k (q - 1) hq_le
      have h_4q : Represents (prefixSquareForm (k + 1)) (4 * q) := by
        have h2 := represents_prefixSquareForm_succ_mul h_ih 2
        have heq : 2 ^ 2 * (1 + (q - 1)) = 4 * q := by omega
        rwa [heq] at h2
      have h_4qr : Represents (prefixSquareForm ((k + 1) + r)) (4 * q + r) :=
        represents_prefixSquareForm_add h_4q r
      have hm_eq : 4 * q + r = m := by omega
      rw [hm_eq] at h_4qr
      exact represents_prefixSquareForm_mono (by omega : (k + 1) + r ≤ k + 4) h_4qr

/-- Linear lower bound `k ≤ prefixCoverBound k` for all `k : ℕ`. -/
theorem le_prefixCoverBound : ∀ k : ℕ, k ≤ prefixCoverBound k
  | 0 => by simp [prefixCoverBound]
  | 1 => by simp [prefixCoverBound]
  | 2 => by simp [prefixCoverBound]
  | 3 => by simp [prefixCoverBound]
  | k + 4 => by
    have ih := le_prefixCoverBound k
    simp only [prefixCoverBound]
    omega

/-- Exponential lower bound `2 ^ (k / 2 + 1) ≤ prefixCoverBound k + 2` for all `k : ℕ`. -/
theorem pow2_le_prefixCoverBound_add_2 : ∀ k : ℕ, 2 ^ (k / 2 + 1) ≤ prefixCoverBound k + 2
  | 0 => by norm_num [prefixCoverBound]
  | 1 => by norm_num [prefixCoverBound]
  | 2 => by norm_num [prefixCoverBound]
  | 3 => by norm_num [prefixCoverBound]
  | k + 4 => by
    have ih := pow2_le_prefixCoverBound_add_2 k
    have hdiv : (k + 4) / 2 + 1 = (k / 2 + 1) + 2 := by omega
    rw [hdiv, pow_add]
    simp only [prefixCoverBound]
    linarith

/-! ## Section 3: Dyadic Divisor-Product Counting, Zero Density, and Non-Universality -/

private theorem prefixValSet_0_eq (N : ℕ) : prefixValSet 0 N = {0} := by
  ext m
  simp only [prefixValSet, Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton,
    represents_prefixSquareForm_iff_prefixEval, prefixEval]
  constructor
  · rintro ⟨_, _, rfl⟩
    rfl
  · rintro rfl
    exact ⟨Nat.zero_le N, Fin.elim0, rfl⟩

private theorem prefixValSet_succ_subset_of_lt_sq {k N B : ℕ} (hN : N < B ^ 2) :
    prefixValSet (k + 1) N ⊆
      insert 0 ((Finset.Ico 1 B).biUnion
        (fun a => (prefixValSet k (N / a ^ 2)).image (fun v => a ^ 2 * (1 + v)))) := by
  intro m hm
  simp only [prefixValSet, Finset.mem_filter, Finset.mem_Iic,
    represents_prefixSquareForm_iff_prefixEval] at hm
  rcases hm with ⟨hmN, u, rfl⟩
  simp only [prefixEval] at hmN ⊢
  by_cases ha0 : u 0 = 0
  · simp [ha0]
  · rw [Finset.mem_insert]
    right
    rw [Finset.mem_biUnion]
    let a : ℕ := u 0
    let v : ℕ := prefixEval k (fun i => u i.succ)
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    have ha2_le : a ^ 2 ≤ N := by
      have h1 : 1 ≤ 1 + v := by omega
      calc
        a ^ 2 = a ^ 2 * 1 := by ring
        _ ≤ a ^ 2 * (1 + v) := Nat.mul_le_mul_left (a ^ 2) h1
        _ ≤ N := hmN
    have ha_lt : a < B := by nlinarith
    refine ⟨a, Finset.mem_Ico.mpr ⟨ha1, ha_lt⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨v, ?_, rfl⟩
    simp only [prefixValSet, Finset.mem_filter, Finset.mem_Iic,
      represents_prefixSquareForm_iff_prefixEval]
    refine ⟨?_, ⟨fun i => u i.succ, rfl⟩⟩
    have ha2_pos : 0 < a ^ 2 := by positivity
    have hv1 : 1 + v ≤ N / a ^ 2 :=
      (Nat.le_div_iff_mul_le ha2_pos).mpr (by linarith)
    omega

/-- **Dyadic Divisor-Product Counting Bound**:
For every `k, L, N : ℕ` with `N < (2 ^ L) ^ 2`, the number of integers in `[0, N]` represented
by `prefixSquareForm k` is at most `2 ^ L * (L + 1) ^ k`. -/
theorem card_prefixValSet_le_proof :
    ∀ (k : ℕ) {L N : ℕ}, N < (2 ^ L) ^ 2 → (prefixValSet k N).card ≤ 2 ^ L * (L + 1) ^ k
  | 0, L, N, _ => by
    rw [prefixValSet_0_eq, Finset.card_singleton, pow_zero, mul_one]
    exact Nat.one_le_pow L 2 (by norm_num)
  | k + 1, L, N, hN => by
    have hsub := prefixValSet_succ_subset_of_lt_sq (k := k) hN
    have hcard1 : (prefixValSet (k + 1) N).card ≤
        1 + ∑ a ∈ Finset.Ico 1 (2 ^ L), (prefixValSet k (N / a ^ 2)).card := by
      calc
        (prefixValSet (k + 1) N).card
            ≤ (insert 0 ((Finset.Ico 1 (2 ^ L)).biUnion
                (fun a => (prefixValSet k (N / a ^ 2)).image (fun v => a ^ 2 * (1 + v))))).card :=
              Finset.card_le_card hsub
        _ ≤ 1 + ((Finset.Ico 1 (2 ^ L)).biUnion
              (fun a => (prefixValSet k (N / a ^ 2)).image (fun v => a ^ 2 * (1 + v)))).card := by
              rw [Nat.add_comm]
              exact Finset.card_insert_le (0 : ℕ) _
        _ ≤ 1 + ∑ a ∈ Finset.Ico 1 (2 ^ L),
              ((prefixValSet k (N / a ^ 2)).image (fun v => a ^ 2 * (1 + v))).card :=
              Nat.add_le_add_left Finset.card_biUnion_le 1
        _ ≤ 1 + ∑ a ∈ Finset.Ico 1 (2 ^ L), (prefixValSet k (N / a ^ 2)).card :=
              Nat.add_le_add_left (Finset.sum_le_sum fun a _ => Finset.card_image_le) 1
    have h_dyadic :
        Finset.Ico 1 (2 ^ L) ⊆
          (Finset.range L).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      rcases ha with ⟨ha1, haL⟩
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 a, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact Nat.log_lt_of_lt_pow (by omega) haL
      · rw [Finset.mem_Ico]
        exact ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by norm_num) a⟩
    have h_disj :
        (↑(Finset.range L) : Set ℕ).PairwiseDisjoint
          (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_Ico.mp ha1 with ⟨h1_lo, h1_hi⟩
      rcases Finset.mem_Ico.mp ha2 with ⟨h2_lo, h2_hi⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ :=
          Nat.pow_le_pow_right (by norm_num) (by omega : j₁ + 1 ≤ j₂)
        omega
      · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ :=
          Nat.pow_le_pow_right (by norm_num) (by omega : j₂ + 1 ≤ j₁)
        omega
    have h_sum_le :
        ∑ a ∈ Finset.Ico 1 (2 ^ L), (prefixValSet k (N / a ^ 2)).card ≤
          L * (2 ^ L * (L + 1) ^ k) := by
      calc
        ∑ a ∈ Finset.Ico 1 (2 ^ L), (prefixValSet k (N / a ^ 2)).card
            ≤ ∑ a ∈ (Finset.range L).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))),
                (prefixValSet k (N / a ^ 2)).card :=
              Finset.sum_le_sum_of_subset h_dyadic
        _ = ∑ j ∈ Finset.range L,
              ∑ a ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (prefixValSet k (N / a ^ 2)).card :=
              Finset.sum_biUnion h_disj
        _ ≤ ∑ _j ∈ Finset.range L, 2 ^ L * (L + 1) ^ k := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjL : j < L := Finset.mem_range.mp hj
              have h_inner :
                  ∀ a ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
                    (prefixValSet k (N / a ^ 2)).card ≤ 2 ^ (L - j) * (L + 1) ^ k := by
                intro a ha
                have haj : 2 ^ j ≤ a := (Finset.mem_Ico.mp ha).1
                have h_div_lt : N / a ^ 2 < (2 ^ (L - j)) ^ 2 := by
                  by_contra h_ge
                  push Not at h_ge
                  have h_pow_eq : 2 ^ (L - j) * 2 ^ j = 2 ^ L := by
                    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hjL)]
                  have h_prod_le : 2 ^ L ≤ 2 ^ (L - j) * a := by
                    rw [← h_pow_eq]
                    exact Nat.mul_le_mul_left (2 ^ (L - j)) haj
                  have h_sq_le : (2 ^ L) ^ 2 ≤ N := by
                    calc
                      (2 ^ L) ^ 2 ≤ (2 ^ (L - j) * a) ^ 2 := Nat.pow_le_pow_left h_prod_le 2
                      _ = (2 ^ (L - j)) ^ 2 * a ^ 2 := by ring
                      _ ≤ (N / a ^ 2) * a ^ 2 := Nat.mul_le_mul_right (a ^ 2) h_ge
                      _ ≤ N := Nat.div_mul_le_self N (a ^ 2)
                  omega
                have h_ih := card_prefixValSet_le_proof k h_div_lt
                have h_poly : (L - j + 1) ^ k ≤ (L + 1) ^ k :=
                  Nat.pow_le_pow_left (by omega) k
                exact h_ih.trans (Nat.mul_le_mul_left (2 ^ (L - j)) h_poly)
              calc
                ∑ a ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (prefixValSet k (N / a ^ 2)).card
                    ≤ ∑ _a ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), 2 ^ (L - j) * (L + 1) ^ k :=
                      Finset.sum_le_sum h_inner
                _ = (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card * (2 ^ (L - j) * (L + 1) ^ k) := by
                      simp
                _ = 2 ^ j * (2 ^ (L - j) * (L + 1) ^ k) := by
                      rw [Nat.card_Ico]
                      have h_sub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
                        rw [pow_succ]
                        omega
                      rw [h_sub]
                _ = 2 ^ L * (L + 1) ^ k := by
                      rw [← Nat.mul_assoc, ← pow_add,
                        Nat.add_sub_of_le (Nat.le_of_lt hjL)]
        _ = L * (2 ^ L * (L + 1) ^ k) := by simp
    have h_one_le : 1 ≤ 2 ^ L * (L + 1) ^ k :=
      Nat.mul_pos (Nat.two_pow_pos L) (Nat.pow_pos (by omega : 0 < L + 1))
    calc
      (prefixValSet (k + 1) N).card
          ≤ 1 + L * (2 ^ L * (L + 1) ^ k) := Nat.le_trans hcard1 (Nat.add_le_add_left h_sum_le 1)
      _ ≤ 2 ^ L * (L + 1) ^ k + L * (2 ^ L * (L + 1) ^ k) :=
            Nat.add_le_add_right h_one_le _
      _ = 2 ^ L * (L + 1) ^ (k + 1) := by
            rw [pow_succ]
            ring

/-- Matching `⌊√X⌋` lower bound on `#([1, X] ∩ H_k(ℤ^k))` for `k ≥ 1`, confirming that the
represented set of `H_k` has positive density exponent `1/2` (`√X ≪ #([1, X] ∩ H_k(ℤ^k))`). -/
theorem sqrt_le_card_represented_prefixSquareForm_Icc {k : ℕ} (hk : 1 ≤ k) (X : ℕ) :
    Nat.sqrt X ≤ ((Finset.Icc 1 X).filter (Represents (prefixSquareForm k))).card := by
  have h_sub :
      (Finset.Icc 1 (Nat.sqrt X)).image (fun a : ℕ => a ^ 2) ⊆
        (Finset.Icc 1 X).filter (Represents (prefixSquareForm k)) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ha_sq⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
    · have hsq := Nat.sqrt_le X
      have haa : a * a ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul ha_sq ha_sq
      nlinarith
    · have h1 : Represents (prefixSquareForm 1) (a ^ 2) := by
        simpa using represents_prefixSquareForm_succ_mul (represents_prefixSquareForm_0 0) a
      exact represents_prefixSquareForm_mono hk h1
  have h_inj : Set.InjOn (fun a : ℕ => a ^ 2) ↑(Finset.Icc 1 (Nat.sqrt X)) := by
    intro a _ b _ hab
    nlinarith
  calc
    Nat.sqrt X = (Finset.Icc 1 (Nat.sqrt X)).card := by simp
    _ = ((Finset.Icc 1 (Nat.sqrt X)).image (fun a : ℕ => a ^ 2)).card :=
          (Finset.card_image_of_injOn h_inj).symm
    _ ≤ ((Finset.Icc 1 X).filter (Represents (prefixSquareForm k))).card :=
          Finset.card_le_card h_sub

private theorem sq_le_pow2 : ∀ s : ℕ, 4 ≤ s → s ^ 2 ≤ 2 ^ s
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | s + 5, _ => by
    have ih := sq_le_pow2 (s + 4) (by omega)
    have h_step : (s + 5) ^ 2 ≤ 2 * (s + 4) ^ 2 := by nlinarith
    calc
      (s + 5) ^ 2 ≤ 2 * (s + 4) ^ 2 := h_step
      _ ≤ 2 * 2 ^ (s + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (s + 5) := by rw [pow_succ]; ring

/-- Explicit finite witness bound for a missed positive integer of `prefixSquareForm k`:
for every `k : ℕ`, there exists `m ∈ [1, 4 ^ ((k + 1) * (k + 4))]` not represented by
`prefixSquareForm k`. -/
theorem exists_unrepresented_pos_prefixSquareForm (k : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ^ ((k + 1) * (k + 4)) ∧ ¬ Represents (prefixSquareForm k) m := by
  let s : ℕ := k + 4
  let L : ℕ := (k + 1) * s
  let N : ℕ := (2 ^ L) ^ 2 - 1
  have hs4 : 4 ≤ s := by omega
  have hL_pos : 1 ≤ L := by
    dsimp only [L, s]
    nlinarith
  have h4L_ge : 4 ≤ (2 ^ L) ^ 2 := by
    have h2L : 2 ≤ 2 ^ L := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL_pos
    nlinarith
  have hN_lt : N < (2 ^ L) ^ 2 := by omega
  have h_L1_le : L + 1 ≤ 2 ^ s := by
    have h1 : L + 1 ≤ s ^ 2 := by
      dsimp only [L, s]
      nlinarith
    exact h1.trans (sq_le_pow2 s hs4)
  have h_card_le : ((Finset.Icc 1 N).filter (Represents (prefixSquareForm k))).card ≤
      2 ^ ((2 * k + 1) * s) := by
    have h_sub :
        (Finset.Icc 1 N).filter (Represents (prefixSquareForm k)) ⊆ prefixValSet k N := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, prefixValSet, Finset.mem_Iic] at hm ⊢
      exact ⟨hm.1.2, hm.2⟩
    calc
      ((Finset.Icc 1 N).filter (Represents (prefixSquareForm k))).card
          ≤ (prefixValSet k N).card := Finset.card_le_card h_sub
      _ ≤ 2 ^ L * (L + 1) ^ k := card_prefixValSet_le_proof k hN_lt
      _ ≤ 2 ^ L * (2 ^ s) ^ k := Nat.mul_le_mul_left (2 ^ L) (Nat.pow_le_pow_left h_L1_le k)
      _ = 2 ^ (L + s * k) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ ((2 * k + 1) * s) := by
            congr 1
            dsimp only [L]
            ring
  have h_card_lt_N : ((Finset.Icc 1 N).filter (Represents (prefixSquareForm k))).card < N := by
    have h_sq_eq : (2 ^ L) ^ 2 = 2 ^ s * 2 ^ ((2 * k + 1) * s) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      dsimp only [L]
      ring
    have h2s : 16 ≤ 2 ^ s := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs4
    have h_pos : 1 ≤ 2 ^ ((2 * k + 1) * s) := Nat.one_le_pow _ 2 (by norm_num)
    have h_mul : 16 * 2 ^ ((2 * k + 1) * s) ≤ (2 ^ L) ^ 2 := by
      rw [h_sq_eq]
      exact Nat.mul_le_mul_right _ h2s
    omega
  have h_not_all : ¬ (∀ m ∈ Finset.Icc 1 N, Represents (prefixSquareForm k) m) := by
    intro hall
    have h_eq : (Finset.Icc 1 N).filter (Represents (prefixSquareForm k)) = Finset.Icc 1 N :=
      Finset.filter_true_of_mem hall
    rw [h_eq, Nat.card_Icc] at h_card_lt_N
    omega
  push Not at h_not_all
  rcases h_not_all with ⟨m, hm_mem, hm_not⟩
  rcases Finset.mem_Icc.mp hm_mem with ⟨hm1, hmN⟩
  have hN_le_4 : N ≤ 4 ^ ((k + 1) * (k + 4)) := by
    have h4 : (2 ^ L) ^ 2 = 4 ^ L := by
      rw [← pow_mul, mul_comm L 2, pow_mul]
      norm_num
    dsimp only [N, L, s] at h4 ⊢
    omega
  exact ⟨m, hm1, hmN.trans hN_le_4, hm_not⟩

/-- No prefix-product monomial square form `prefixSquareForm k` is universal. -/
theorem not_isUniversal_prefixSquareForm (k : ℕ) :
    ¬ IsUniversal (prefixSquareForm k) := by
  intro hU
  rcases exists_unrepresented_pos_prefixSquareForm k with ⟨m, hm1, _, hm_not⟩
  exact hm_not (hU m hm1)

/-- **Zero Natural Density of `prefixSquareForm k`**:
For every `k : ℕ`, the proportion `#([1, X] ∩ H_k(ℤ^k)) / X` of positive integers up to `X`
represented by `prefixSquareForm k` tends to `0` as `X → ∞`. -/
theorem tendsto_represented_density_prefixSquareForm_proof (k : ℕ) :
    Tendsto
      (fun X : ℕ =>
        ((((Finset.Icc 1 X).filter (Represents (prefixSquareForm k))).card : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 0) := by
  let L_fn : ℕ → ℕ := fun X => Nat.log 2 X / 2 + 2
  have hL_tendsto : Tendsto L_fn atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨2 ^ (2 * b), fun X hX => ?_⟩
    have hlog : 2 * b ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hX
    dsimp only [L_fn]
    omega
  have h_base : Tendsto (fun n : ℕ => (8 : ℝ) * ((n : ℝ) ^ k / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).const_mul
      (8 : ℝ)
  have h_upper : Tendsto (fun X : ℕ => (8 : ℝ) * ((L_fn X : ℝ) ^ k / (2 : ℝ) ^ (L_fn X)))
      atTop (𝓝 0) := h_base.comp hL_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X _
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    let t : ℕ := Nat.log 2 X
    let L : ℕ := t / 2 + 1
    have hL_fn_eq : L_fn X = L + 1 := rfl
    have ht_lt : X < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
    have ht_le : 2 ^ t ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hX_lt_sq : X < (2 ^ L) ^ 2 := by
      have h_exp : t + 1 ≤ 2 * L := by omega
      calc
        X < 2 ^ (t + 1) := ht_lt
        _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) h_exp
        _ = (2 ^ L) ^ 2 := by rw [pow_mul']
    have h_sq_le_4X : (2 ^ L) ^ 2 ≤ 4 * X := by
      have h_exp : 2 * L ≤ t + 2 := by omega
      calc
        (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [pow_mul']
        _ ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) h_exp
        _ = 4 * 2 ^ t := by rw [pow_add]; ring
        _ ≤ 4 * X := Nat.mul_le_mul_left 4 ht_le
    have h_card_le :
        ((Finset.Icc 1 X).filter (Represents (prefixSquareForm k))).card ≤
          2 ^ L * (L + 1) ^ k := by
      have h_sub :
          (Finset.Icc 1 X).filter (Represents (prefixSquareForm k)) ⊆ prefixValSet k X := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc, prefixValSet, Finset.mem_Iic] at hm ⊢
        exact ⟨hm.1.2, hm.2⟩
      exact (Finset.card_le_card h_sub).trans (card_prefixValSet_le_proof k hX_lt_sq)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have h_card_real :
        ((((Finset.Icc 1 X).filter (Represents (prefixSquareForm k))).card : ℕ) : ℝ) ≤
          (2 : ℝ) ^ L * ((L + 1 : ℕ) : ℝ) ^ k := by
      exact_mod_cast h_card_le
    have h_4X_real : ((2 : ℝ) ^ L) ^ 2 ≤ 4 * (X : ℝ) := by
      exact_mod_cast h_sq_le_4X
    rw [hL_fn_eq]
    rw [div_le_iff₀ hX_pos]
    calc
      ((((Finset.Icc 1 X).filter (Represents (prefixSquareForm k))).card : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ L * ((L + 1 : ℕ) : ℝ) ^ k := h_card_real
      _ = (((L + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (L + 1)) * (2 * ((2 : ℝ) ^ L) ^ 2) := by
            have h2L1_ne : ((2 : ℝ) ^ (L + 1)) ≠ 0 := by positivity
            rw [div_mul_eq_mul_div, eq_div_iff h2L1_ne, pow_succ]
            ring
      _ ≤ (((L + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (L + 1)) * (2 * (4 * (X : ℝ))) := by
            gcongr
      _ = 8 * (((L + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (L + 1)) * (X : ℝ) := by
            ring

end TruthMines.Results.MonomialSquareForms
