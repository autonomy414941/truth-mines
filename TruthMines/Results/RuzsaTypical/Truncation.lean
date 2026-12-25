module

public import TruthMines.Results.RuzsaTypical.Sieve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Retaining a fixed fraction of the Euler product

The first moment of the log of a squarefree modulus controls the weight
discarded at the cutoff. The estimate for the sum of `log p / p` follows
by counting multiples of each prime up to `Y`.
-/

open Finset

@[expose] public noncomputable section

namespace TruthMines.Results.RuzsaTypical

variable {P : Finset ℕ} {Y : ℕ} {μ : ℕ → ℝ}

private theorem log_divisors_le {n : ℕ} (hn : 0 < n) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ p ∈ P, (if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  let S := P.filter (· ∣ n)
  have hp : ∀ p ∈ S, Nat.Prime p := fun p h ↦ hP p (mem_filter.mp h).1
  have hsub : S ⊆ n.primeFactors := fun p h ↦
    Nat.mem_primeFactors.mpr ⟨hp p h, (mem_filter.mp h).2, hn.ne'⟩
  have hle : modulus S ≤ n := Nat.le_of_dvd hn
    ((prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n))
  have h := Real.log_le_log (by exact_mod_cast modulus_pos hp : 0 < (modulus S : ℝ))
    (show (modulus S : ℝ) ≤ n by exact_mod_cast hle)
  rw [← sum_filter]
  rwa [modulus, Nat.cast_prod, Real.log_prod (fun p h ↦ by
    exact_mod_cast (hp p h).ne_zero)] at h

private theorem multiples_card_ge {p : ℕ} (hp : 0 < p) (hY : p ≤ Y) :
    (Y : ℝ) / p ≤ 2 * (((Icc 1 Y).filter (p ∣ ·)).card : ℝ) := by
  have hsub : (Icc 1 (Y / p)).image (p * ·) ⊆ (Icc 1 Y).filter (p ∣ ·) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hk₁,
      (Nat.mul_le_mul_left p hk₂).trans (Nat.mul_div_le Y p)⟩, dvd_mul_right p k⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h), Nat.card_Icc,
    Nat.add_sub_cancel] at hc
  have h₁ := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (Y / p))
  have h₂ : Y ≤ 2 * ((Icc 1 Y).filter (p ∣ ·)).card * p :=
    h₁.le.trans (Nat.mul_le_mul_right _ (by have := Nat.div_pos hY hp; omega))
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h₂)

private theorem sum_log_prime_le (hy : 0 < Y) (hP : ∀ p ∈ P, Nat.Prime p)
    (hY : ∀ p ∈ P, p ≤ Y) :
    ∑ p ∈ P, 1 / (p : ℝ) * Real.log p ≤ 2 * Real.log Y := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Y by positivity)
  calc
    _ ≤ 2 * ∑ p ∈ P, ∑ n ∈ Icc 1 Y, (if p ∣ n then Real.log p else 0) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro p hp
      have hl := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast (hP p hp).one_lt.le)
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, mul_one,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (multiples_card_ge (hP p hp).pos (hY p hp)) hl
    _ ≤ 2 * ∑ _n ∈ Icc 1 Y, Real.log Y := by
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn ↦ ?_) (by norm_num)
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      exact (log_divisors_le hn₁ hP).trans
        (Real.log_le_log (by exact_mod_cast hn₁) (by exact_mod_cast hn₂))
    _ = _ := by simp [mul_left_comm]

private theorem log_moment (hP : ∀ p ∈ P, Nat.Prime p) (hm : ∀ p ∈ P, 0 ≤ μ p) :
    ∑ U ∈ P.powerset, (∏ p ∈ U, μ p) * Real.log (modulus U) ≤
      (∏ p ∈ P, (1 + μ p)) * ∑ p ∈ P, μ p * Real.log p := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p P hnot ih =>
    have hp := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq ↦ hP q (mem_insert_of_mem hq)
    have hmp := hm p (mem_insert_self _ _)
    have hm' : ∀ q ∈ P, 0 ≤ μ q := fun q hq ↦ hm q (mem_insert_of_mem hq)
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
    let L := ∑ U ∈ P.powerset, (∏ q ∈ U, μ q) * Real.log (modulus U)
    let R := ∏ q ∈ P, (1 + μ q)
    have hr : 0 ≤ R := prod_nonneg fun q hq ↦ add_nonneg zero_le_one (hm' q hq)
    rw [sum_powerset_insert hnot, prod_insert hnot, sum_insert hnot]
    have he : ∑ U ∈ P.powerset, (∏ q ∈ insert p U, μ q) * Real.log (modulus (insert p U)) =
        μ p * Real.log p * R + μ p * L := by
      unfold R L
      rw [prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun U hU ↦ ?_
      have hs := mem_powerset.mp hU
      have hpu : p ∉ U := fun h ↦ hnot (hs h)
      have hd := modulus_pos (P := U) (fun q hq ↦ hP' q (hs hq))
      rw [prod_insert hpu, show modulus (insert p U) = p * modulus U from prod_insert hpu,
        Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by positivity)]
      ring
    rw [he]
    have hL : L ≤ R * ∑ q ∈ P, μ q * Real.log q := ih hP' hm'
    change L + (μ p * Real.log p * R + μ p * L) ≤ (1 + μ p) * R * _
    linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ 1 + μ p by positivity),
      show 0 ≤ μ p ^ 2 * Real.log p * R by positivity]

/-- Cutting the product expansion at modulus `Y^8` retains at least half the weight. -/
theorem mass_truncation (hy : 1 < Y) (hP : ∀ p ∈ P, Nat.Prime p) (hY : ∀ p ∈ P, p ≤ Y)
    (hm : ∀ p ∈ P, 0 ≤ μ p) (hu : ∀ p ∈ P, μ p ≤ 1 / (p : ℝ)) :
    ∏ p ∈ P, (1 + μ p) ≤ 2 * mass P (Y ^ 8) μ := by
  let R := ∏ p ∈ P, (1 + μ p)
  have hr : 0 ≤ R := prod_nonneg fun q hq ↦ add_nonneg zero_le_one (hm q hq)
  have hly := Real.log_pos (show (1 : ℝ) < Y by exact_mod_cast hy)
  have hw : ∑ p ∈ P, μ p * Real.log p ≤ 2 * Real.log Y := by
    refine le_trans (sum_le_sum fun p hp ↦ ?_) (sum_log_prime_le (by omega) hP hY)
    exact mul_le_mul_of_nonneg_right (hu p hp)
      (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))
  have hl := (log_moment hP hm).trans (mul_le_mul_of_nonneg_left hw hr)
  have hZ : Real.log (↑(Y ^ 8) : ℝ) = 8 * Real.log Y := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have he : R * (8 * Real.log Y) ≤ mass P (Y ^ 8) μ * (8 * Real.log Y) +
      ∑ U ∈ P.powerset, (∏ p ∈ U, μ p) * Real.log (modulus U) := by
    unfold R mass supports
    rw [prod_one_add, sum_mul, sum_mul, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro U hU
    have hs := mem_powerset.mp hU
    have hd := modulus_pos (P := U) (fun q hq ↦ hP q (hs hq))
    have hw' : 0 ≤ ∏ p ∈ U, μ p := prod_nonneg fun p hp ↦ hm p (hs hp)
    split
    · exact le_add_of_nonneg_right (mul_nonneg hw' (Real.log_nonneg (by exact_mod_cast hd)))
    · next hn =>
      rw [zero_add, ← hZ]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by exact_mod_cast (lt_of_not_ge hn).le)) hw'
  apply le_of_mul_le_mul_right _ hly
  change R * Real.log Y ≤ _
  linarith only [he, hl, mul_nonneg hr hly.le]

end TruthMines.Results.RuzsaTypical
