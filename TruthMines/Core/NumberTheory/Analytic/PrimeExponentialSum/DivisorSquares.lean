module

public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds

/-!
# The second moment of the divisor function

`∑_{n ≤ N} d(n)² ≤ N (1 + log N)³`, for the number `d(n)` of divisors of `n`. The existing Core
bounds for `h^{ω(d)}` run over the divisors of a squarefree number; this one runs over all integers
up to `N`.
-/

@[expose] public section

open Finset

namespace TruthMines.Core.NumberTheory.Analytic

private lemma sum_gcd_div_mul_le (N : ℕ) :
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (Nat.gcd a b : ℝ) / (a * b) ≤
      (∑ d ∈ Icc 1 N, (d : ℝ)⁻¹) ^ 3 := by
  have h1 : (∑ d ∈ Icc 1 N, (d : ℝ)⁻¹) ^ 3 =
      ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), (x.1 : ℝ)⁻¹ * ((x.2.1 : ℝ)⁻¹ * (x.2.2 : ℝ)⁻¹) := by
    rw [sum_product, pow_succ', sq, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_product, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_sum]
  rw [h1, ← sum_product']
  have h2 : ∀ x ∈ Ioc 0 N ×ˢ Ioc 0 N, (Nat.gcd x.1 x.2 : ℝ) / (x.1 * x.2) =
      ((Nat.gcd x.1 x.2 : ℕ) : ℝ)⁻¹ *
        (((x.1 / Nat.gcd x.1 x.2 : ℕ) : ℝ)⁻¹ * ((x.2 / Nat.gcd x.1 x.2 : ℕ) : ℝ)⁻¹) := by
    rintro ⟨a, b⟩ hx
    simp only [mem_product, mem_Ioc] at hx
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ hx.1.1
    have hg' : (Nat.gcd a b : ℝ) ≠ 0 := by positivity
    have ha : (a : ℝ) ≠ 0 := by have := hx.1.1; positivity
    have hb : (b : ℝ) ≠ 0 := by have := hx.2.1; positivity
    dsimp only
    rw [Nat.cast_div (Nat.gcd_dvd_left a b) hg', Nat.cast_div (Nat.gcd_dvd_right a b) hg']
    field_simp
  rw [sum_congr rfl h2]
  refine sum_le_sum_of_injOn
    (fun x : ℕ × ℕ ↦ (Nat.gcd x.1 x.2, x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h3, h4, h5⟩ := h
    have h6 := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have h7 := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    rw [h4, h3, Nat.div_mul_cancel (Nat.gcd_dvd_left a' b')] at h6
    rw [h5, h3, Nat.div_mul_cancel (Nat.gcd_dvd_right a' b')] at h7
    rw [h6, h7]
  · intro y hy
    rw [mem_image] at hy
    obtain ⟨⟨a, b⟩, hx, rfl⟩ := hy
    simp only [mem_product, mem_Ioc] at hx
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ hx.1.1
    have hga := Nat.le_of_dvd hx.1.1 (Nat.gcd_dvd_left a b)
    have hgb := Nat.le_of_dvd hx.2.1 (Nat.gcd_dvd_right a b)
    simp only [mem_product, mem_Icc]
    exact ⟨⟨hg, hga.trans hx.1.2⟩,
      ⟨Nat.div_pos hga hg, (Nat.div_le_self _ _).trans hx.1.2⟩,
      ⟨Nat.div_pos hgb hg, (Nat.div_le_self _ _).trans hx.2.2⟩⟩
  · exact fun _ _ ↦ le_rfl
  · intros
    positivity

/-- The mean square of the divisor function: `∑_{n ≤ N} d(n)² ≤ N (1 + log N)³`. -/
theorem sum_card_divisors_sq_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (#n.divisors : ℝ) ^ 2 ≤ N * (1 + Real.log N) ^ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : ∀ n ∈ Ioc 0 N, (#n.divisors : ℝ) ^ 2 =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, if a ∣ n ∧ b ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    rw [mem_Ioc] at hn
    have h2 : n.divisors = (Ioc 0 N).filter (· ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      refine ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn.1, (Nat.le_of_dvd hn.1 h.1).trans hn.2⟩, h.1⟩,
        fun h ↦ ⟨h.2, hn.1.ne'⟩⟩
    rw [h2, card_filter, Nat.cast_sum, sq, sum_mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [ha, hb]
  have h3 : ∀ a ∈ Ioc 0 N, ∀ b ∈ Ioc 0 N,
      ∑ n ∈ Ioc 0 N, (if a ∣ n ∧ b ∣ n then (1 : ℝ) else 0) ≤
        N * ((Nat.gcd a b : ℝ) / (a * b)) := by
    intro a ha b hb
    rw [mem_Ioc] at ha hb
    have h4 : ∑ n ∈ Ioc 0 N, (if a ∣ n ∧ b ∣ n then (1 : ℝ) else 0) = (N / Nat.lcm a b : ℕ) := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [Nat.lcm_dvd_iff]
      split_ifs <;> simp
    have h5 : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = a * b := by
      exact_mod_cast Nat.gcd_mul_lcm a b
    have h6 : (0 : ℝ) < Nat.gcd a b := by
      exact_mod_cast Nat.gcd_pos_of_pos_left _ ha.1
    rw [h4, ← h5, div_mul_cancel_left₀ h6.ne', ← div_eq_mul_inv]
    exact Nat.cast_div_le
  calc ∑ n ∈ Ioc 0 N, (#n.divisors : ℝ) ^ 2
      = ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, (if a ∣ n ∧ b ∣ n then (1 : ℝ) else 0) := by
        rw [sum_congr rfl h1, sum_comm]
        exact sum_congr rfl fun a _ ↦ sum_comm
    _ ≤ ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, N * ((Nat.gcd a b : ℝ) / (a * b)) :=
        sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ h3 a ha b hb
    _ = N * ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (Nat.gcd a b : ℝ) / (a * b) := by
        simp only [mul_sum]
    _ ≤ N * (1 + Real.log N) ^ 3 := by
        refine mul_le_mul_of_nonneg_left ((sum_gcd_div_mul_le N).trans ?_) (Nat.cast_nonneg N)
        exact pow_le_pow_left₀ (sum_nonneg fun d _ ↦ by positivity) (Sieve.sum_inv_le_log N hN) 3

end TruthMines.Core.NumberTheory.Analytic
