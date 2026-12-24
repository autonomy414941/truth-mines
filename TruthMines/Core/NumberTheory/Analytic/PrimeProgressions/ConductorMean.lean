module

public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.VaughanMeanValue
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSumsCommon

/-!
# Induced character errors

The conductor reduction of von Mangoldt sums includes precisely the possible
prime-power terms at primes dividing the larger modulus. The principal term
is preserved under induction.

Reference: R. C. Vaughan, lecture notes on the Bombieri–Vinogradov theorem,
pp. 3–5 (https://personal.science.psu.edu/rcv4/Bombieri.pdf).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset ArithmeticFunction DirichletCharacter

private theorem primePower_dvd_modulus_pow {q n X : ℕ} (hn : n ≤ X)
    (hp : IsPrimePow n) (hc : ¬ n.Coprime q) : n ∣ q ^ Nat.clog 2 X := by
  obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  have hd : p ∣ q := by
    rw [Nat.coprime_pow_left_iff hk, hprime.coprime_iff_not_dvd] at hc
    exact not_not.mp hc
  have hb : 2^k ≤ 2^Nat.clog 2 X :=
    ((Nat.pow_le_pow_left hprime.two_le k).trans hn).trans (Nat.le_pow_clog (by norm_num) X)
  have hkl : k ≤ Nat.clog 2 X := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hb
  exact (pow_dvd_pow_of_dvd hd k).trans (Nat.pow_dvd_pow q hkl)

/-- Lowering a character to its native primitive conductor changes the von
Mangoldt sum by at most the logarithmic contribution of excluded prime powers. -/
theorem norm_mangoldt_induction_sub_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X y : ℕ) (hy : y ≤ X) :
    ‖(∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)) -
      ∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n : ℂ)‖ ≤
      (Nat.clog 2 X : ℝ) * Real.log q := by
  classical
  let s := (Ioc 0 y).filter fun n => Λ n ≠ 0 ∧ ¬ n.Coprime q
  have hs : s ⊆ (q ^ Nat.clog 2 X).divisors := by
    intro n hn
    obtain ⟨hn1,hn2,hn3⟩ := mem_filter.mp hn
    exact Nat.mem_divisors.mpr ⟨primePower_dvd_modulus_pow
      ((mem_Ioc.mp hn1).2.trans hy) (vonMangoldt_ne_zero_iff.mp hn2) hn3,
      pow_ne_zero _ (NeZero.ne q)⟩
  have hzero (n : ℕ) (hn : n ∈ Ioc 0 y) (hns : n ∉ s) :
      χ n * (Λ n : ℂ) - χ.primitiveCharacter n * (Λ n : ℂ) = 0 := by
    by_cases hΛ : Λ n = 0
    · simp [hΛ]
    have hc : n.Coprime q := by
      by_contra h
      exact hns (mem_filter.mpr ⟨hn,hΛ,h⟩)
    have he := χ.primitiveCharacter_apply_of_isCoprime
      (show IsCoprime (n:ℤ) (q:ℤ) by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hc))
    push_cast at he
    rw [he,sub_self]
  rw [← sum_sub_distrib]
  have heq :
      (∑ n ∈ Ioc 0 y, (χ n * (Λ n:ℂ) - χ.primitiveCharacter n * (Λ n:ℂ))) =
        ∑ n ∈ s, (χ n * (Λ n:ℂ) - χ.primitiveCharacter n * (Λ n:ℂ)) := by
    exact (sum_subset (filter_subset _ _) fun n hn hns => hzero n hn hns).symm
  rw [heq]
  calc
    _ ≤ ∑ n ∈ s, Λ n := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      have hc := (mem_filter.mp hn).2.2
      have hnunit : ¬ IsUnit (n:ZMod q) := by simpa [ZMod.isUnit_iff_coprime] using hc
      rw [MulChar.map_nonunit _ hnunit, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)
    _ ≤ ∑ n ∈ (q ^ Nat.clog 2 X).divisors, Λ n :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => vonMangoldt_nonneg
    _ = _ := by rw [vonMangoldt_sum, Nat.cast_pow, Real.log_pow]

private theorem primitiveCharacter_eq_one_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : χ.primitiveCharacter = 1 ↔ χ = 1 := by
  have : NeZero χ.conductor :=
    ⟨fun h => NeZero.ne q (conductor_eq_zero_iff_level_eq_zero.mp h)⟩
  rw [eq_one_iff_conductor_eq_one, eq_one_iff_conductor_eq_one,
    (isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive]

open Classical in
/-- The corrected von Mangoldt error after primitive induction, including
the principal-character term. -/
theorem norm_mangoldt_error_induced_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X y : ℕ) (hy : y ≤ X) :
    ‖(∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)) - (if χ = 1 then (y:ℂ) else 0)‖ ≤
    ‖(∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n : ℂ)) -
      (if χ.primitiveCharacter = 1 then (y:ℂ) else 0)‖ +
      (Nat.clog 2 X : ℝ) * Real.log q := by
  classical
  rw [primitiveCharacter_eq_one_iff χ]
  set a : ℂ := ∑ n ∈ Ioc 0 y, χ n * (Λ n:ℂ)
  set b : ℂ := ∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n:ℂ)
  set c : ℂ := if χ = 1 then (y:ℂ) else 0
  rw [show a-c=(b-c)+(a-b) by ring]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_mangoldt_induction_sub_le χ X y hy) _)

end TruthMines.Core.NumberTheory.Analytic
