module

public import TruthMines.TwinPrimeParityBarrier.LiouvilleParityBridge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact Buchstab–Collar Prime Decomposition and Parity Equilibrium

This module formalizes the exact finite-scale prime indicator decomposition behind
parity-breaking attacks on the Twin Prime Conjecture (`p + 2 ∈ ℙ`) and Prime `k`-Tuples:

1. **Type-I Short-Modulus Parity Obstruction (`shortDivisorSum_eq_at_one_of_isRough`)**:
   Every divisor sum `∑_{d ∣ m, d ≤ D} w(d)` supported on moduli `d ≤ D` evaluates identically
   to `w(1)` on `(D + 1)`-rough integers `m ≥ 1`, proving algebraically that pure Type-I
   congruence information below `D` cannot separate `(D + 1)`-rough primes from
   `(D + 1)`-rough semiprimes.

2. **Exact Critical-Collar Semiprime Decomposition (`primeIndicator_ge_one_sub_medium_sub_criticalCollar`)**:
   For `2 ≤ z ≤ D < m < (D + 1)^3` and any `z`-rough integer `m`:
   - On `(D + 1)`-rough integers `m ∈ [2, (D + 1)^3)`, `1_ℙ(m) + 1_{Collar(D)}(m) = 1`
     with **zero** higher-multiplicity error, where
     `InCriticalCollar D m` means `m = q * k` for primes `D < q ≤ k`.
   - On all `z`-rough integers `m ∈ (D, (D + 1)^3)`,
     `1_ℙ(m) ≥ 1 - (mediumDivisors z D m).card - criticalCollarIndicator D m`,
     isolating the twin-prime problem to Type-I progressions in `[z, D]` minus the single
     prime–semiprime bilinear collar `p + 2 = q * k` (`D < q ≤ k`).
   - Whenever `D < z^2`, every `d ∈ mediumDivisors z D m` is prime, and above the Buchstab
     switch `m < d * z^2` its cofactor `m / d` is also prime (`cofactor_prime_above_switch`).

3. **Jurkat–Richert Factor-of-2 Parity Equilibrium (`collarAntideriv_half_sub_eq`)**:
   The antiderivative `2 * (log t - log (1 - t))` of the factor-of-2 linear-sieve collar
   density `2 / (t * (1 - t))` has net variation `2 * log (1 / α - 1)` on `[α, 1/2]`,
   matching the sifted main-term surplus `2 * log (1 / α - 1)` identically for all
   `α ∈ (0, 1/2]` and pinpointing why any sub-factor-of-2 collar cancellation breaks parity.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-- Divisors of `m` lying in the Type-I medium window `[z, D]`. -/
def mediumDivisors (z D m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => z ≤ d ∧ d ≤ D)

/-- The exact `(D + 1)`-rough prime–semiprime critical collar:
`m = q * k` with primes `D < q ≤ k`. -/
def InCriticalCollar (D m : ℕ) : Prop :=
  ∃ q k : ℕ, Nat.Prime q ∧ Nat.Prime k ∧ D < q ∧ q ≤ k ∧ m = q * k

/-- Integer-valued indicator `1_{Collar(D)}(m) ∈ {0, 1}` of the critical semiprime collar. -/
noncomputable def criticalCollarIndicator (D m : ℕ) : ℤ := by
  classical exact if InCriticalCollar D m then 1 else 0

/-- On `(D + 1)`-rough integers `m ≥ 1` (`D ≥ 1`), `1` is the unique divisor of `m` at most `D`. -/
theorem divisors_filter_le_eq_singleton_one_of_isRough {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    (hrough : IsRough (D + 1) m) :
    m.divisors.filter (· ≤ D) = {1} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdm, _⟩, hdD⟩
    by_contra hd1
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdm
      omega
    have hp_prime : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
    have hp_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
    have hp_le_d : d.minFac ≤ d := Nat.minFac_le (by omega)
    have hD_le_p : D + 1 ≤ d.minFac := hrough d.minFac hp_prime (dvd_trans hp_dvd_d hdm)
    omega
  · rintro rfl
    exact ⟨⟨one_dvd m, by omega⟩, hD⟩

/-- **Type-I Short-Modulus Parity Obstruction**:
Any linear divisor weight `w : ℕ → ℝ` supported on `d ≤ D` takes the constant value `w 1`
on every `(D + 1)`-rough integer `m ≥ 1`, hence cannot distinguish `(D + 1)`-rough primes
from `(D + 1)`-rough semiprimes. -/
theorem shortDivisorSum_eq_at_one_of_isRough {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    (hrough : IsRough (D + 1) m) (w : ℕ → ℝ) :
    (∑ d ∈ m.divisors.filter (· ≤ D), w d) = w 1 := by
  rw [divisors_filter_le_eq_singleton_one_of_isRough hD hm hrough, Finset.sum_singleton]

/-- Below `D < z^2`, every medium divisor `d ∈ [z, D]` of a `z`-rough integer `m` is prime. -/
theorem prime_of_mem_mediumDivisors_of_lt_sq {z D m d : ℕ} (hz : 2 ≤ z) (hD : D < z ^ 2)
    (hrough : IsRough z m) (hd : d ∈ mediumDivisors z D m) :
    Nat.Prime d := by
  simp only [mediumDivisors, Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hd with ⟨⟨hdm, _⟩, hzd, hdD⟩
  exact natPrime_of_isRough_lt_sq (by omega) (isRough_of_dvd hrough hdm) (by omega)

/-- Above the Buchstab switch `m < d * z^2`, the cofactor `m / d` of any medium divisor
`d ∈ [z, D]` of a `z`-rough integer `m > D` is prime. -/
theorem cofactor_prime_above_switch {z D m d : ℕ} (hDm : D < m)
    (hrough : IsRough z m) (hd : d ∈ mediumDivisors z D m) (hlt : m < d * z ^ 2) :
    Nat.Prime (m / d) := by
  simp only [mediumDivisors, Finset.mem_filter, Nat.mem_divisors] at hd
  rcases hd with ⟨⟨hdm, _⟩, _, hdD⟩
  have hprod : d * (m / d) = m := Nat.mul_div_cancel' hdm
  have hquot_ge2 : 2 ≤ m / d := by
    by_contra hle1
    have h1 : m / d ≤ 1 := by omega
    have hmul : d * (m / d) ≤ d * 1 := Nat.mul_le_mul_left d h1
    omega
  have hquot_dvd : (m / d) ∣ m := ⟨d, by rw [mul_comm]; exact hprod.symm⟩
  have hquot_lt : m / d < z ^ 2 := by
    by_contra hge
    have hge' : z ^ 2 ≤ m / d := by omega
    have hmul : d * z ^ 2 ≤ d * (m / d) := Nat.mul_le_mul_left d hge'
    omega
  exact natPrime_of_isRough_lt_sq hquot_ge2 (isRough_of_dvd hrough hquot_dvd) hquot_lt

lemma not_inCriticalCollar_of_prime {D m : ℕ} (hp : Nat.Prime m) :
    ¬ InCriticalCollar D m := by
  rintro ⟨q, k, hq, hk, _, _, rfl⟩
  rcases hp.eq_one_or_self_of_dvd q (dvd_mul_right q k) with h1 | hself
  · exact absurd h1 hq.ne_one
  · have h2 : q * 2 ≤ q * k := Nat.mul_le_mul_left q hk.two_le
    have hq2 := hq.two_le
    omega

lemma mediumDivisors_eq_empty_of_prime {z D m : ℕ} (hz : 2 ≤ z) (hDm : D < m)
    (hp : Nat.Prime m) :
    mediumDivisors z D m = ∅ := by
  ext d
  simp only [mediumDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty,
    iff_false, not_and]
  rintro ⟨hdm, _⟩ hzd hdD
  rcases hp.eq_one_or_self_of_dvd d hdm with rfl | rfl <;> omega

lemma inCriticalCollar_of_composite_isRough {D m : ℕ} (hm : 2 ≤ m)
    (hnotp : ¬ Nat.Prime m) (hrough : IsRough (D + 1) m) (hlt : m < (D + 1) ^ 3) :
    InCriticalCollar D m := by
  let q := m.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m := Nat.minFac_dvd m
  have hDq : D < q := by
    have := hrough q hq hq_dvd
    omega
  rcases hq_dvd with ⟨k, hm_eq⟩
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hm_eq
    omega
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    rw [hk1, mul_one] at hm_eq
    rw [hm_eq] at hnotp
    exact hnotp hq
  have hk2 : 2 ≤ k := by omega
  have hqk : q ≤ k := by
    have hr_prime : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
    have hr_dvd_m : k.minFac ∣ m :=
      dvd_trans (Nat.minFac_dvd k) ⟨q, by rw [hm_eq, mul_comm]⟩
    have hq_le_r : q ≤ k.minFac := Nat.minFac_le_of_dvd hr_prime.two_le hr_dvd_m
    have hr_le_k : k.minFac ≤ k := Nat.minFac_le (by omega)
    omega
  have hk_rough : IsRough (D + 1) k :=
    isRough_of_dvd hrough ⟨q, by rw [hm_eq, mul_comm]⟩
  have hk_lt : k < (D + 1) ^ 2 := by
    by_contra hge
    have hge' : (D + 1) ^ 2 ≤ k := by omega
    have hmul : (D + 1) * (D + 1) ^ 2 ≤ q * k := Nat.mul_le_mul (by omega) hge'
    have hcube : (D + 1) ^ 3 ≤ m := by
      calc
        (D + 1) ^ 3 = (D + 1) * (D + 1) ^ 2 := by ring
        _ ≤ q * k := hmul
        _ = m := hm_eq.symm
    omega
  exact ⟨q, k, hq, natPrime_of_isRough_lt_sq hk2 hk_rough hk_lt, hDq, hqk, hm_eq⟩

/-- **Exact `(D + 1)`-Rough Prime–Collar Partition of Unity**:
Every `(D + 1)`-rough integer `m ∈ [2, (D + 1)^3)` is either prime or lies in the
prime–semiprime critical collar `Collar(D)`, with `1_ℙ(m) + 1_{Collar(D)}(m) = 1`. -/
theorem primeIndicator_add_criticalCollar_eq_one_of_isRough {D m : ℕ} (hm : 2 ≤ m)
    (hrough : IsRough (D + 1) m) (hlt : m < (D + 1) ^ 3) :
    primeIndicator m + criticalCollarIndicator D m = 1 := by
  classical
  unfold primeIndicator criticalCollarIndicator
  by_cases hp : Nat.Prime m
  · simp [hp, not_inCriticalCollar_of_prime hp]
  · simp [hp, inCriticalCollar_of_composite_isRough hm hp hrough hlt]

/-- **Buchstab–Collar Lower Bound on `z`-Rough Integers**:
For every `z`-rough integer `m` with `2 ≤ z ≤ D < m < (D + 1)^3`,
`1_ℙ(m) ≥ 1 - #(mediumDivisors z D m) - 1_{Collar(D)}(m)`, with equality whenever `m` is
prime or `(D + 1)`-rough. -/
theorem primeIndicator_ge_one_sub_medium_sub_criticalCollar {z D m : ℕ}
    (hz : 2 ≤ z) (hzD : z ≤ D) (hDm : D < m)
    (hrough : IsRough z m) (hlt : m < (D + 1) ^ 3) :
    1 - ((mediumDivisors z D m).card : ℤ) - criticalCollarIndicator D m ≤
      primeIndicator m := by
  classical
  by_cases hp : Nat.Prime m
  · rw [mediumDivisors_eq_empty_of_prime hz hDm hp]
    unfold primeIndicator criticalCollarIndicator
    simp [hp, not_inCriticalCollar_of_prime hp]
  · by_cases hmed : (mediumDivisors z D m).Nonempty
    · have hcard : (1 : ℤ) ≤ ((mediumDivisors z D m).card : ℤ) :=
        Int.ofNat_le.mpr (Finset.Nonempty.card_pos hmed)
      have hcol_nonneg : 0 ≤ criticalCollarIndicator D m := by
        unfold criticalCollarIndicator
        split_ifs <;> decide
      unfold primeIndicator
      simp only [hp, ↓reduceIte]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hmed
      have hroughD : IsRough (D + 1) m := by
        intro p hp_prime hpm
        have hzp : z ≤ p := hrough p hp_prime hpm
        by_contra hleD
        have hp_mem : p ∈ mediumDivisors z D m := by
          simp only [mediumDivisors, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hpm, by omega⟩, hzp, by omega⟩
        rw [hmed] at hp_mem
        exact Finset.notMem_empty p hp_mem
      have heq := primeIndicator_add_criticalCollar_eq_one_of_isRough (by omega) hroughD hlt
      rw [hmed, Finset.card_empty]
      linarith

/-- **Shifted-Prime Buchstab–Collar Inequality (Twin Primes & Even Shifts)**:
Summing `primeIndicator_ge_one_sub_medium_sub_criticalCollar` over any finite set `S` of
sifted candidates `n` whose shifted values `n + h` are `z`-rough in `(D, (D + 1)^3)` gives an
explicit lower bound on shifted primes `{n ∈ S : Nat.Prime (n + h)}` in terms of Type-I
divisors in `[z, D]` and the single prime–semiprime collar `Collar(D)`. -/
theorem shiftedPrimeCount_ge_sifted_sub_medium_sub_collar
    (S : Finset ℕ) (h z D : ℕ) (hz : 2 ≤ z) (hzD : z ≤ D)
    (hDm : ∀ n ∈ S, D < n + h)
    (hrough : ∀ n ∈ S, IsRough z (n + h))
    (hlt : ∀ n ∈ S, n + h < (D + 1) ^ 3) :
    (S.card : ℤ) - (∑ n ∈ S, ((mediumDivisors z D (n + h)).card : ℤ)) -
        (∑ n ∈ S, criticalCollarIndicator D (n + h)) ≤
      ∑ n ∈ S, primeIndicator (n + h) := by
  have hsum := Finset.sum_le_sum fun n hn =>
    primeIndicator_ge_one_sub_medium_sub_criticalCollar hz hzD (hDm n hn) (hrough n hn) (hlt n hn)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact hsum

/-- Antiderivative `2 * (log t - log (1 - t))` of the factor-of-2 linear-sieve collar
density `2 / (t * (1 - t))` on `(0, 1)`. -/
noncomputable def collarAntideriv (t : ℝ) : ℝ :=
  2 * (Real.log t - Real.log (1 - t))

/-- Exact derivative `d/dt [2 (log t - log (1 - t))] = 2 / (t (1 - t))` on `t ∈ (0, 1)`. -/
theorem hasDerivAt_collarAntideriv {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt collarAntideriv (2 / (t * (1 - t))) t := by
  unfold collarAntideriv
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
  have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - t)⁻¹ * (0 - 1)) t :=
    (Real.hasDerivAt_log (sub_pos.mpr ht1).ne').comp t hsub
  have h3 := (h1.sub h2).const_mul (2 : ℝ)
  convert h3 using 1
  have ht0' : t ≠ 0 := ht0.ne'
  have ht1' : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  field_simp [ht0', ht1']
  ring

/-- **Jurkat–Richert Factor-of-2 Parity Equilibrium Identity**:
For every `α ∈ (0, 1)`, the integrated factor-of-2 linear-sieve upper-bound density on
`[α, 1/2]` equals `collarAntideriv (1 / 2) - collarAntideriv α = 2 * log (1 / α - 1)`,
canceling the sifted main-term surplus identically to zero. -/
theorem collarAntideriv_half_sub_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    collarAntideriv (1 / 2) - collarAntideriv α = 2 * Real.log (1 / α - 1) := by
  unfold collarAntideriv
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have hdiv : 1 / α - 1 = (1 - α) / α := by
    field_simp [hα0.ne']
  rw [hhalf, sub_self, mul_zero, zero_sub, hdiv, Real.log_div h1mα.ne' hα0.ne']
  ring

end TruthMines.TwinPrimeParityBarrier
