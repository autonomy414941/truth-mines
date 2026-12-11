import TruthMines.ErdosMoserPowerSum.MoserHarmonicRabbitsAndObstruction

/-!
# Moser's Third & Fourth Harmonic Rabbits (`2 m - 1`, `2 m + 1`), Joint Squarefreeness of `M = (m^2 - 1)(4 m^2 - 1) / 12`, and the Kellner–Erdős–Moser Integer-Ratio Equation `a S_k(m) = m^k`

This module completes Leo Moser's four harmonic congruences (*Scripta Math.* **19** (1953), 84–88;
Pieter Moree, *Amer. Math. Monthly* **118** (2011), 364–370) and extends the framework to
Bernd C. Kellner's 2011 integer-ratio conjecture `S_k(m) ∣ S_k(m + 1)` (`a * S_k(m) = m^k`):

1. **Moser's Third & Fourth Harmonic Rabbits (`moser_third_and_fourth_rabbits`)**:
   - Proves symmetric reflection congruences for even exponents `k`:
     `((S_k(2 m - 1) : ℕ) : ZMod (2 m - 1)) = 2 * ((S_k(m) : ℕ) : ZMod (2 m - 1))` and
     `((S_k(2 m + 1) : ℕ) : ZMod (2 m + 1)) = 2 * ((S_k(m + 1) : ℕ) : ZMod (2 m + 1))`.
   - Deduces via Fermat's little theorem and `powerSum_zmod_prime_of_dvd` that for every nontrivial
     Erdős–Moser solution `(m, k) ≠ (3, 1)`:
     * `2 m - 1` is squarefree (`∀ p, Nat.Prime p → ¬ (p^2 ∣ 2 m - 1)`), and every prime
       `p ∣ (2 m - 1)` satisfies `p ≠ 2`, `(p - 1) ∣ k`, and `p ∣ ((2 m - 1) / p + 2)`;
     * `2 m + 1` is squarefree (`∀ p, Nat.Prime p → ¬ (p^2 ∣ 2 m + 1)`), and every prime
       `p ∣ (2 m + 1)` satisfies `p ≠ 2`, `(p - 1) ∣ k`, and `p ∣ ((2 m + 1) / p + 4)`.

2. **Joint Squarefreeness & Base-Coprimality of Moser's Master Auxiliary Integer
   `M = (m - 1)(m + 1)(2 m - 1)(2 m + 1) / 12` (`moser_master_product_squarefree_and_divisors`)**:
   - Proves `12 * M = (m - 1) * (m + 1) * (2 * m - 1) * (2 * m + 1)`, `2 ∣ M`, `3 ∣ M`,
     `∀ p, Nat.Prime p → ¬ (p^2 ∣ M)` (`M` is squarefree!), and for every prime `p ∣ M`,
     `(p - 1) ∣ k` and `¬ (p ∣ m)` (`Nat.Coprime M m`).

3. **Kellner–Erdős–Moser Integer-Ratio Equation `a * S_k(m) = m^k` (Kellner 2011; Baoulina 2018)**:
   - `kellner_ratio_dvd_iff_exists_multiplier`: equivalence between `S_k(m) ∣ S_k(m + 1)` (`m ≥ 2`)
     and `∃ a ≥ 1, a * S_k(m) = m^k`.
   - `kellnerErdosMoserSolution_base_three_iff`: proves Levi ben Gerson's equation
     `1 + 2^k = 3^c ↔ (k = 1 ∧ c = 1) ∨ (k = 3 ∧ c = 2)` via modulo-16 order and `5 ∣ (3^4 - 1)` to
     classify **all** `m = 3` solutions:
     `KellnerErdosMoserSolution a 3 k ↔ (a = 1 ∧ k = 1) ∨ (a = 3 ∧ k = 3)`.
   - `kellnerErdosMoser_odd_exp_classification`: proves via `a * S_k(m - 1) ≡ 1 (mod m - 1)` and
     `4 ∤ (m - 1)` that for `m ≥ 4`, `m - 1` always admits an odd prime factor `p ∣ (m - 1)` forcing
     `(p - 1) ∣ k` (`Even k`), thereby **settling Kellner's conjecture unconditionally for ALL odd
     exponents `k`** (`m ≥ 3`, `a ≥ 1`)!
   - `kellnerErdosMoser_general_structural_laws`: for every `m ≥ 4` and `a ≥ 1` with
     `a * S_k(m) = m^k`, proves `Even k`, `Nat.Coprime a (m - 1)`, `m - 1` is squarefree, every
     prime `p ∣ (m - 1)` satisfies `(p - 1) ∣ k` and `p ∣ (a * ((m - 1) / p) + 1)`, and whenever
     `Odd a`, one has `Odd m` and `m % 4 = 3` (and whenever `¬ (3 ∣ a)`, `¬ (3 ∣ m)`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ErdosMoserPowerSum

/-! ## Section 1: Moser's Third & Fourth Harmonic Rabbits (`2 m - 1` and `2 m + 1`) -/

/-- Double-range reflection congruence at `2 m - 1`: for every `m ≥ 1` and even `k ≥ 2`,
`S_k(2 m - 1) ≡ 2 * S_k(m) (mod 2 m - 1)`. -/
theorem powerSum_two_mul_sub_one_zmod {k m : ℕ}
    (hk_even : Even k) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) :
    ((powerSum k (2 * m - 1) : ℕ) : ZMod (2 * m - 1)) =
      ((2 * powerSum k m : ℕ) : ZMod (2 * m - 1)) := by
  let n : ℕ := m - 1
  have hmn : m = n + 1 := by omega
  have h2m1 : 2 * m - 1 = (2 * n) + 1 := by omega
  have hps_double :
      powerSum k (2 * m - 1) =
        (∑ i ∈ Finset.range n, (i + 1) ^ k) +
          ∑ i ∈ Finset.range n, (n + i + 1) ^ k := by
    rw [h2m1, powerSum_succ_eq_sum_range_succ hk1 (2 * n)]
    have h2n : 2 * n = n + n := by ring
    rw [h2n, Finset.sum_range_add]
  have hrefl := Finset.sum_range_reflect (fun i => (n + i + 1) ^ k) n
  have hps_m : powerSum k m = ∑ i ∈ Finset.range n, (i + 1) ^ k := by
    rw [hmn, powerSum_succ_eq_sum_range_succ hk1 n]
  rw [hps_double, ← hrefl, hps_m, Nat.two_mul (∑ i ∈ Finset.range n, (i + 1) ^ k),
    Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hsecond :
      (∑ x ∈ Finset.range n, (((n + (n - 1 - x) + 1) ^ k : ℕ) : ZMod (2 * m - 1))) =
      ∑ x ∈ Finset.range n, (((x + 1) ^ k : ℕ) : ZMod (2 * m - 1)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_lt : x < n := Finset.mem_range.1 hx
    have hnat_sum : (x + 1) + (n + (n - 1 - x) + 1) = 2 * m - 1 := by omega
    have hneg : ((n + (n - 1 - x) + 1 : ℕ) : ZMod (2 * m - 1)) =
        -((x + 1 : ℕ) : ZMod (2 * m - 1)) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod (2 * m - 1)) hnat_sum
      rw [Nat.cast_add, ZMod.natCast_self] at hc
      exact eq_neg_of_add_eq_zero_right hc
    rcases hk_even with ⟨s, hk_s⟩
    have hk2s : k = 2 * s := by omega
    rw [Nat.cast_pow, Nat.cast_pow, hneg, hk2s, pow_mul, pow_mul]
    have hsq : (-((x + 1 : ℕ) : ZMod (2 * m - 1))) ^ 2 =
        ((x + 1 : ℕ) : ZMod (2 * m - 1)) ^ 2 := by ring
    rw [hsq]
  rw [hsecond]

/-- Double-range reflection congruence at `2 m + 1`: for every `m : ℕ` and even `k ≥ 2`,
`S_k(2 m + 1) ≡ 2 * S_k(m + 1) (mod 2 m + 1)`. -/
theorem powerSum_two_mul_add_one_zmod {k : ℕ}
    (hk_even : Even k) (hk1 : 1 ≤ k) (m : ℕ) :
    ((powerSum k (2 * m + 1) : ℕ) : ZMod (2 * m + 1)) =
      ((2 * powerSum k (m + 1) : ℕ) : ZMod (2 * m + 1)) := by
  have hps_double :
      powerSum k (2 * m + 1) =
        (∑ i ∈ Finset.range m, (i + 1) ^ k) +
          ∑ i ∈ Finset.range m, (m + i + 1) ^ k := by
    rw [powerSum_succ_eq_sum_range_succ hk1 (2 * m)]
    have h2m : 2 * m = m + m := by ring
    rw [h2m, Finset.sum_range_add]
  have hrefl := Finset.sum_range_reflect (fun i => (m + i + 1) ^ k) m
  have hps_m1 : powerSum k (m + 1) = ∑ i ∈ Finset.range m, (i + 1) ^ k :=
    powerSum_succ_eq_sum_range_succ hk1 m
  rw [hps_double, ← hrefl, hps_m1, Nat.two_mul (∑ i ∈ Finset.range m, (i + 1) ^ k),
    Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hsecond :
      (∑ x ∈ Finset.range m, (((m + (m - 1 - x) + 1) ^ k : ℕ) : ZMod (2 * m + 1))) =
      ∑ x ∈ Finset.range m, (((x + 1) ^ k : ℕ) : ZMod (2 * m + 1)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_lt : x < m := Finset.mem_range.1 hx
    have hnat_sum : (x + 1) + (m + (m - 1 - x) + 1) = 2 * m + 1 := by omega
    have hneg : ((m + (m - 1 - x) + 1 : ℕ) : ZMod (2 * m + 1)) =
        -((x + 1 : ℕ) : ZMod (2 * m + 1)) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod (2 * m + 1)) hnat_sum
      rw [Nat.cast_add, ZMod.natCast_self] at hc
      exact eq_neg_of_add_eq_zero_right hc
    rcases hk_even with ⟨s, hk_s⟩
    have hk2s : k = 2 * s := by omega
    rw [Nat.cast_pow, Nat.cast_pow, hneg, hk2s, pow_mul, pow_mul]
    have hsq : (-((x + 1 : ℕ) : ZMod (2 * m + 1))) ^ 2 =
        ((x + 1 : ℕ) : ZMod (2 * m + 1)) ^ 2 := by ring
    rw [hsq]
  rw [hsecond]

private theorem zmod_pow_eq_one_of_pred_dvd {p k : ℕ} [Fact p.Prime]
    {x : ZMod p} (hx : x ≠ 0) (hpk : p - 1 ∣ k) : x ^ k = 1 := by
  rcases hpk with ⟨t, rfl⟩
  have hfermat : x ^ (p - 1) = 1 := by
    simpa [ZMod.card p] using FiniteField.pow_card_sub_one_eq_one x hx
  rw [pow_mul, hfermat, one_pow]

/-- **Moser's Third & Fourth Harmonic Rabbits (`2 m - 1` and `2 m + 1`)**:
For every nontrivial solution `(m, k) ≠ (3, 1)` of `S_k(m) = m^k`:
1. **Third Rabbit (`2 m - 1`)**: `2 m - 1` is squarefree
   (`∀ p, Nat.Prime p → ¬ (p^2 ∣ 2 m - 1)`), and every prime `p ∣ (2 m - 1)` satisfies `p ≠ 2`,
   `(p - 1) ∣ k`, and `p ∣ ((2 m - 1) / p + 2)`.
2. **Fourth Rabbit (`2 m + 1`)**: `2 m + 1` is squarefree
   (`∀ p, Nat.Prime p → ¬ (p^2 ∣ 2 m + 1)`), and every prime `p ∣ (2 m + 1)` satisfies `p ≠ 2`,
   `(p - 1) ∣ k`, and `p ∣ ((2 m + 1) / p + 4)`. -/
theorem moser_third_and_fourth_rabbits {m k : ℕ}
    (hsol : ErdosMoserSolution m k) (hne : ¬ (m = 3 ∧ k = 1)) :
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ 2 * m - 1)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ 2 * m - 1 →
      p ≠ 2 ∧ p - 1 ∣ k ∧ p ∣ (2 * m - 1) / p + 2) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ 2 * m + 1)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ 2 * m + 1 →
      p ≠ 2 ∧ p - 1 ∣ k ∧ p ∣ (2 * m + 1) / p + 4) := by
  rcases nontrivial_erdosMoserSolution_even_exp_and_mod_eight hsol hne with
    ⟨hk_even, _, _, _, hm11⟩
  rcases hsol with ⟨hm1, hk1, hEq⟩
  -- Third Rabbit (`y = 2 m - 1`)
  have hrabbit3 : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * m - 1 →
      p ≠ 2 ∧ p - 1 ∣ k ∧ p ∣ (2 * m - 1) / p + 2 ∧ ¬ (p ^ 2 ∣ 2 * m - 1) := by
    intro p hp hp_dvd
    have : Fact p.Prime := ⟨hp⟩
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases hp_dvd with ⟨u, hu⟩
      omega
    have h2_ne0 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h20
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h20
      have hle2 := Nat.le_of_dvd (by decide) hd2
      have hge2 := hp.two_le
      omega
    have hm_ne0 : ((m : ℕ) : ZMod p) ≠ 0 := by
      intro hm0
      have h2m_nat : (2 * m - 1) + 1 = 2 * m := by omega
      have hc := congrArg (Nat.cast : ℕ → ZMod p) h2m_nat
      have h0 : ((2 * m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hp_dvd
      rw [Nat.cast_add, h0, zero_add, Nat.cast_one, Nat.cast_mul, hm0, mul_zero] at hc
      exact one_ne_zero hc
    have hdouble_z := powerSum_two_mul_sub_one_zmod hk_even hk1 hm1
    -- Project from `ZMod (2 * m - 1)` to `ZMod p` via `ZMod.castHom`
    let π := ZMod.castHom hp_dvd (ZMod p)
    have hps_p : ((powerSum k (2 * m - 1) : ℕ) : ZMod p) =
        ((2 : ℕ) : ZMod p) * ((m : ℕ) : ZMod p) ^ k := by
      have hmap := congrArg π hdouble_z
      rw [hEq] at hmap
      rw [map_natCast, map_natCast, Nat.cast_mul, Nat.cast_pow] at hmap
      exact hmap
    have hrhs_ne0 : ((2 : ℕ) : ZMod p) * ((m : ℕ) : ZMod p) ^ k ≠ 0 :=
      mul_ne_zero h2_ne0 (pow_ne_zero k hm_ne0)
    have hblock := powerSum_zmod_prime_of_dvd (p := p) (k := k) (y := 2 * m - 1) hp hk1 hp_dvd
    rw [hps_p] at hblock
    have hpk : p - 1 ∣ k := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hblock
      exact hrhs_ne0 hblock
    simp only [hpk, ↓reduceIte] at hblock
    have hmk1 : ((m : ℕ) : ZMod p) ^ k = 1 := zmod_pow_eq_one_of_pred_dvd hm_ne0 hpk
    rw [hmk1, mul_one] at hblock
    have hsum0 : (((2 * m - 1) / p + 2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add]
      calc
        (((2 * m - 1) / p : ℕ) : ZMod p) + ((2 : ℕ) : ZMod p)
            = (((2 * m - 1) / p : ℕ) : ZMod p) + (-(((2 * m - 1) / p : ℕ) : ZMod p)) := by
                rw [← hblock]
        _ = 0 := by ring
    have hdvd_quot : p ∣ (2 * m - 1) / p + 2 := (ZMod.natCast_eq_zero_iff _ _).1 hsum0
    have hno_sq : ¬ (p ^ 2 ∣ 2 * m - 1) := by
      rintro ⟨u, hu⟩
      have hdiv_eq : (2 * m - 1) / p = p * u := by
        have hmul : 2 * m - 1 = p * (p * u) := by
          rw [hu]
          ring
        rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
      rw [hdiv_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hsum0
      exact h2_ne0 hsum0
    exact ⟨hp_ne2, hpk, hdvd_quot, hno_sq⟩
  -- Fourth Rabbit (`y = 2 m + 1`)
  have hrabbit4 : ∀ p : ℕ, Nat.Prime p → p ∣ 2 * m + 1 →
      p ≠ 2 ∧ p - 1 ∣ k ∧ p ∣ (2 * m + 1) / p + 4 ∧ ¬ (p ^ 2 ∣ 2 * m + 1) := by
    intro p hp hp_dvd
    have : Fact p.Prime := ⟨hp⟩
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases hp_dvd with ⟨u, hu⟩
      omega
    have h2_ne0 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h20
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h20
      have hle2 := Nat.le_of_dvd (by decide) hd2
      have hge2 := hp.two_le
      omega
    have h4_ne0 : ((4 : ℕ) : ZMod p) ≠ 0 := by
      have h4eq : ((4 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p) := by norm_num
      rw [h4eq]
      exact mul_ne_zero h2_ne0 h2_ne0
    have hm_ne0 : ((m : ℕ) : ZMod p) ≠ 0 := by
      intro hm0
      have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hp_dvd
      rw [Nat.cast_add, Nat.cast_mul, hm0, mul_zero, zero_add, Nat.cast_one] at h0
      exact one_ne_zero h0
    have hdouble_z := powerSum_two_mul_add_one_zmod hk_even hk1 m
    have hps_m1 : powerSum k (m + 1) = 2 * m ^ k := by
      rw [powerSum_succ hk1 m, hEq]
      ring
    let π := ZMod.castHom hp_dvd (ZMod p)
    have hps_p : ((powerSum k (2 * m + 1) : ℕ) : ZMod p) =
        ((4 : ℕ) : ZMod p) * ((m : ℕ) : ZMod p) ^ k := by
      have hmap := congrArg π hdouble_z
      rw [hps_m1] at hmap
      have h4mk : 2 * (2 * m ^ k) = 4 * m ^ k := by ring
      rw [h4mk, map_natCast, map_natCast, Nat.cast_mul, Nat.cast_pow] at hmap
      exact hmap
    have hrhs_ne0 : ((4 : ℕ) : ZMod p) * ((m : ℕ) : ZMod p) ^ k ≠ 0 :=
      mul_ne_zero h4_ne0 (pow_ne_zero k hm_ne0)
    have hblock := powerSum_zmod_prime_of_dvd (p := p) (k := k) (y := 2 * m + 1) hp hk1 hp_dvd
    rw [hps_p] at hblock
    have hpk : p - 1 ∣ k := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hblock
      exact hrhs_ne0 hblock
    simp only [hpk, ↓reduceIte] at hblock
    have hmk1 : ((m : ℕ) : ZMod p) ^ k = 1 := zmod_pow_eq_one_of_pred_dvd hm_ne0 hpk
    rw [hmk1, mul_one] at hblock
    have hsum0 : (((2 * m + 1) / p + 4 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add]
      calc
        (((2 * m + 1) / p : ℕ) : ZMod p) + ((4 : ℕ) : ZMod p)
            = (((2 * m + 1) / p : ℕ) : ZMod p) + (-(((2 * m + 1) / p : ℕ) : ZMod p)) := by
                rw [← hblock]
        _ = 0 := by ring
    have hdvd_quot : p ∣ (2 * m + 1) / p + 4 := (ZMod.natCast_eq_zero_iff _ _).1 hsum0
    have hno_sq : ¬ (p ^ 2 ∣ 2 * m + 1) := by
      rintro ⟨u, hu⟩
      have hdiv_eq : (2 * m + 1) / p = p * u := by
        have hmul : 2 * m + 1 = p * (p * u) := by
          rw [hu]
          ring
        rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
      rw [hdiv_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hsum0
      exact h4_ne0 hsum0
    exact ⟨hp_ne2, hpk, hdvd_quot, hno_sq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hsq
    exact (hrabbit3 p hp (dvd_trans ⟨p, by ring⟩ hsq)).2.2.2 hsq
  · intro p hp hp_dvd
    rcases hrabbit3 p hp hp_dvd with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  · intro p hp hsq
    exact (hrabbit4 p hp (dvd_trans ⟨p, by ring⟩ hsq)).2.2.2 hsq
  · intro p hp hp_dvd
    rcases hrabbit4 p hp hp_dvd with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩

/-! ## Section 2: Joint Squarefreeness of `M = (m - 1)(m + 1)(2 m - 1)(2 m + 1) / 12` -/

/-- Moser's master auxiliary product `M(m) := (m - 1)(m + 1)(2 m - 1)(2 m + 1) / 12`. -/
def moserMasterProduct (m : ℕ) : ℕ :=
  (m - 1) * (m + 1) * (2 * m - 1) * (2 * m + 1) / 12

/-- **Joint Squarefreeness & Base-Coprimality of Moser's Master Auxiliary Integer `M(m)`**:
For every nontrivial solution `(m, k) ≠ (3, 1)` of `S_k(m) = m^k`,
`M = moserMasterProduct m = (m - 1)(m + 1)(2 m - 1)(2 m + 1) / 12` satisfies:
1. `12 * M = (m - 1) * (m + 1) * (2 * m - 1) * (2 * m + 1)`;
2. `2 ∣ M` and `3 ∣ M`;
3. `M` is **squarefree**: `∀ p : ℕ, Nat.Prime p → ¬ (p^2 ∣ M)`;
4. every prime divisor `p ∣ M` satisfies `(p - 1) ∣ k` and `¬ (p ∣ m)` (`Nat.Coprime M m`). -/
theorem moser_master_product_squarefree_and_divisors {m k : ℕ}
    (hsol : ErdosMoserSolution m k) (hne : ¬ (m = 3 ∧ k = 1)) :
    let M := moserMasterProduct m
    12 * M = (m - 1) * (m + 1) * (2 * m - 1) * (2 * m + 1) ∧
    2 ∣ M ∧
    3 ∣ M ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ M)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ M → p - 1 ∣ k ∧ ¬ (p ∣ m)) ∧
    Nat.Coprime M m := by
  intro M
  rcases nontrivial_erdosMoserSolution_even_exp_and_mod_eight hsol hne with
    ⟨hk_even, _, _, hm8, hm11⟩
  rcases not_pred_prime_dvd_exp_of_prime_dvd_base hsol hne with
    ⟨hbase_excl, _, hnot3, hm24⟩
  rcases moser_first_and_second_rabbits hsol hne with
    ⟨hsq1, hr1, hsq2, hr2⟩
  rcases moser_third_and_fourth_rabbits hsol hne with
    ⟨hsq3, hr3, hsq4, hr4⟩
  let P : ℕ := (m - 1) * (m + 1) * (2 * m - 1) * (2 * m + 1)
  have h24_dvd_P : 24 ∣ P := by
    dsimp [P]
    rcases hm24 with h11 | h19
    · let q : ℕ := m / 24
      have hmq : m = 24 * q + 11 := by
        have hdiv := Nat.div_add_mod m 24
        omega
      have hm1_q : m - 1 = 2 * (12 * q + 5) := by omega
      have hm2_q : m + 1 = 12 * (2 * q + 1) := by omega
      rw [hm1_q, hm2_q]
      refine ⟨(12 * q + 5) * (2 * q + 1) * (2 * m - 1) * (2 * m + 1), by ring⟩
    · let q : ℕ := m / 24
      have hmq : m = 24 * q + 19 := by
        have hdiv := Nat.div_add_mod m 24
        omega
      have hm1_q : m - 1 = 6 * (4 * q + 3) := by omega
      have hm2_q : m + 1 = 4 * (6 * q + 5) := by omega
      rw [hm1_q, hm2_q]
      refine ⟨(4 * q + 3) * (6 * q + 5) * (2 * m - 1) * (2 * m + 1), by ring⟩
  have h12_dvd_P : 12 ∣ P := dvd_trans ⟨2, by decide⟩ h24_dvd_P
  have h12M : 12 * M = P := by
    dsimp [M, moserMasterProduct, P]
    exact Nat.mul_div_cancel' h12_dvd_P
  have h2_M : 2 ∣ M := by
    rcases h24_dvd_P with ⟨u, hu⟩
    rw [← h12M] at hu
    exact ⟨u, by omega⟩
  have h3_M : 3 ∣ M := by
    have h9_dvd_P : 9 ∣ P := by
      dsimp [P]
      rcases hm24 with h11 | h19
      · have h3a : 3 ∣ m + 1 := by omega
        have h3b : 3 ∣ 2 * m - 1 := by omega
        rcases h3a with ⟨a, ha⟩
        rcases h3b with ⟨b, hb⟩
        rw [ha, hb]
        exact ⟨(m - 1) * a * b * (2 * m + 1), by ring⟩
      · have h3a : 3 ∣ m - 1 := by omega
        have h3b : 3 ∣ 2 * m + 1 := by omega
        rcases h3a with ⟨a, ha⟩
        rcases h3b with ⟨b, hb⟩
        rw [ha, hb]
        exact ⟨a * (m + 1) * (2 * m - 1) * b, by ring⟩
    rcases h9_dvd_P with ⟨v, hv⟩
    rw [← h12M] at hv
    have h3_dvd_4M : 3 ∣ 4 * M := ⟨v, by omega⟩
    have hcop34 : Nat.Coprime 3 4 := by decide
    exact hcop34.dvd_of_dvd_mul_left h3_dvd_4M
  have hsq_M : ∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ M) := by
    intro p hp hsq
    by_cases hp2 : p = 2
    · subst hp2
      rcases hsq with ⟨u, hu⟩
      have h16_P : 16 ∣ P := ⟨3 * u, by
        dsimp [P]
        omega⟩
      -- Yet from `m % 8 = 3`, `(m - 1) = 2 * odd`, `(m + 1) = 4 * odd`, `2 m ± 1` are odd, so `P % 16 = 8`!
      let q8 : ℕ := m / 8
      have hm_q8 : m = 8 * q8 + 3 := by
        have hdiv := Nat.div_add_mod m 8
        omega
      have hP_odd8 : ∃ w : ℕ, Odd w ∧ P = 8 * w := by
        refine ⟨(4 * q8 + 1) * (2 * q8 + 1) * (16 * q8 + 5) * (16 * q8 + 7), ?_, ?_⟩
        · refine (((?_) : Odd (4 * q8 + 1)).mul ⟨q8, rfl⟩).mul ?_ |>.mul ?_
          · exact ⟨2 * q8, by ring⟩
          · exact ⟨8 * q8 + 2, by ring⟩
          · exact ⟨8 * q8 + 3, by ring⟩
        · dsimp [P]
          have h1 : m - 1 = 8 * q8 + 2 := by omega
          have h2 : m + 1 = 8 * q8 + 4 := by omega
          have h3 : 2 * m - 1 = 16 * q8 + 5 := by omega
          have h4 : 2 * m + 1 = 16 * q8 + 7 := by omega
          rw [h1, h2, h3, h4]
          ring
      rcases hP_odd8 with ⟨w, ⟨r, hr⟩, hPw⟩
      rcases h16_P with ⟨z, hz⟩
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        rcases hsq with ⟨u, hu⟩
        have h27_P : 27 ∣ P := ⟨4 * u, by
          dsimp [P]
          omega⟩
        rcases hm24 with h11 | h19
        · -- `3 ∤ m - 1` and `3 ∤ 2 m + 1`, so `27 ∣ (m + 1) * (2 m - 1)`
          have hcop1 : Nat.Coprime 27 (m - 1) := by
            have hcop3 : Nat.Coprime 3 (m - 1) :=
              (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
            simpa using hcop3.pow_left 3
          have hcop4 : Nat.Coprime 27 (2 * m + 1) := by
            have hcop3 : Nat.Coprime 3 (2 * m + 1) :=
              (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
            simpa using hcop3.pow_left 3
          have hd1 : 27 ∣ (m - 1) * ((m + 1) * (2 * m - 1) * (2 * m + 1)) := by
            have heq : (m - 1) * ((m + 1) * (2 * m - 1) * (2 * m + 1)) = P := by
              dsimp [P]; ring
            rwa [heq]
          have hd2 : 27 ∣ ((m + 1) * (2 * m - 1)) * (2 * m + 1) := by
            have := hcop1.dvd_of_dvd_mul_left hd1
            simpa [mul_assoc] using this
          have hd23 : 27 ∣ (m + 1) * (2 * m - 1) := hcop4.dvd_of_dvd_mul_right hd2
          -- Since `9 ∤ m + 1` (as `(m + 1)/2` is squarefree) and `9 ∤ 2 m - 1` (squarefree), contradiction!
          have hnot9_a : ¬ (9 ∣ m + 1) := by
            intro h9
            have h9_half : 3 ^ 2 ∣ (m + 1) / 2 := by
              rcases h9 with ⟨c, hc⟩
              have hc_even : 2 ∣ c := by omega
              rcases hc_even with ⟨d, rfl⟩
              refine ⟨d, ?_⟩
              have hmul : m + 1 = 2 * (9 * d) := by omega
              rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
              ring
            exact hsq2 3 Nat.prime_three h9_half
          have hnot9_b : ¬ (9 ∣ 2 * m - 1) := hsq3 3 Nat.prime_three
          have h3a : 3 ∣ m + 1 := by omega
          have h3b : 3 ∣ 2 * m - 1 := by omega
          rcases h3a with ⟨a, ha⟩
          rcases h3b with ⟨b, hb⟩
          rw [ha, hb] at hd23
          rcases hd23 with ⟨c, hc⟩
          have h3ab : 3 ∣ a * b := ⟨c, Nat.mul_left_cancel (by decide : 0 < 9) (by linarith)⟩
          rcases Nat.prime_three.dvd_mul.1 h3ab with h3_a | h3_b
          · rcases h3_a with ⟨d, rfl⟩
            exact hnot9_a ⟨d, by omega⟩
          · rcases h3_b with ⟨d, rfl⟩
            exact hnot9_b ⟨d, by omega⟩
        · -- `3 ∤ m + 1` and `3 ∤ 2 m - 1`, so `27 ∣ (m - 1) * (2 m + 1)`
          have hcop2 : Nat.Coprime 27 (m + 1) := by
            have hcop3 : Nat.Coprime 3 (m + 1) :=
              (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
            simpa using hcop3.pow_left 3
          have hcop3' : Nat.Coprime 27 (2 * m - 1) := by
            have hcop3 : Nat.Coprime 3 (2 * m - 1) :=
              (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
            simpa using hcop3.pow_left 3
          have hd1 : 27 ∣ (m + 1) * ((2 * m - 1) * ((m - 1) * (2 * m + 1))) := by
            have heq : (m + 1) * ((2 * m - 1) * ((m - 1) * (2 * m + 1))) = P := by
              dsimp [P]; ring
            rwa [heq]
          have hd2 : 27 ∣ (2 * m - 1) * ((m - 1) * (2 * m + 1)) :=
            hcop2.dvd_of_dvd_mul_left hd1
          have hd14 : 27 ∣ (m - 1) * (2 * m + 1) := hcop3'.dvd_of_dvd_mul_left hd2
          have hnot9_a : ¬ (9 ∣ m - 1) := hsq1 3 Nat.prime_three
          have hnot9_b : ¬ (9 ∣ 2 * m + 1) := hsq4 3 Nat.prime_three
          have h3a : 3 ∣ m - 1 := by omega
          have h3b : 3 ∣ 2 * m + 1 := by omega
          rcases h3a with ⟨a, ha⟩
          rcases h3b with ⟨b, hb⟩
          rw [ha, hb] at hd14
          rcases hd14 with ⟨c, hc⟩
          have h3ab : 3 ∣ a * b := ⟨c, Nat.mul_left_cancel (by decide : 0 < 9) (by linarith)⟩
          rcases Nat.prime_three.dvd_mul.1 h3ab with h3_a | h3_b
          · rcases h3_a with ⟨d, rfl⟩
            exact hnot9_a ⟨d, by omega⟩
          · rcases h3_b with ⟨d, rfl⟩
            exact hnot9_b ⟨d, by omega⟩
      · -- Prime `p ≥ 5`: `p^2 ∣ M ⟹ p^2 ∣ P`, and `p` can divide at most one of the four factors!
        have hp5 : 5 ≤ p := by
          by_cases hp4 : p = 4
          · subst hp4
            exact absurd hp (by decide)
          · have := hp.two_le
            omega
        have hp_sq_P : p ^ 2 ∣ P := by
          rw [← h12M]
          exact dvd_mul_of_dvd_right hsq 12
        have hp_P : p ∣ P := dvd_trans ⟨p, by ring⟩ hp_sq_P
        have hp_not_2 : ¬ (p ∣ 2) := fun hd => by
          have := Nat.le_of_dvd (by decide) hd; omega
        have hp_not_3 : ¬ (p ∣ 3) := fun hd => by
          have := Nat.le_of_dvd (by decide) hd; omega
        have hp_not_1 : ¬ (p ∣ 1) := fun hd => by
          have := Nat.le_of_dvd (by decide) hd; omega
        have hsplit_p : p ∣ m - 1 ∨ p ∣ m + 1 ∨ p ∣ 2 * m - 1 ∨ p ∣ 2 * m + 1 := by
          dsimp [P] at hp_P
          rcases hp.dvd_mul.1 hp_P with h123 | h4
          · rcases hp.dvd_mul.1 h123 with h12 | h3
            · rcases hp.dvd_mul.1 h12 with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
        rcases hsplit_p with h1 | h2 | h3 | h4
        · -- `p ∣ m - 1` implies `p` is coprime to `(m + 1) * (2 m - 1) * (2 m + 1)`
          have hnot2' : ¬ (p ∣ m + 1) := fun hd => by
            rcases h1 with ⟨u, hu⟩; rcases hd with ⟨v, hv⟩
            exact hp_not_2 ⟨v - u, by rw [Nat.mul_sub_left_distrib, ← hv, ← hu]; omega⟩
          have hnot3' : ¬ (p ∣ 2 * m - 1) := fun hd => by
            rcases h1 with ⟨u, hu⟩; rcases hd with ⟨v, hv⟩
            exact hp_not_1 ⟨v - 2 * u, by
              rw [Nat.mul_sub_left_distrib, ← hv]
              have : p * (2 * u) = 2 * (p * u) := by ring
              rw [this, ← hu]; omega⟩
          have hnot4' : ¬ (p ∣ 2 * m + 1) := fun hd => by
            rcases h1 with ⟨u, hu⟩; rcases hd with ⟨v, hv⟩
            exact hp_not_3 ⟨v - 2 * u, by
              rw [Nat.mul_sub_left_distrib, ← hv]
              have : p * (2 * u) = 2 * (p * u) := by ring
              rw [this, ← hu]; omega⟩
          have hcop : Nat.Coprime (p ^ 2) ((m + 1) * (2 * m - 1) * (2 * m + 1)) := by
            refine Nat.Coprime.pow_left 2 ?_
            exact ((hp.coprime_iff_not_dvd.2 hnot2').mul_right
              (hp.coprime_iff_not_dvd.2 hnot3')).mul_right (hp.coprime_iff_not_dvd.2 hnot4')
          have hd_re : p ^ 2 ∣ (m - 1) * ((m + 1) * (2 * m - 1) * (2 * m + 1)) := by
            have heq : (m - 1) * ((m + 1) * (2 * m - 1) * (2 * m + 1)) = P := by dsimp [P]; ring
            rwa [heq]
          exact hsq1 p hp (hcop.dvd_of_dvd_mul_right hd_re)
        · -- `p ∣ m + 1`
          have hnot1' : ¬ (p ∣ m - 1) := fun hd => by
            rcases hd with ⟨u, hu⟩; rcases h2 with ⟨v, hv⟩
            exact hp_not_2 ⟨v - u, by rw [Nat.mul_sub_left_distrib, ← hv, ← hu]; omega⟩
          have hnot3' : ¬ (p ∣ 2 * m - 1) := fun hd => by
            rcases h2 with ⟨u, hu⟩; rcases hd with ⟨v, hv⟩
            exact hp_not_3 ⟨2 * u - v, by
              rw [Nat.mul_sub_left_distrib, ← hv]
              have : p * (2 * u) = 2 * (p * u) := by ring
              rw [this, ← hu]; omega⟩
          have hnot4' : ¬ (p ∣ 2 * m + 1) := fun hd => by
            rcases h2 with ⟨u, hu⟩; rcases hd with ⟨v, hv⟩
            exact hp_not_1 ⟨2 * u - v, by
              rw [Nat.mul_sub_left_distrib, ← hv]
              have : p * (2 * u) = 2 * (p * u) := by ring
              rw [this, ← hu]; omega⟩
          have hcop : Nat.Coprime (p ^ 2) ((m - 1) * (2 * m - 1) * (2 * m + 1)) := by
            refine Nat.Coprime.pow_left 2 ?_
            exact ((hp.coprime_iff_not_dvd.2 hnot1').mul_right
              (hp.coprime_iff_not_dvd.2 hnot3')).mul_right (hp.coprime_iff_not_dvd.2 hnot4')
          have hd_re : p ^ 2 ∣ (m + 1) * ((m - 1) * (2 * m - 1) * (2 * m + 1)) := by
            have heq : (m + 1) * ((m - 1) * (2 * m - 1) * (2 * m + 1)) = P := by dsimp [P]; ring
            rwa [heq]
          have hsq_m1 : p ^ 2 ∣ m + 1 := hcop.dvd_of_dvd_mul_right hd_re
          have h2_eq : m + 1 = 2 * ((m + 1) / 2) := by omega
          rw [h2_eq] at hsq_m1
          have hcop_p2 : Nat.Coprime (p ^ 2) 2 :=
            (hp.coprime_iff_not_dvd.2 hp_not_2).pow_left 2
          exact hsq2 p hp (hcop_p2.dvd_of_dvd_mul_left hsq_m1)
        · -- `p ∣ 2 m - 1`
          have hnot1' : ¬ (p ∣ m - 1) := fun hd => by
            rcases hd with ⟨u, hu⟩; rcases h3 with ⟨v, hv⟩
            exact hp_not_1 ⟨v - 2 * u, by
              rw [Nat.mul_sub_left_distrib, ← hv]
              have : p * (2 * u) = 2 * (p * u) := by ring
              rw [this, ← hu]; omega⟩
          have hnot2' : ¬ (p ∣ m + 1) := fun hd => by
            rcases hd with ⟨u, hu⟩; rcases h3 with ⟨v, hv⟩
            exact hp_not_3 ⟨2 * u - v, by
              rw [Nat.mul_sub_left_distrib, ← hv]
              have : p * (2 * u) = 2 * (p * u) := by ring
              rw [this, ← hu]; omega⟩
          have hnot4' : ¬ (p ∣ 2 * m + 1) := fun hd => by
            rcases h3 with ⟨u, hu⟩; rcases hd with ⟨v, hv⟩
            exact hp_not_2 ⟨v - u, by rw [Nat.mul_sub_left_distrib, ← hv, ← hu]; omega⟩
          have hcop : Nat.Coprime (p ^ 2) ((m - 1) * (m + 1) * (2 * m + 1)) := by
            refine Nat.Coprime.pow_left 2 ?_
            exact ((hp.coprime_iff_not_dvd.2 hnot1').mul_right
              (hp.coprime_iff_not_dvd.2 hnot2')).mul_right (hp.coprime_iff_not_dvd.2 hnot4')
          have hd_re : p ^ 2 ∣ (2 * m - 1) * ((m - 1) * (m + 1) * (2 * m + 1)) := by
            have heq : (2 * m - 1) * ((m - 1) * (m + 1) * (2 * m + 1)) = P := by dsimp [P]; ring
            rwa [heq]
          exact hsq3 p hp (hcop.dvd_of_dvd_mul_right hd_re)
        · -- `p ∣ 2 m + 1`
          have hnot1' : ¬ (p ∣ m - 1) := fun hd => by
            rcases hd with ⟨u, hu⟩; rcases h4 with ⟨v, hv⟩
            exact hp_not_3 ⟨v - 2 * u, by
              rw [Nat.mul_sub_left_distrib, ← hv]
              have : p * (2 * u) = 2 * (p * u) := by ring
              rw [this, ← hu]; omega⟩
          have hnot2' : ¬ (p ∣ m + 1) := fun hd => by
            rcases hd with ⟨u, hu⟩; rcases h4 with ⟨v, hv⟩
            exact hp_not_1 ⟨2 * u - v, by
              rw [Nat.mul_sub_left_distrib, ← hv]
              have : p * (2 * u) = 2 * (p * u) := by ring
              rw [this, ← hu]; omega⟩
          have hnot3' : ¬ (p ∣ 2 * m - 1) := fun hd => by
            rcases hd with ⟨u, hu⟩; rcases h4 with ⟨v, hv⟩
            exact hp_not_2 ⟨v - u, by rw [Nat.mul_sub_left_distrib, ← hv, ← hu]; omega⟩
          have hcop : Nat.Coprime (p ^ 2) ((m - 1) * (m + 1) * (2 * m - 1)) := by
            refine Nat.Coprime.pow_left 2 ?_
            exact ((hp.coprime_iff_not_dvd.2 hnot1').mul_right
              (hp.coprime_iff_not_dvd.2 hnot2')).mul_right (hp.coprime_iff_not_dvd.2 hnot3')
          have hd_re : p ^ 2 ∣ (2 * m + 1) * ((m - 1) * (m + 1) * (2 * m - 1)) := by
            have heq : (2 * m + 1) * ((m - 1) * (m + 1) * (2 * m - 1)) = P := by dsimp [P]; ring
            rwa [heq]
          exact hsq4 p hp (hcop.dvd_of_dvd_mul_right hd_re)
  have hdiv_M : ∀ p : ℕ, Nat.Prime p → p ∣ M → p - 1 ∣ k ∧ ¬ (p ∣ m) := by
    intro p hp hpM
    have hp_P : p ∣ P := by
      rw [← h12M]
      exact dvd_mul_of_dvd_right hpM 12
    have hpk : p - 1 ∣ k := by
      by_cases hp2 : p = 2
      · subst hp2
        exact one_dvd k
      · dsimp [P] at hp_P
        rcases hp.dvd_mul.1 hp_P with h123 | h4
        · rcases hp.dvd_mul.1 h123 with h12 | h3
          · rcases hp.dvd_mul.1 h12 with h1 | h2
            · exact (hr1 p hp h1).1
            · exact (hr2 p hp hp2 h2).1
          · exact (hr3 p hp h3).2.1
        · exact (hr4 p hp h4).2.1
    exact ⟨hpk, fun hpm => hbase_excl p hp hpm hpk⟩
  have hcop_Mm : Nat.Coprime M m := by
    by_contra hnot_cop
    have hne1 : Nat.gcd M m ≠ 1 := hnot_cop
    let p := Nat.minFac (Nat.gcd M m)
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hp_gcd : p ∣ Nat.gcd M m := Nat.minFac_dvd _
    have hp_M : p ∣ M := dvd_trans hp_gcd (Nat.gcd_dvd_left M m)
    have hp_m : p ∣ m := dvd_trans hp_gcd (Nat.gcd_dvd_right M m)
    exact (hdiv_M p hp hp_M).2 hp_m
  exact ⟨h12M, h2_M, h3_M, hsq_M, hdiv_M, hcop_Mm⟩

/-! ## Section 3: Kellner–Erdős–Moser Integer-Ratio Equation `a * S_k(m) = m^k` -/

/-- `(a, m, k)` is a positive-integer solution to the Kellner–Erdős–Moser equation
`a * ∑_{j=1}^{m-1} j^k = m^k`. -/
def KellnerErdosMoserSolution (a m k : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ k ∧ a * powerSum k m = m ^ k

/-- **Kellner's Conjecture (Kellner, 2011)**:
For `m > 3` and `k ≥ 1`, the consecutive power-sum ratio `S_k(m + 1) / S_k(m)` is never an
integer (equivalently, `a * S_k(m) = m^k` has no positive-integer solutions with `m > 3`). -/
def KellnerErdosMoserConjecture : Prop :=
  ∀ a m k : ℕ, 3 < m → ¬ KellnerErdosMoserSolution a m k

/-- Equivalence between consecutive power-sum divisibility `S_k(m) ∣ S_k(m + 1)` and the
Kellner–Erdős–Moser equation `∃ a ≥ 1, a * S_k(m) = m^k` for `m ≥ 2` and `k ≥ 1`. -/
theorem kellner_ratio_dvd_iff_exists_multiplier {m k : ℕ} (hm2 : 2 ≤ m) (hk1 : 1 ≤ k) :
    powerSum k m ∣ powerSum k (m + 1) ↔ ∃ a : ℕ, KellnerErdosMoserSolution a m k := by
  have hps_pos : 0 < powerSum k m := by
    have hge2 : powerSum k 2 ≤ powerSum k m := by
      rw [powerSum_eq_sum_range hk1 2, powerSum_eq_sum_range hk1 m]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hm2)
    rw [powerSum_two_right] at hge2
    omega
  constructor
  · rintro ⟨q, hq⟩
    rw [powerSum_succ hk1 m] at hq
    have hq_ge2 : 2 ≤ q := by
      by_contra hlt2
      have hq_le1 : q ≤ 1 := by omega
      have hmul_le : powerSum k m * q ≤ powerSum k m * 1 := Nat.mul_le_mul_left _ hq_le1
      have hmk_pos : 0 < m ^ k := Nat.pow_pos (by omega)
      omega
    refine ⟨q - 1, by omega, by omega, hk1, ?_⟩
    calc
      (q - 1) * powerSum k m = powerSum k m * q - powerSum k m * 1 := by
        rw [Nat.mul_comm, ← Nat.mul_sub_left_distrib]
      _ = (powerSum k m + m ^ k) - powerSum k m := by rw [← hq, mul_one]
      _ = m ^ k := by omega
  · rintro ⟨a, ha1, _, _, hEq⟩
    refine ⟨a + 1, ?_⟩
    rw [powerSum_succ hk1 m, ← hEq]
    ring

private theorem exists_eq_three_pow_of_dvd_three_pow :
    ∀ k d : ℕ, d ∣ 3 ^ k → ∃ c : ℕ, d = 3 ^ c := by
  intro k
  induction k with
  | zero =>
    intro d hd
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd
    exact ⟨0, hd1⟩
  | succ n ih =>
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pow_pos (by decide))
    by_cases hd1 : d = 1
    · exact ⟨0, hd1⟩
    · let p := Nat.minFac d
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hp3n : p ∣ 3 ^ (n + 1) := dvd_trans hpd hd
      have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow hp3n
      have hp_eq3 : p = 3 := by
        rcases (Nat.dvd_prime Nat.prime_three).1 hp3 with h1 | h3
        · exact absurd h1 hp.ne_one
        · exact h3
      rw [hp_eq3] at hpd
      rcases hpd with ⟨d', rfl⟩
      rw [pow_succ'] at hd
      have hd' : d' ∣ 3 ^ n := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).1 hd
      rcases ih d' hd' with ⟨c, rfl⟩
      exact ⟨c + 1, by rw [pow_succ']⟩

/-- **Levi ben Gerson's Exponential Diophantine Theorem (`1 + 2^k = 3^c`)**:
For `k ≥ 1` and `c : ℕ`, `1 + 2^k = 3^c ↔ (k = 1 ∧ c = 1) ∨ (k = 3 ∧ c = 2)`. -/
theorem one_add_two_pow_eq_three_pow_iff {k c : ℕ} (hk1 : 1 ≤ k) :
    1 + 2 ^ k = 3 ^ c ↔ (k = 1 ∧ c = 1) ∨ (k = 3 ∧ c = 2) := by
  constructor
  · intro hEq
    by_cases hk3 : k ≤ 3
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · left
        refine ⟨rfl, ?_⟩
        by_cases hc2 : 2 ≤ c
        · have hge : 9 ≤ 3 ^ c := by
            calc
              9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ c := Nat.pow_le_pow_right (by decide) hc2
          omega
        · have hc_cases : c = 0 ∨ c = 1 := by omega
          rcases hc_cases with rfl | rfl <;> omega
      · exfalso
        by_cases hc2 : 2 ≤ c
        · have hge : 9 ≤ 3 ^ c := by
            calc
              9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ c := Nat.pow_le_pow_right (by decide) hc2
          omega
        · have hc_cases : c = 0 ∨ c = 1 := by omega
          rcases hc_cases with rfl | rfl <;> omega
      · right
        refine ⟨rfl, ?_⟩
        by_cases hc3 : 3 ≤ c
        · have hge : 27 ≤ 3 ^ c := by
            calc
              27 = 3 ^ 3 := by decide
              _ ≤ 3 ^ c := Nat.pow_le_pow_right (by decide) hc3
          omega
        · have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
          rcases hc_cases with rfl | rfl | rfl <;> omega
    · exfalso
      have hk4 : 4 ≤ k := by omega
      have h16_dvd : 16 ∣ 2 ^ k := by
        have hexp : k = 4 + (k - 4) := by omega
        rw [hexp, pow_add]
        exact ⟨2 ^ (k - 4), by ring⟩
      have h3c_mod16 : (3 ^ c) % 16 = 1 := by
        rw [← hEq]
        rcases h16_dvd with ⟨u, hu⟩
        rw [hu]
        omega
      -- Order of `3` modulo `16` is `4`, so `4 ∣ c`
      let q4 : ℕ := c / 4
      let r4 : ℕ := c % 4
      have hc_div : c = 4 * q4 + r4 := (Nat.div_add_mod c 4).symm
      have h81_z16 : ((81 : ℕ) : ZMod 16) = 1 := by decide
      have h3c_z16 : ((3 ^ c : ℕ) : ZMod 16) = ((3 ^ r4 : ℕ) : ZMod 16) := by
        rw [hc_div, pow_add, pow_mul]
        have h34 : (3 : ℕ) ^ 4 = 81 := by decide
        rw [h34, Nat.cast_mul, Nat.cast_pow, h81_z16, one_pow, one_mul]
      have hr4_lt : r4 < 4 := Nat.mod_lt c (by decide)
      have hr4_0 : r4 = 0 := by
        have hv := congrArg ZMod.val h3c_z16
        rw [ZMod.val_natCast, ZMod.val_natCast, h3c_mod16] at hv
        have hr_cases : r4 = 0 ∨ r4 = 1 ∨ r4 = 2 ∨ r4 = 3 := by omega
        rcases hr_cases with hr | hr | hr | hr
        · exact hr
        · rw [hr] at hv; norm_num at hv
        · rw [hr] at hv; norm_num at hv
        · rw [hr] at hv; norm_num at hv
      have hq4_pos : 1 ≤ q4 := by
        by_contra hq0
        have hq_z : q4 = 0 := by omega
        have hc0 : c = 0 := by omega
        rw [hc0] at hEq
        have : 16 ≤ 2 ^ k := Nat.le_of_dvd (Nat.pow_pos (by decide)) h16_dvd
        omega
      -- Now `c = 4 * q4` with `q4 ≥ 1`, so `5 ∣ (81^q4 - 1) = 3^c - 1 = 2^k`, contradiction!
      have h81_z5 : ((81 : ℕ) : ZMod 5) = 1 := by decide
      have h3c_z5 : ((3 ^ c : ℕ) : ZMod 5) = 1 := by
        rw [hc_div, hr4_0, add_zero, pow_mul]
        have h34 : (3 : ℕ) ^ 4 = 81 := by decide
        rw [h34, Nat.cast_pow, h81_z5, one_pow]
      have h2k_z5 : ((2 ^ k : ℕ) : ZMod 5) = 0 := by
        have hc := congrArg (Nat.cast : ℕ → ZMod 5) hEq
        rw [Nat.cast_add, Nat.cast_one, h3c_z5] at hc
        calc
          ((2 ^ k : ℕ) : ZMod 5) = (1 + ((2 ^ k : ℕ) : ZMod 5)) - 1 := by ring
          _ = 1 - 1 := by rw [hc]
          _ = 0 := by ring
      have h5_dvd_2k : 5 ∣ 2 ^ k := (ZMod.natCast_eq_zero_iff _ _).1 h2k_z5
      have h5_prime : Nat.Prime 5 := by decide
      have h5_dvd_2 : 5 ∣ 2 := h5_prime.dvd_of_dvd_pow h5_dvd_2k
      have := Nat.le_of_dvd (by decide) h5_dvd_2
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Complete Classification of Kellner–Erdős–Moser at Base `m = 3`**:
`a * S_k(3) = 3^k ↔ (a = 1 ∧ k = 1) ∨ (a = 3 ∧ k = 3)`. -/
theorem kellnerErdosMoserSolution_base_three_iff {a k : ℕ} :
    KellnerErdosMoserSolution a 3 k ↔ (a = 1 ∧ k = 1) ∨ (a = 3 ∧ k = 3) := by
  constructor
  · rintro ⟨_, _, hk1, hEq⟩
    have hps3 : powerSum k 3 = 1 + 2 ^ k := by
      rw [powerSum_succ hk1 2, powerSum_two_right]
    rw [hps3] at hEq
    have hdvd : 1 + 2 ^ k ∣ 3 ^ k := ⟨a, by linarith⟩
    rcases exists_eq_three_pow_of_dvd_three_pow k (1 + 2 ^ k) hdvd with ⟨c, hc⟩
    rcases (one_add_two_pow_eq_three_pow_iff hk1).1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      exact ⟨by omega, rfl⟩
    · right
      exact ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, by decide, by decide, by
        have h : Finset.Ico 1 3 = {1, 2} := by decide
        simp [powerSum, h]⟩
    · exact ⟨by decide, by decide, by decide, by
        have h : Finset.Ico 1 3 = {1, 2} := by decide
        simp [powerSum, h]⟩

private theorem exists_odd_prime_dvd_of_ge_three_not_four_dvd {n : ℕ}
    (hn3 : 3 ≤ n) (hnot4 : ¬ (4 ∣ n)) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ n := by
  rcases Nat.even_or_odd n with ⟨u, rfl⟩ | hn_odd
  · have hu_ne1 : u ≠ 1 := by omega
    have hu_odd : Odd u := by
      rcases Nat.even_or_odd u with ⟨v, rfl⟩ | ho
      · exfalso
        exact hnot4 ⟨v, by ring⟩
      · exact ho
    let p := Nat.minFac u
    have hp : Nat.Prime p := Nat.minFac_prime hu_ne1
    have hpu : p ∣ u := Nat.minFac_dvd u
    have hp_ne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpu
      rcases hu_odd with ⟨w, hw⟩
      rcases hpu with ⟨z, hz⟩
      omega
    exact ⟨p, hp, hp_ne2, dvd_trans hpu ⟨2, by ring⟩⟩
  · let p := Nat.minFac n
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp_ne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpn
      rcases hn_odd with ⟨w, hw⟩
      rcases hpn with ⟨z, hz⟩
      omega
    exact ⟨p, hp, hp_ne2, hpn⟩

/-- **General Structural & Harmonic Theorem for the Kellner–Erdős–Moser Equation `a * S_k(m) = m^k` (`m ≥ 4`)**:
For every positive-integer solution `(a, m, k)` of `a * S_k(m) = m^k` with `4 ≤ m`:
1. `Even k` and `2 ≤ k` (**zero solutions exist for any odd exponent `k` when `m ≥ 4`**!);
2. `Nat.Coprime a (m - 1)` and `m - 1` is **squarefree** (`∀ p, Nat.Prime p → ¬ (p^2 ∣ m - 1)`);
3. every prime `p ∣ (m - 1)` satisfies `(p - 1) ∣ k` and `p ∣ (a * ((m - 1) / p) + 1)`;
4. no prime `p ∣ m` with `¬ (p ∣ a)` can satisfy `(p - 1) ∣ k`; in particular:
   - if `Odd a`, then `Odd m` and `m % 4 = 3`;
   - if `¬ (3 ∣ a)`, then `¬ (3 ∣ m)`. -/
theorem kellnerErdosMoser_general_structural_laws {a m k : ℕ}
    (hsol : KellnerErdosMoserSolution a m k) (hm4 : 4 ≤ m) :
    Even k ∧
    2 ≤ k ∧
    Nat.Coprime a (m - 1) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ m - 1)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ m - 1 → p - 1 ∣ k ∧ p ∣ a * ((m - 1) / p) + 1) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ m → ¬ (p ∣ a) → ¬ (p - 1 ∣ k)) ∧
    (Odd a → Odd m ∧ m % 4 = 3) ∧
    (¬ (3 ∣ a) → ¬ (3 ∣ m)) := by
  rcases hsol with ⟨ha1, hm1, hk1, hEq⟩
  -- Key identity: `a * S_k(m - 1) + a * (m - 1)^k = a * S_k(m) = m^k = ((m - 1) + 1)^k`
  have hm_sub : (m - 1) + 1 = m := by omega
  have hrec := congrArg (a * ·) (powerSum_succ hk1 (m - 1))
  rw [hm_sub, hEq, Nat.mul_add] at hrec
  have hrabbit1_a : ∀ p : ℕ, Nat.Prime p → p ∣ m - 1 →
      ¬ (p ∣ a) ∧ p - 1 ∣ k ∧ p ∣ a * ((m - 1) / p) + 1 ∧ ¬ (p ^ 2 ∣ m - 1) := by
    intro p hp hp_dvd
    have : Fact p.Prime := ⟨hp⟩
    have hm1_z : ((m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hp_dvd
    have hm_z : ((m : ℕ) : ZMod p) = 1 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hm_sub
      rw [Nat.cast_add, hm1_z, zero_add, Nat.cast_one] at hc
      exact hc.symm
    have haps_z1 : ((a : ℕ) : ZMod p) * ((powerSum k (m - 1) : ℕ) : ZMod p) = 1 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hrec
      rw [Nat.cast_pow, hm_z, one_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_pow, hm1_z, zero_pow (by omega), mul_zero, add_zero] at hc
      exact hc.symm
    have ha_ne0 : ((a : ℕ) : ZMod p) ≠ 0 := by
      intro ha0
      rw [ha0, zero_mul] at haps_z1
      exact zero_ne_one haps_z1
    have hps_ne0 : ((powerSum k (m - 1) : ℕ) : ZMod p) ≠ 0 := by
      intro hps0
      rw [hps0, mul_zero] at haps_z1
      exact zero_ne_one haps_z1
    have hnot_pa : ¬ (p ∣ a) := fun hpa => ha_ne0 ((ZMod.natCast_eq_zero_iff a p).2 hpa)
    have hblock := powerSum_zmod_prime_of_dvd (p := p) (k := k) (y := m - 1) hp hk1 hp_dvd
    have hpk : p - 1 ∣ k := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hblock
      exact hps_ne0 hblock
    simp only [hpk, ↓reduceIte] at hblock
    rw [hblock] at haps_z1
    have hsum0 : ((a * ((m - 1) / p) + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      calc
        ((a : ℕ) : ZMod p) * (((m - 1) / p : ℕ) : ZMod p) + 1
            = ((a : ℕ) : ZMod p) * (((m - 1) / p : ℕ) : ZMod p) +
                ((a : ℕ) : ZMod p) * (-(((m - 1) / p : ℕ) : ZMod p)) := by rw [← haps_z1]
        _ = 0 := by ring
    have hdvd_quot : p ∣ a * ((m - 1) / p) + 1 := (ZMod.natCast_eq_zero_iff _ _).1 hsum0
    have hno_sq : ¬ (p ^ 2 ∣ m - 1) := by
      rintro ⟨u, hu⟩
      have hdiv_eq : (m - 1) / p = p * u := by
        have hmul : m - 1 = p * (p * u) := by rw [hu]; ring
        rw [hmul, Nat.mul_div_cancel_left _ hp.pos]
      rw [hdiv_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, mul_zero, zero_add, Nat.cast_one] at hsum0
      exact one_ne_zero hsum0
    exact ⟨hnot_pa, hpk, hdvd_quot, hno_sq⟩
  have hsq_m1 : ∀ p : ℕ, Nat.Prime p → ¬ (p ^ 2 ∣ m - 1) := by
    intro p hp hsq
    exact (hrabbit1_a p hp (dvd_trans ⟨p, by ring⟩ hsq)).2.2.2 hsq
  have hnot4_m1 : ¬ (4 ∣ m - 1) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4]
    exact hsq_m1 2 Nat.prime_two
  rcases exists_odd_prime_dvd_of_ge_three_not_four_dvd (by omega : 3 ≤ m - 1) hnot4_m1 with
    ⟨p0, hp0, hp0_ne2, hp0_dvd⟩
  have hp0_k : p0 - 1 ∣ k := (hrabbit1_a p0 hp0 hp0_dvd).2.1
  have hk_even : Even k := by
    rcases hp0.odd_of_ne_two hp0_ne2 with ⟨u, hu⟩
    have h2_p0 : 2 ∣ p0 - 1 := ⟨u, by omega⟩
    rcases dvd_trans h2_p0 hp0_k with ⟨s, hs⟩
    exact ⟨s, by omega⟩
  have hk2 : 2 ≤ k := by
    rcases hk_even with ⟨s, rfl⟩
    omega
  have hcop_am1 : Nat.Coprime a (m - 1) := by
    by_contra hnot_cop
    let p := Nat.minFac (Nat.gcd a (m - 1))
    have hp : Nat.Prime p := Nat.minFac_prime hnot_cop
    have hpg : p ∣ Nat.gcd a (m - 1) := Nat.minFac_dvd _
    have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a (m - 1))
    have hpm1 : p ∣ m - 1 := dvd_trans hpg (Nat.gcd_dvd_right a (m - 1))
    exact (hrabbit1_a p hp hpm1).1 hpa
  have hbase_a : ∀ p : ℕ, Nat.Prime p → p ∣ m → ¬ (p ∣ a) → ¬ (p - 1 ∣ k) := by
    intro p hp hpm hnot_pa hpk
    by_cases hp2 : p = 2
    · subst hp2
      -- `2 ∣ m` and `2 ∤ a` with `Even k` (`k = 2 * s`, `s ≥ 1`)
      rcases hk_even with ⟨s, rfl⟩
      have hs1 : 1 ≤ s := by omega
      have hk_2s : s + s = 2 * s := by ring
      -- Extract `m = 2^b * v` with `Odd v` and `b ≥ 1`
      have hdecomp : ∃ b v : ℕ, 1 ≤ b ∧ Odd v ∧ m = 2 ^ b * v := by
        have haux : ∀ n : ℕ, 1 ≤ n → 2 ∣ n → ∃ b v : ℕ, 1 ≤ b ∧ Odd v ∧ n = 2 ^ b * v := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            intro hn1 h2n
            rcases h2n with ⟨u, rfl⟩
            have hu1 : 1 ≤ u := by omega
            rcases Nat.even_or_odd u with ⟨w, rfl⟩ | hu_odd
            · rcases ih (w + w) (by omega) hu1 ⟨w, by ring⟩ with ⟨b, v, hb1, hv, hw_eq⟩
              refine ⟨b + 1, v, by omega, hv, ?_⟩
              rw [hw_eq, pow_succ']
              ring
            · exact ⟨1, u, le_rfl, hu_odd, by simp⟩
        exact haux m hm1 hpm
      rcases hdecomp with ⟨b, v, hb1, hv, rfl⟩
      have hdvd_rhs : 2 ^ b ∣ (2 ^ b * v) ^ (2 * s) :=
        dvd_pow (dvd_mul_right (2 ^ b) v) (by omega)
      rw [← hk_2s, ← hEq, hk_2s] at hdvd_rhs
      have hcop_2ba : Nat.Coprime (2 ^ b) a :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hnot_pa).pow_left b
      exact two_pow_not_dvd_powerSum_even hs1 hv b hb1 (hcop_2ba.dvd_of_dvd_mul_left hdvd_rhs)
    · -- Odd prime `p ∣ m` with `¬ (p ∣ a)` and `p - 1 ∣ k`
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hdecomp : ∃ b v : ℕ, 1 ≤ b ∧ ¬ (p ∣ v) ∧ m = p ^ b * v := by
        have haux : ∀ n : ℕ, 1 ≤ n → p ∣ n → ∃ b v : ℕ, 1 ≤ b ∧ ¬ (p ∣ v) ∧ n = p ^ b * v := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            intro hn1 hpn
            rcases hpn with ⟨u, rfl⟩
            have hp_ge2 := hp.two_le
            have hu1 : 1 ≤ u := by
              by_contra hu0
              have : u = 0 := by omega
              subst this; omega
            by_cases hpu : p ∣ u
            · rcases ih u (by nlinarith) hu1 hpu with ⟨b, v, hb1, hv, rfl⟩
              refine ⟨b + 1, v, by omega, hv, ?_⟩
              rw [pow_succ']
              ring
            · exact ⟨1, u, le_rfl, hpu, by simp⟩
        exact haux m hm1 hpm
      rcases hdecomp with ⟨b, v, hb1, hv, rfl⟩
      have hdvd_rhs : p ^ b ∣ (p ^ b * v) ^ k :=
        dvd_pow (dvd_mul_right (p ^ b) v) (by omega)
      rw [← hEq] at hdvd_rhs
      have hcop_pba : Nat.Coprime (p ^ b) a :=
        (hp.coprime_iff_not_dvd.2 hnot_pa).pow_left b
      exact odd_prime_pow_not_dvd_powerSum_of_pred_dvd hp hp_odd hk2 hpk hv b hb1
        (hcop_pba.dvd_of_dvd_mul_left hdvd_rhs)
  have hodd_a_imp : Odd a → Odd m ∧ m % 4 = 3 := by
    intro ha_odd
    have hnot2_a : ¬ (2 ∣ a) := by
      rcases ha_odd with ⟨u, rfl⟩
      rintro ⟨w, hw⟩
      omega
    have hnot2_m : ¬ (2 ∣ m) := fun h2m => hbase_a 2 Nat.prime_two h2m hnot2_a (one_dvd k)
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with ⟨u, rfl⟩ | ho
      · exact absurd ⟨u, by ring⟩ hnot2_m
      · exact ho
    have hm4_eq3 : m % 4 = 3 := by
      rcases hm_odd with ⟨u, hu⟩
      have : ¬ (4 ∣ m - 1) := hnot4_m1
      omega
    exact ⟨hm_odd, hm4_eq3⟩
  have hnot3_imp : ¬ (3 ∣ a) → ¬ (3 ∣ m) := by
    intro hnot3_a h3m
    rcases hk_even with ⟨s, rfl⟩
    exact hbase_a 3 Nat.prime_three h3m hnot3_a ⟨s, by ring⟩
  refine ⟨hk_even, hk2, hcop_am1, hsq_m1, ?_, hbase_a, hodd_a_imp, hnot3_imp⟩
  intro p hp hp_dvd
  rcases hrabbit1_a p hp hp_dvd with ⟨_, h1, h2, _⟩
  exact ⟨h1, h2⟩

/-- **Complete Unconditional Settlement of Kellner–Erdős–Moser for ALL Odd Exponents `k`**:
For **every** `a ≥ 1`, **every** `m ≥ 3`, and **every** odd exponent `k`,
`KellnerErdosMoserSolution a m k ↔ (a = 1 ∧ m = 3 ∧ k = 1) ∨ (a = 3 ∧ m = 3 ∧ k = 3)`.
In particular, Kellner's conjecture (`m > 3`) holds unconditionally for **all** odd exponents `k`! -/
theorem kellnerErdosMoser_odd_exp_classification {a m k : ℕ}
    (hm3 : 3 ≤ m) (hk_odd : Odd k) :
    KellnerErdosMoserSolution a m k ↔
      (a = 1 ∧ m = 3 ∧ k = 1) ∨ (a = 3 ∧ m = 3 ∧ k = 3) := by
  constructor
  · intro hsol
    by_cases hm_eq3 : m = 3
    · subst hm_eq3
      rcases kellnerErdosMoserSolution_base_three_iff.1 hsol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exfalso
      have hm4 : 4 ≤ m := by omega
      have hk_even := (kellnerErdosMoser_general_structural_laws hsol hm4).1
      rcases hk_even with ⟨u, hu⟩
      rcases hk_odd with ⟨v, hv⟩
      omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact kellnerErdosMoserSolution_base_three_iff.2 (Or.inl ⟨rfl, rfl⟩)
    · exact kellnerErdosMoserSolution_base_three_iff.2 (Or.inr ⟨rfl, rfl⟩)

end TruthMines.ErdosMoserPowerSum
