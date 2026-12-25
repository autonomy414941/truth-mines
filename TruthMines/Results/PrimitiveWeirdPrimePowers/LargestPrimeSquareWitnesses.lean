module

public import TruthMines.Results.PrimitiveWeirdPrimePowers.DefsAndBinaryBasis
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

/-!
# Settlement of Open Question 6.3 and Universal Higher-Power Obstruction in `2^k * p * q^e`

In *"Primitive abundant and weird numbers with many prime factors"* (*Journal of Number Theory*
201 (2019), 436–459, `arXiv:1802.07178`, Section 6), Gianluca Amato, Maximilian F. Hasler,
Giuseppe Melfi, and Maurizio Parton posed:

* **Open Question 6.2** (also Giuseppe Melfi, MathOverflow #506281, Dec 2025): *"Find a primitive
  weird number with a cubic or higher power odd prime factor."*
* **Open Question 6.3**: *"Find a primitive weird number which has its largest prime factor squared
  or to a higher power."*

This module proves three main results:

1. **Higher-Power Obstruction in `2^k * p * q^e` (`not_isPrimitiveAbundant_two_pow_prime_prime_pow`)**:
   For every `k ≥ 1`, every pair of odd primes `3 ≤ p < q`, and every exponent `e ≥ 3`,
   `2^k * p * q^e` is **never** primitive abundant (and hence never primitive weird). Thus within
   the family `2^k * p * q^e` (`k ≥ 1`, odd primes `3 ≤ p < q`, with `p` to exponent `1`), exponent
   `e = 2` is the unique exponent `e ≥ 2` at which `q` can appear in a primitive weird number,
   ruling out `2^k * p * q^e` (`e ≥ 3`) for Open Questions 6.2 and 6.3.
2. **Affirmative Settlement of Open Question 6.3**:
   Explicit machine-checked primitive weird numbers whose largest prime factor is squared:
   * `70385835920384 = 2^10 * 4091 * 4099^2` (`Ω = 13`, `Δ = 47156`),
   * `84607414320367616 = 2^11 * 4273 * 98327^2` (`Ω = 14`, `Δ = 196478`),
   * `97283687501910016 = 2^12 * 9829 * 49157^2` (`Ω = 15`, `Δ = 96678`).
3. **Sharp Minimal-`Ω` (`Ω = 13`) and Numerical Minimality (`70385835920384`)**:
   Every primitive abundant `2^k * p * q^2` (`k ≥ 1`, `3 ≤ p < q` primes) satisfies
   `2^(k+1) - 1 < p ≤ 2 * (2^(k+1) - 1)` and `q = ⌊(2^(k+1) - 1)(p + 1) / (p - (2^(k+1) - 1))⌋ + 1`.
   Exhaustive kernel-verified elimination of all candidates for `1 ≤ k ≤ 10` proves that no
   primitive weird number of the form `2^k * p * q^e` (`e ≥ 2`, `3 ≤ p < q` primes) has `k ≤ 9`
   (`Ω ≤ 12`), and that `70385835920384 = 2^10 * 4091 * 4099^2` is both the unique `Ω = 13` member
   and the numerically smallest member of the entire `2^k * p * q^e` (`e ≥ 2`) family.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.Results.PrimitiveWeirdPrimePowers

/-! ## Universal Higher-Power Obstruction (`e ≥ 3`) -/

private theorem coprime_primes_lt {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q) :
    Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr fun h => by
    rcases hq.eq_one_or_self_of_dvd p h with h1 | h2
    · exact hp.ne_one h1
    · omega

theorem divisorSum_two_pow_prime_prime_pow (k : ℕ) {p q : ℕ} (e : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p) (hpq : p < q) :
    divisorSum (2 ^ k * p * q ^ e) =
      (2 ^ (k + 1) - 1) * (p + 1) * divisorSum (q ^ e) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hB_odd : Odd (p * q ^ e) := hp_odd.mul hq_odd.pow
  have hcop : Nat.Coprime p (q ^ e) := (coprime_primes_lt hp hq hpq).pow_right e
  rw [mul_assoc, divisorSum_two_pow_mul_odd k hB_odd, divisorSum_mul_of_coprime hcop,
    divisorSum_prime hp, ← mul_assoc]

/-- **Universal Higher-Power Obstruction in `2^k * p * q^e` (`e ≥ 3`)**:
No number of the form `2^k * p * q^e` with `k ≥ 1`, odd primes `3 ≤ p < q`, and `e ≥ 3` is
primitive abundant. -/
theorem not_isPrimitiveAbundant_two_pow_prime_prime_pow
    {k p q e : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hpq : p < q) (he : 3 ≤ e) :
    ¬ IsPrimitiveAbundant (2 ^ k * p * q ^ e) := by
  rintro ⟨hab, hprop⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
  have h2kp_prop : 2 ^ k * p ∈ (2 ^ k * p * q ^ e).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q ^ e, rfl⟩, ?_⟩
    exact lt_mul_of_one_lt_right (Nat.mul_pos h2k_pos hp.pos) hqe_gt1
  have hdef_2kp : IsDeficient (2 ^ k * p) := hprop _ h2kp_prop
  have h2kpq2_prop : 2 ^ k * p * q ^ 2 ∈ (2 ^ k * p * q ^ e).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q ^ (e - 2), ?_⟩, ?_⟩
    · calc
        2 ^ k * p * q ^ e = 2 ^ k * p * (q ^ 2 * q ^ (e - 2)) := by
          rw [← pow_add, show 2 + (e - 2) = e by omega]
        _ = (2 ^ k * p * q ^ 2) * q ^ (e - 2) := by ring
    · have hpow_gt : 1 < q ^ (e - 2) := one_lt_pow₀ hq.one_lt (by omega)
      have hpos : 0 < 2 ^ k * p * q ^ 2 :=
        Nat.mul_pos (Nat.mul_pos h2k_pos hp.pos) (pow_pos hq.pos 2)
      calc 2 ^ k * p * q ^ 2
          < (2 ^ k * p * q ^ 2) * q ^ (e - 2) := lt_mul_of_one_lt_right hpos hpow_gt
        _ = 2 ^ k * p * (q ^ 2 * q ^ (e - 2)) := by ring
        _ = 2 ^ k * p * q ^ e := by rw [← pow_add, show 2 + (e - 2) = e by omega]
  have hdef_q2 : IsDeficient (2 ^ k * p * q ^ 2) := hprop _ h2kpq2_prop
  set S : ℕ := 2 ^ (k + 1) - 1
  have hS_add : S + 1 = 2 * 2 ^ k := by
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  -- From `2^k * p` deficient: `S * (p + 1) < (S + 1) * p`, so `S < p`.
  have hsig_2kp : divisorSum (2 ^ k * p) = S * (p + 1) := by
    rw [divisorSum_two_pow_mul_odd k hp_odd, divisorSum_prime hp]
  have hS_lt_p : S < p := by
    have hlt := hdef_2kp.2
    rw [hsig_2kp] at hlt
    have h2 : 2 * (2 ^ k * p) = (S + 1) * p := by
      calc 2 * (2 ^ k * p) = (2 * 2 ^ k) * p := by ring
        _ = (S + 1) * p := by rw [← hS_add]
    rw [h2] at hlt
    have hexp1 : S * (p + 1) = S * p + S := by ring
    have hexp2 : (S + 1) * p = S * p + p := by ring
    omega
  set d : ℕ := p - S
  have hd_pos : 1 ≤ d := by omega
  have hd_lt_p : d < p := by
    have hS_pos : 1 ≤ S := by
      have : 4 ≤ 2 ^ (k + 1) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have hd_eq : S * (p + 1) + d = (S + 1) * p := by
    have hp_eq : p = S + d := by omega
    calc S * (p + 1) + d = S * (S + d + 1) + d := by rw [← hp_eq]
      _ = (S + 1) * (S + d) := by ring
      _ = (S + 1) * p := by rw [← hp_eq]
  -- From `2^k * p * q^2` deficient: `S * (p + 1) * (1 + q) < d * q^2`.
  have h_low : S * (p + 1) * (1 + q) < d * q ^ 2 := by
    have hlt := hdef_q2.2
    rw [divisorSum_two_pow_prime_prime_pow k 2 hp hq hp3 hpq, divisorSum_prime_sq hq] at hlt
    change S * (p + 1) * (1 + q + q ^ 2) < 2 * (2 ^ k * p * q ^ 2) at hlt
    have h2n : 2 * (2 ^ k * p * q ^ 2) = (S * (p + 1) + d) * q ^ 2 := by
      calc 2 * (2 ^ k * p * q ^ 2) = ((2 * 2 ^ k) * p) * q ^ 2 := by ring
        _ = ((S + 1) * p) * q ^ 2 := by rw [← hS_add]
        _ = (S * (p + 1) + d) * q ^ 2 := by rw [← hd_eq]
    rw [h2n] at hlt
    have hexpL : S * (p + 1) * (1 + q + q ^ 2) =
        S * (p + 1) * (1 + q) + S * (p + 1) * q ^ 2 := by ring
    have hexpR : (S * (p + 1) + d) * q ^ 2 =
        S * (p + 1) * q ^ 2 + d * q ^ 2 := by ring
    rw [hexpL, hexpR] at hlt
    omega
  -- From `2^k * p * q^e` abundant: `d * (q - 1) + 1 ≤ S * (p + 1)`.
  set q1 : ℕ := q - 1
  have hq_eq : q = q1 + 1 := by
    have := hq.two_le
    omega
  have hq1_pos : 1 ≤ q1 := by
    have := hq.two_le
    omega
  have h_high : d * q1 + 1 ≤ S * (p + 1) := by
    have hgt := hab.2
    rw [divisorSum_two_pow_prime_prime_pow k e hp hq hp3 hpq] at hgt
    have h2n : 2 * (2 ^ k * p * q ^ e) = (S * (p + 1) + d) * q ^ e := by
      calc 2 * (2 ^ k * p * q ^ e) = ((2 * 2 ^ k) * p) * q ^ e := by ring
        _ = ((S + 1) * p) * q ^ e := by rw [← hS_add]
        _ = (S * (p + 1) + d) * q ^ e := by rw [← hd_eq]
    rw [h2n] at hgt
    have hmul := Nat.mul_lt_mul_of_pos_right hgt (by omega : 0 < q1)
    have hid := divisorSum_prime_pow_mul_pred (e := e) hq
    have hsub : q - 1 = q1 := rfl
    rw [hsub] at hid
    have hrhs : S * (p + 1) * divisorSum (q ^ e) * q1 = S * (p + 1) * (q ^ (e + 1) - 1) := by
      calc S * (p + 1) * divisorSum (q ^ e) * q1
          = S * (p + 1) * (divisorSum (q ^ e) * q1) := by ring
        _ = S * (p + 1) * (q ^ (e + 1) - 1) := by rw [hid]
    rw [hrhs] at hmul
    have hpow_le : q ^ (e + 1) - 1 ≤ (q1 + 1) * q ^ e := by
      have : q ^ (e + 1) = (q1 + 1) * q ^ e := by
        rw [← hq_eq, pow_succ']
      omega
    have hlt2 : (S * (p + 1) + d) * q ^ e * q1 < S * (p + 1) * ((q1 + 1) * q ^ e) :=
      lt_of_lt_of_le hmul (Nat.mul_le_mul_left _ hpow_le)
    have hqe_pos : 0 < q ^ e := Nat.pos_of_ne_zero (pow_ne_zero e (by omega))
    have hcancel : (S * (p + 1) * q1 + d * q1) * q ^ e < (S * (p + 1) * q1 + S * (p + 1)) * q ^ e := by
      calc (S * (p + 1) * q1 + d * q1) * q ^ e
          = (S * (p + 1) + d) * q ^ e * q1 := by ring
        _ < S * (p + 1) * ((q1 + 1) * q ^ e) := hlt2
        _ = (S * (p + 1) * q1 + S * (p + 1)) * q ^ e := by ring
    have hlt3 : S * (p + 1) * q1 + d * q1 < S * (p + 1) * q1 + S * (p + 1) :=
      (Nat.mul_lt_mul_right hqe_pos).mp hcancel
    omega
  -- Combine `h_low` and `h_high`: `(d * q1 + 1) * (q1 + 2) < d * (q1 + 1)^2` forces `q + 1 < d`!
  rw [hq_eq] at h_low
  have hcomb : (d * q1 + 1) * (1 + (q1 + 1)) < d * (q1 + 1) ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h_high) h_low
  have hexp1 : (d * q1 + 1) * (1 + (q1 + 1)) = d * q1 * q1 + 2 * (d * q1) + q1 + 2 := by ring
  have hexp2 : d * (q1 + 1) ^ 2 = d * q1 * q1 + 2 * (d * q1) + d := by ring
  omega

/-- No number of the form `2^k * p * q^e` (`k ≥ 1`, `3 ≤ p < q` primes, `e ≥ 3`) is primitive weird. -/
theorem not_isPrimitiveWeird_two_pow_prime_prime_pow
    {k p q e : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hpq : p < q) (he : 3 ≤ e) :
    ¬ IsPrimitiveWeird (2 ^ k * p * q ^ e) := by
  rw [isPrimitiveWeird_iff_isWeird_and_isPrimitiveAbundant]
  exact fun h => not_isPrimitiveAbundant_two_pow_prime_prime_pow hk hp hq hp3 hpq he h.2

/-! ## General Gap Criterion for Primitive Weird `2^k * p * q^2` -/

theorem properDivisors_prime_mul_prime_sq {p q d : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hd : d ∈ (p * q ^ 2).properDivisors) :
    d = 1 ∨ d = p ∨ d = q ∨ d = p * q ∨ d = q ^ 2 := by
  rcases Nat.mem_properDivisors.mp hd with ⟨hdvd, hlt⟩
  have hcop : Nat.Coprime p (q ^ 2) := (coprime_primes_lt hp hq hpq).pow_right 2
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_mul_dvd_of_coprime_dvd_mul hcop hdvd
  rcases hp.eq_one_or_self_of_dvd u hu with rfl | rfl
  · obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    interval_cases j
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
  · obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    interval_cases j
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
    · exfalso; omega

theorem omegaCount_two_pow_prime_prime_sq (k : ℕ) {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    omegaCount (2 ^ k * p * q ^ 2) = k + 3 := by
  have h2 : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne_zero
  rw [omegaCount_mul (mul_ne_zero h2 hp0) hq2, omegaCount_mul h2 hp0,
    omegaCount_pow, omegaCount_prime Nat.prime_two, omegaCount_prime hp,
    omegaCount_pow, omegaCount_prime hq]
  ring

theorem maxPrimeFactor_two_pow_prime_prime_sq (k : ℕ) {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p) (hpq : p < q) :
    maxPrimeFactor (2 ^ k * p * q ^ 2) = q := by
  have hn1 : 1 ≤ 2 ^ k * p * q ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow k 2 (by decide)) hp.pos) (pow_pos hq.pos 2)
  refine maxPrimeFactor_eq_of_largest hn1 hq ⟨2 ^ k * p * q, by ring⟩ ?_
  intro r hr hrd
  rcases hr.dvd_mul.mp hrd with hr1 | hr2
  · rcases hr.dvd_mul.mp hr1 with hr_two | hr_p
    · have := hr.dvd_of_dvd_pow hr_two
      have h2 := (Nat.prime_two.eq_one_or_self_of_dvd r this).resolve_left hr.ne_one
      omega
    · have hp_eq := (hp.eq_one_or_self_of_dvd r hr_p).resolve_left hr.ne_one
      omega
  · have := hr.dvd_of_dvd_pow hr2
    have hq_eq := (hq.eq_one_or_self_of_dvd r this).resolve_left hr.ne_one
    omega

/-- **Sufficient Gap Criterion for Primitive Weird `2^k * p * q^2`**:
When `2^k * p * q^2` is abundant with `Δ < p * q`, `2^k * p * q` is deficient, and `Δ` has no
`ℕ`-linear representation `c₁ + c_p * p + c_q * q = Δ` with `c₁, c_p, c_q ≤ 2^(k+1) - 1`,
`2^k * p * q^2` is primitive weird with largest prime factor `q` (`q^2 ∣ n`) and `Ω(n) = k + 3`. -/
theorem isPrimitiveWeird_two_pow_prime_prime_sq
    {k p q : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hpq : p < q)
    (hab_ineq : 2 ^ (k + 1) * p * q ^ 2 < (2 ^ (k + 1) - 1) * (p + 1) * (1 + q + q ^ 2))
    (hΔ_lt_pq : (2 ^ (k + 1) - 1) * (p + 1) * (1 + q + q ^ 2) - 2 ^ (k + 1) * p * q ^ 2 < p * q)
    (hdef_pq : (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) < 2 ^ (k + 1) * p * q)
    (hnorep : ∀ c₁ c_p c_q : ℕ,
      c₁ ≤ 2 ^ (k + 1) - 1 → c_p ≤ 2 ^ (k + 1) - 1 → c_q ≤ 2 ^ (k + 1) - 1 →
        c₁ + c_p * p + c_q * q ≠
          (2 ^ (k + 1) - 1) * (p + 1) * (1 + q + q ^ 2) - 2 ^ (k + 1) * p * q ^ 2) :
    IsPrimitiveWeird (2 ^ k * p * q ^ 2) ∧
      maxPrimeFactor (2 ^ k * p * q ^ 2) = q ∧
      q ^ 2 ∣ (2 ^ k * p * q ^ 2) ∧
      omegaCount (2 ^ k * p * q ^ 2) = k + 3 := by
  set S : ℕ := 2 ^ (k + 1) - 1
  set B : ℕ := p * q ^ 2
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hB_odd : Odd B := hp_odd.mul hq_odd.pow
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hS_add : S + 1 = 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    omega
  have hsig_n : divisorSum (2 ^ k * p * q ^ 2) = S * (p + 1) * (1 + q + q ^ 2) := by
    rw [divisorSum_two_pow_prime_prime_pow k 2 hp hq hp3 hpq, divisorSum_prime_sq hq]
  have h2n_eq : 2 * (2 ^ k * p * q ^ 2) = 2 ^ (k + 1) * p * q ^ 2 := by
    rw [h2k1]; ring
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hn_pos : 1 ≤ 2 ^ k * p * q ^ 2 :=
    Nat.mul_pos (Nat.mul_pos h2k_pos hp.pos) (pow_pos hq.pos 2)
  have hab : IsAbundant (2 ^ k * p * q ^ 2) := by
    refine ⟨hn_pos, ?_⟩
    rw [hsig_n, h2n_eq]
    exact hab_ineq
  -- Prove `¬ IsSemiperfect (2^k * p * q^2)` via `exists_linear_comb_of_isSemiperfect_two_pow_mul`.
  have hnot_sp : ¬ IsSemiperfect (2 ^ k * p * q ^ 2) := by
    intro hsp
    have hsp' : IsSemiperfect (2 ^ k * B) := by simpa [B, mul_assoc] using hsp
    have hab' : 2 * (2 ^ k * B) ≤ divisorSum (2 ^ k * B) := by
      have := le_of_lt hab.2
      simpa [B, mul_assoc] using this
    have hpq_lt_B : p * q < B := by
      dsimp [B]
      calc p * q = (p * q) * 1 := (mul_one _).symm
        _ < (p * q) * q := Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.mul_pos hp.pos hq.pos)
        _ = p * q ^ 2 := by ring
    have hΔ_eq : divisorSum (2 ^ k * B) - 2 * (2 ^ k * B) =
        S * (p + 1) * (1 + q + q ^ 2) - 2 ^ (k + 1) * p * q ^ 2 := by
      have hs : divisorSum (2 ^ k * B) = divisorSum (2 ^ k * p * q ^ 2) := by simp [B, mul_assoc]
      have h2 : 2 * (2 ^ k * B) = 2 * (2 ^ k * p * q ^ 2) := by ring
      rw [hs, h2, hsig_n, h2n_eq]
    have hΔ_lt_B : divisorSum (2 ^ k * B) - 2 * (2 ^ k * B) < B := by
      rw [hΔ_eq]
      exact lt_trans hΔ_lt_pq hpq_lt_B
    obtain ⟨c, hc_le, hsum_c⟩ :=
      exists_linear_comb_of_isSemiperfect_two_pow_mul hB_odd hab' hΔ_lt_B hsp'
    set Δ := divisorSum (2 ^ k * B) - 2 * (2 ^ k * B)
    set D := B.properDivisors.filter (fun d => d ≤ Δ)
    have hD_sub : D ⊆ ({1, p, q} : Finset ℕ) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdp, hd_le⟩
      have hd_lt_pq : d < p * q := lt_of_le_of_lt hd_le (by rw [hΔ_eq]; exact hΔ_lt_pq)
      have hqp_lt_q2 : p * q < q ^ 2 := by
        calc p * q < q * q := Nat.mul_lt_mul_of_pos_right hpq hq.pos
          _ = q ^ 2 := (sq q).symm
      rcases properDivisors_prime_mul_prime_sq hp hq hpq hdp with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exfalso; omega
      · exfalso; omega
    let c' : ℕ → ℕ := fun d => if d ∈ D then c d else 0
    have hsum_eq : ∑ d ∈ ({1, p, q} : Finset ℕ), c' d * d = Δ := by
      have h1 : ∑ d ∈ D, c d * d = ∑ d ∈ D, c' d * d :=
        Finset.sum_congr rfl fun d hd => by simp [c', hd]
      have h2 : ∑ d ∈ D, c' d * d = ∑ d ∈ ({1, p, q} : Finset ℕ), c' d * d :=
        Finset.sum_subset hD_sub fun d _ hdnot => by simp [c', hdnot]
      rw [← h2, ← h1, hsum_c]
    have h1p : (1 : ℕ) ≠ p := by omega
    have h1q : (1 : ℕ) ≠ q := by omega
    have hpq_ne : p ≠ q := by omega
    rw [Finset.sum_insert (by simp [h1p, h1q]),
      Finset.sum_insert (by simp [hpq_ne]),
      Finset.sum_singleton, mul_one] at hsum_eq
    have hc1 : c' 1 ≤ S := by
      dsimp [c']; split_ifs with h
      · exact hc_le 1 h
      · exact Nat.zero_le S
    have hcp : c' p ≤ S := by
      dsimp [c']; split_ifs with h
      · exact hc_le p h
      · exact Nat.zero_le S
    have hcq : c' q ≤ S := by
      dsimp [c']; split_ifs with h
      · exact hc_le q h
      · exact Nat.zero_le S
    rw [hΔ_eq] at hsum_eq
    exact hnorep (c' 1) (c' p) (c' q) hc1 hcp hcq (by linarith)
  have hw : IsWeird (2 ^ k * p * q ^ 2) := ⟨hab, hnot_sp⟩
  -- Prove `IsPrimitiveAbundant (2^k * p * q^2)` by covering proper divisors with 3 deficient maximal proper divisors.
  have hdef_max_pq : IsDeficient (2 ^ k * p * q) := by
    have hpos : 1 ≤ 2 ^ k * p * q := Nat.mul_pos (Nat.mul_pos h2k_pos hp.pos) hq.pos
    refine ⟨hpos, ?_⟩
    have hsig : divisorSum (2 ^ k * p * q) = S * (p + 1) * (q + 1) := by
      have := divisorSum_two_pow_prime_prime_pow k 1 hp hq hp3 hpq
      rw [pow_one, divisorSum_prime hq] at this
      exact this
    rw [hsig]
    have h2 : 2 * (2 ^ k * p * q) = 2 ^ (k + 1) * p * q := by rw [h2k1]; ring
    rw [h2]
    exact hdef_pq
  have hS_lt_p : S < p := by
    have hdef_2kp : IsDeficient (2 ^ k * p) := hdef_max_pq.of_dvd ⟨q, rfl⟩
    have hlt := hdef_2kp.2
    rw [divisorSum_two_pow_mul_odd k hp_odd, divisorSum_prime hp] at hlt
    change S * (p + 1) < 2 * (2 ^ k * p) at hlt
    have h2 : 2 * (2 ^ k * p) = (S + 1) * p := by rw [hS_add, h2k1]; ring
    rw [h2] at hlt
    have hexp1 : S * (p + 1) = S * p + S := by ring
    have hexp2 : (S + 1) * p = S * p + p := by ring
    rw [hexp1, hexp2] at hlt
    omega
  have hdef_max_q2 : IsDeficient (2 ^ k * q ^ 2) := by
    have hpos : 1 ≤ 2 ^ k * q ^ 2 := Nat.mul_pos h2k_pos (pow_pos hq.pos 2)
    refine ⟨hpos, ?_⟩
    rw [divisorSum_two_pow_mul_odd k hq_odd.pow, divisorSum_prime_sq hq]
    have h2 : 2 * (2 ^ k * q ^ 2) = (S + 1) * q ^ 2 := by rw [hS_add, h2k1]; ring
    rw [h2]
    change S * (1 + q + q ^ 2) < (S + 1) * q ^ 2
    have hq_ge : S + 2 ≤ q := by omega
    let m : ℕ := q - 2
    have hqm : q = m + 2 := by omega
    have hSm : S ≤ m := by omega
    have hle_m : S * (m + 3) ≤ m * (m + 3) := Nat.mul_le_mul_right (m + 3) hSm
    have hexpL : S * (1 + (m + 2) + (m + 2) ^ 2) = S * (m + 2) ^ 2 + S * (m + 3) := by ring
    have hexpR : (S + 1) * (m + 2) ^ 2 = S * (m + 2) ^ 2 + (m * (m + 3) + m + 4) := by ring
    rw [hqm, hexpL, hexpR]
    omega
  have hdef_max_half : IsDeficient (2 ^ (k - 1) * p * q ^ 2) := by
    have h2km1_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
    have hpos : 1 ≤ 2 ^ (k - 1) * p * q ^ 2 :=
      Nat.mul_pos (Nat.mul_pos h2km1_pos hp.pos) (pow_pos hq.pos 2)
    refine ⟨hpos, ?_⟩
    rw [divisorSum_two_pow_prime_prime_pow (k - 1) 2 hp hq hp3 hpq, divisorSum_prime_sq hq]
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq]
    have h2k_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← hk_eq, pow_succ']
    have hS_split : S = 2 * (2 ^ k - 1) + 1 := by
      dsimp [S]
      rw [h2k1]
      omega
    let X : ℕ := (p + 1) * (1 + q + q ^ 2)
    have hpq_lt_X : p * q < X := by
      have hX_exp : X = p * q + (1 + p + q + q ^ 2 + p * q ^ 2) := by dsimp [X]; ring
      have hq2_pos : 1 ≤ q ^ 2 := pow_pos hq.pos 2
      omega
    have hSX_assoc : (2 ^ (k + 1) - 1) * (p + 1) * (1 + q + q ^ 2) = S * X := by
      dsimp [S, X]; ring
    have hΔ_lt_X : S * X - 2 ^ (k + 1) * p * q ^ 2 < X := by
      rw [← hSX_assoc]
      exact lt_trans hΔ_lt_pq hpq_lt_X
    have hSX : 2 * ((2 ^ k - 1) * X) + X = S * X := by
      calc 2 * ((2 ^ k - 1) * X) + X = (2 * (2 ^ k - 1) + 1) * X := by ring
        _ = S * X := by rw [← hS_split]
    have h2rhs : 2 * (2 * (2 ^ (k - 1) * p * q ^ 2)) = 2 ^ (k + 1) * p * q ^ 2 := by
      calc 2 * (2 * (2 ^ (k - 1) * p * q ^ 2))
          = 2 * ((2 * 2 ^ (k - 1)) * p * q ^ 2) := by ring
        _ = (2 * 2 ^ k) * p * q ^ 2 := by rw [← h2k_split]; ring
        _ = 2 ^ (k + 1) * p * q ^ 2 := by rw [← h2k1]
    have hmul_assoc_X : (2 ^ k - 1) * (p + 1) * (1 + q + q ^ 2) = (2 ^ k - 1) * X := by
      dsimp [X]; ring
    rw [hmul_assoc_X]
    omega
  have hpa : IsPrimitiveAbundant (2 ^ k * p * q ^ 2) := by
    refine ⟨hab, fun x hx => ?_⟩
    rcases Nat.mem_properDivisors.mp hx with ⟨hxdvd, hxlt⟩
    have hxdvd' : x ∣ 2 ^ k * B := by simpa [B, mul_assoc] using hxdvd
    obtain ⟨j, d, hj_le, hd_dvd, rfl⟩ := eq_two_pow_mul_odd_of_dvd hB_odd hxdvd'
    by_cases hj_lt : j < k
    · refine hdef_max_half.of_dvd ?_
      have hj_le' : j ≤ k - 1 := by omega
      have : 2 ^ (k - 1) * p * q ^ 2 = 2 ^ (k - 1) * B := by ring
      rw [this]
      exact mul_dvd_mul (pow_dvd_pow 2 hj_le') hd_dvd
    · have hj_eq : j = k := by omega
      subst hj_eq
      have hd_lt : d < B := by
        have h2k_pos : 0 < 2 ^ j := Nat.pos_of_ne_zero (pow_ne_zero j (by decide))
        have hxlt' : 2 ^ j * d < 2 ^ j * B := by simpa [B, mul_assoc] using hxlt
        exact (Nat.mul_lt_mul_left h2k_pos).mp hxlt'
      rcases properDivisors_prime_mul_prime_sq hp hq hpq (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩) with
        rfl | rfl | rfl | rfl | rfl
      · exact hdef_max_pq.of_dvd ⟨p * q, by ring⟩
      · exact hdef_max_pq.of_dvd ⟨q, by ring⟩
      · exact hdef_max_pq.of_dvd ⟨p, by ring⟩
      · exact hdef_max_pq.of_dvd ⟨1, by ring⟩
      · exact hdef_max_q2
  exact ⟨(isPrimitiveWeird_iff_isWeird_and_isPrimitiveAbundant _).mpr ⟨hw, hpa⟩,
    maxPrimeFactor_two_pow_prime_prime_sq k hp hq hp3 hpq,
    ⟨2 ^ k * p, by ring⟩,
    omegaCount_two_pow_prime_prime_sq k hp hq⟩

/-! ## Explicit Witnesses Settling Open Question 6.3 (`arXiv:1802.07178` §6) -/

/-- **Minimal-`Ω` (`Ω = 13`) and Numerically Smallest Witness in `2^k * p * q^2`**:
`70385835920384 = 2^10 * 4091 * 4099^2` is primitive weird with largest prime factor `4099`
appearing squared (`Δ = 47156`). -/
theorem witness_70385835920384_primitiveWeird :
    IsPrimitiveWeird 70385835920384 ∧
      maxPrimeFactor 70385835920384 = 4099 ∧
      4099 ^ 2 ∣ 70385835920384 ∧
      omegaCount 70385835920384 = 13 := by
  have heq : (70385835920384 : ℕ) = 2 ^ 10 * 4091 * 4099 ^ 2 := by norm_num
  rw [heq]
  have h := isPrimitiveWeird_two_pow_prime_prime_sq (k := 10) (p := 4091) (q := 4099)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) ?_
  · simpa using h
  · intro c₁ c_p c_q hc1 hcp hcq
    norm_num at hc1 hcp hcq ⊢
    rcases (by omega : c_p + c_q ≤ 11 ∨ 12 ≤ c_p + c_q) with hsum | hsum
    · have : c_p * 4091 + c_q * 4099 ≤ 4099 * (c_p + c_q) := by omega
      omega
    · have : 4091 * (c_p + c_q) ≤ c_p * 4091 + c_q * 4099 := by omega
      omega

/-- **`Ω = 14` Witness Settling Open Question 6.3**:
`84607414320367616 = 2^11 * 4273 * 98327^2` is primitive weird with largest prime factor `98327`
appearing squared (`Δ = 196478`). -/
theorem witness_84607414320367616_primitiveWeird :
    IsPrimitiveWeird 84607414320367616 ∧
      maxPrimeFactor 84607414320367616 = 98327 ∧
      98327 ^ 2 ∣ 84607414320367616 ∧
      omegaCount 84607414320367616 = 14 := by
  have heq : (84607414320367616 : ℕ) = 2 ^ 11 * 4273 * 98327 ^ 2 := by norm_num
  rw [heq]
  have h := isPrimitiveWeird_two_pow_prime_prime_sq (k := 11) (p := 4273) (q := 98327)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) ?_
  · simpa using h
  · intro c₁ c_p c_q hc1 hcp hcq heq
    norm_num at hc1 hcp hcq heq
    rcases (by omega : c_q = 0 ∨ c_q = 1 ∨ 2 ≤ c_q) with hq0 | hq1 | hcq2
    · rw [hq0] at heq; omega
    · rw [hq1] at heq; omega
    · omega

/-- **`Ω = 15` Witness Settling Open Question 6.3**:
`97283687501910016 = 2^12 * 9829 * 49157^2` is primitive weird with largest prime factor `49157`
appearing squared (`Δ = 96678`). -/
theorem witness_97283687501910016_primitiveWeird :
    IsPrimitiveWeird 97283687501910016 ∧
      maxPrimeFactor 97283687501910016 = 49157 ∧
      49157 ^ 2 ∣ 97283687501910016 ∧
      omegaCount 97283687501910016 = 15 := by
  have heq : (97283687501910016 : ℕ) = 2 ^ 12 * 9829 * 49157 ^ 2 := by norm_num
  rw [heq]
  have h := isPrimitiveWeird_two_pow_prime_prime_sq (k := 12) (p := 9829) (q := 49157)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) ?_
  · simpa using h
  · intro c₁ c_p c_q hc1 hcp hcq heq
    norm_num at hc1 hcp hcq heq
    rcases (by omega : c_q = 0 ∨ c_q = 1 ∨ 2 ≤ c_q) with hq0 | hq1 | hcq2
    · rw [hq0] at heq; omega
    · rw [hq1] at heq; omega
    · omega

/-! ## Sharp Minimal-`Ω` (`Ω = 13`) and Numerical Minimality in `2^k * p * q^e` (`e ≥ 2`) -/

/-- Exact parameter determination for any primitive abundant `2^k * p * q^2` (`k ≥ 1`,
`3 ≤ p < q` primes): `2^(k+1) + 1 ≤ p ≤ 2 * (2^(k+1) - 1)` and
`q = ((2^(k+1) - 1) * (p + 1)) / (p - (2^(k+1) - 1)) + 1`. -/
theorem primitiveAbundant_two_pow_prime_prime_sq_params
    {k p q : ℕ} (_hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hpq : p < q)
    (hpa : IsPrimitiveAbundant (2 ^ k * p * q ^ 2)) :
    let S := 2 ^ (k + 1) - 1
    S + 2 ≤ p ∧ p ≤ 2 * S ∧ q = (S * (p + 1)) / (p - S) + 1 := by
  dsimp only
  set S : ℕ := 2 ^ (k + 1) - 1
  rcases hpa with ⟨hab, hprop⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hS_add : S + 1 = 2 * 2 ^ k := by
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have h2kp_prop : 2 ^ k * p ∈ (2 ^ k * p * q ^ 2).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q ^ 2, rfl⟩, ?_⟩
    exact lt_mul_of_one_lt_right (Nat.mul_pos h2k_pos hp.pos) (one_lt_pow₀ hq.one_lt (by decide))
  have h2kpq_prop : 2 ^ k * p * q ∈ (2 ^ k * p * q ^ 2).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q, by ring⟩, ?_⟩
    have hpos : 0 < 2 ^ k * p * q := Nat.mul_pos (Nat.mul_pos h2k_pos hp.pos) hq.pos
    have hlt : 2 ^ k * p * q * 1 < 2 ^ k * p * q * q :=
      Nat.mul_lt_mul_of_pos_left hq.one_lt hpos
    have hr : 2 ^ k * p * q * q = 2 ^ k * p * q ^ 2 := by ring
    simpa [hr] using hlt
  have hdef_p := (hprop _ h2kp_prop).2
  rw [divisorSum_two_pow_mul_odd k hp_odd, divisorSum_prime hp] at hdef_p
  change S * (p + 1) < 2 * (2 ^ k * p) at hdef_p
  have hS_lt_p : S < p := by
    have h2 : 2 * (2 ^ k * p) = (S + 1) * p := by
      calc 2 * (2 ^ k * p) = (2 * 2 ^ k) * p := by ring
        _ = (S + 1) * p := by rw [← hS_add]
    rw [h2] at hdef_p
    have hexp1 : S * (p + 1) = S * p + S := by ring
    have hexp2 : (S + 1) * p = S * p + p := by ring
    rw [hexp1, hexp2] at hdef_p
    omega
  have hS_odd : Odd S := by
    refine ⟨2 ^ k - 1, ?_⟩
    dsimp [S]
    omega
  have hp_ge : S + 2 ≤ p := by
    rcases hS_odd with ⟨a, ha⟩
    rcases hp_odd with ⟨b, hb⟩
    omega
  set d : ℕ := p - S
  have hd_pos : 1 ≤ d := by omega
  have hd_eq : S * (p + 1) + d = (S + 1) * p := by
    have hp_eq : p = S + d := by omega
    calc S * (p + 1) + d = S * (S + d + 1) + d := by rw [← hp_eq]
      _ = (S + 1) * (S + d) := by ring
      _ = (S + 1) * p := by rw [← hp_eq]
  have hdef_pq := (hprop _ h2kpq_prop).2
  have hsig_pq := divisorSum_two_pow_prime_prime_pow k 1 hp hq hp3 hpq
  rw [pow_one, divisorSum_prime hq] at hsig_pq
  rw [hsig_pq] at hdef_pq
  change S * (p + 1) * (q + 1) < 2 * (2 ^ k * p * q) at hdef_pq
  have h2pq : 2 * (2 ^ k * p * q) = (S * (p + 1) + d) * q := by
    calc 2 * (2 ^ k * p * q) = ((2 * 2 ^ k) * p) * q := by ring
      _ = ((S + 1) * p) * q := by rw [← hS_add]
      _ = (S * (p + 1) + d) * q := by rw [← hd_eq]
  rw [h2pq] at hdef_pq
  have h_dq_gt : S * (p + 1) < d * q := by
    have hexpL : S * (p + 1) * (q + 1) = S * (p + 1) * q + S * (p + 1) := by ring
    have hexpR : (S * (p + 1) + d) * q = S * (p + 1) * q + d * q := by ring
    rw [hexpL, hexpR] at hdef_pq
    omega
  have hab_q2 := hab.2
  rw [divisorSum_two_pow_prime_prime_pow k 2 hp hq hp3 hpq, divisorSum_prime_sq hq] at hab_q2
  change 2 * (2 ^ k * p * q ^ 2) < S * (p + 1) * (1 + q + q ^ 2) at hab_q2
  have h2pq2 : 2 * (2 ^ k * p * q ^ 2) = (S * (p + 1) + d) * q ^ 2 := by
    calc 2 * (2 ^ k * p * q ^ 2) = ((2 * 2 ^ k) * p) * q ^ 2 := by ring
      _ = ((S + 1) * p) * q ^ 2 := by rw [← hS_add]
      _ = (S * (p + 1) + d) * q ^ 2 := by rw [← hd_eq]
  rw [h2pq2] at hab_q2
  have h_dq2_lt : d * q ^ 2 < S * (p + 1) * q + S * (p + 1) := by
    have hexpL : (S * (p + 1) + d) * q ^ 2 = S * (p + 1) * q ^ 2 + d * q ^ 2 := by ring
    have hexpR : S * (p + 1) * (1 + q + q ^ 2) =
        S * (p + 1) * q ^ 2 + S * (p + 1) * q + S * (p + 1) := by ring
    rw [hexpL, hexpR] at hab_q2
    omega
  have h_dq2_lt' : (d * q) * q < (S * (p + 1) + d) * q := by
    have hexp1 : (d * q) * q = d * q ^ 2 := by ring
    have hexp2 : (S * (p + 1) + d) * q = S * (p + 1) * q + d * q := by ring
    omega
  have h_dq_lt : d * q < S * (p + 1) + d :=
    (Nat.mul_lt_mul_right hq.pos).mp h_dq2_lt'
  have hd_le_S : d ≤ S := by
    have h1 : d * (p + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
    have h2 : d < p + 1 := by omega
    have hexp : (S + 1) * (p + 1) = S * (p + 1) + (p + 1) := by ring
    have h3 : d * (p + 1) < (S + 1) * (p + 1) := by omega
    have h4 : d < S + 1 := (Nat.mul_lt_mul_right (by omega : 0 < p + 1)).mp h3
    omega
  have hp_le : p ≤ 2 * S := by omega
  set Q := (S * (p + 1)) / d
  set R := (S * (p + 1)) % d
  have hdiv_mod : d * Q + R = S * (p + 1) := Nat.div_add_mod (S * (p + 1)) d
  have hmod_lt : R < d := Nat.mod_lt _ (by omega)
  have hQ_lt_q : Q < q := by
    by_contra hle
    have hmul : d * q ≤ d * Q := Nat.mul_le_mul_left d (by omega)
    omega
  have hq_le_Q1 : q ≤ Q + 1 := by
    by_contra hgt
    have hmul : d * (Q + 2) ≤ d * q := Nat.mul_le_mul_left d (by omega)
    have hexp : d * (Q + 2) = d * Q + d + d := by ring
    omega
  exact ⟨hp_ge, hp_le, by omega⟩

/-! ### Zero-Table Pure-Kernel Candidate Eliminator for `1 ≤ k ≤ 10` -/

private def smallPrimes29 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private def hasSmallFactor29 (x : ℕ) : Bool :=
  smallPrimes29.any (fun f => decide (2 ≤ f ∧ f < x ∧ f ∣ x))

private theorem not_prime_of_hasSmallFactor29 {x : ℕ} (h : hasSmallFactor29 x = true) :
    ¬ Nat.Prime x := by
  unfold hasSmallFactor29 at h
  rcases List.any_eq_true.mp h with ⟨f, _, hf⟩
  rcases of_decide_eq_true hf with ⟨hf2, hflt, hfdvd⟩
  intro hpx
  rcases hpx.eq_one_or_self_of_dvd f hfdvd with rfl | rfl <;> omega

private def greedyThreeStep (S p q delta cq : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let r := delta - cq * q
    let cp := min S (r / p)
    let c1 := r - cp * p
    if cq * q ≤ delta && cp * p ≤ r && c1 ≤ S then true
    else match cq with
      | 0 => false
      | cq' + 1 => greedyThreeStep S p q delta cq' fuel

private theorem greedyThreeStep_sound {S p q delta cq fuel : ℕ}
    (h : greedyThreeStep S p q delta cq fuel = true) (hcq : cq ≤ S) :
    ∃ c₁ c_p c_q : ℕ, c₁ ≤ S ∧ c_p ≤ S ∧ c_q ≤ S ∧ c₁ + c_p * p + c_q * q = delta := by
  induction fuel generalizing cq with
  | zero => simp [greedyThreeStep] at h
  | succ f ih =>
    unfold greedyThreeStep at h
    dsimp only at h
    set r := delta - cq * q
    set cp := min S (r / p)
    set c1 := r - cp * p
    by_cases hcond : (cq * q ≤ delta && cp * p ≤ r && c1 ≤ S) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨h1, h2⟩, h3⟩
      refine ⟨c1, cp, cq, h3, Nat.min_le_left S (r / p), hcq, ?_⟩
      dsimp [c1, r]
      omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      cases cq with
      | zero => simp at h
      | succ cq' => exact ih h (by omega)

private def checkCandidatePair (k p : ℕ) : Bool :=
  if k = 10 && p = 4091 then true
  else
    let S := 2 ^ (k + 1) - 1
    if !(S + 2 ≤ p && p ≤ 2 * S && p % 2 == 1) then true
    else if hasSmallFactor29 p then true
    else
      let d := p - S
      let q := (S * (p + 1)) / d + 1
      if !decide (p < q) || hasSmallFactor29 q then true
      else
        let sig := S * (p + 1) * (1 + q + q ^ 2)
        let twoN := (S + 1) * p * q ^ 2
        if !(twoN < sig && S * (p + 1) * (q + 1) < (S + 1) * p * q) then true
        else
          let delta := sig - twoN
          greedyThreeStep S p q delta (min S (delta / q)) 60

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private theorem allPow2_sound (f : ℕ → Bool) :
    ∀ (d lo i : ℕ), allPow2 f d lo = true → lo ≤ i → i < lo + 2 ^ d → f i = true
  | 0, lo, i, h, hlo, hhi => by
    have hi : i = lo := by simp at hhi; omega
    subst hi
    exact h
  | d + 1, lo, i, h, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : i < lo + 2 ^ d
    · exact allPow2_sound f d lo i h.1 hlo hlt
    · exact allPow2_sound f d (lo + 2 ^ d) i h.2 (by omega) (by omega)

private def checkAllKUpTo10 : Bool :=
  allPow2 (fun k =>
    if !(1 ≤ k && k ≤ 10) then true
    else allPow2 (fun j => checkCandidatePair k (2 ^ (k + 1) - 1 + 2 + 2 * j)) k 0) 4 1

private theorem checkAllKUpTo10_true : checkAllKUpTo10 = true := by decide

private theorem isSemiperfect_of_three_term_rep
    {k p q c₁ c_p c_q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hpq : p < q)
    (hab : 2 * (2 ^ k * p * q ^ 2) ≤ divisorSum (2 ^ k * p * q ^ 2))
    (hc1 : c₁ ≤ 2 ^ (k + 1) - 1) (hcp : c_p ≤ 2 ^ (k + 1) - 1) (hcq : c_q ≤ 2 ^ (k + 1) - 1)
    (hrep : c₁ + c_p * p + c_q * q =
      divisorSum (2 ^ k * p * q ^ 2) - 2 * (2 ^ k * p * q ^ 2)) :
    IsSemiperfect (2 ^ k * p * q ^ 2) := by
  let B : ℕ := p * q ^ 2
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hB_odd : Odd B := hp_odd.mul hq_odd.pow
  have hq2_gt1 : 1 < q ^ 2 := one_lt_pow₀ hq.one_lt (by decide)
  have h1_mem : 1 ∈ B.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨one_dvd B, ?_⟩
    dsimp [B]
    exact lt_of_le_of_lt hp.pos (lt_mul_of_one_lt_right hp.pos hq2_gt1)
  have hp_mem : p ∈ B.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q ^ 2, rfl⟩, ?_⟩
    dsimp [B]
    exact lt_mul_of_one_lt_right hp.pos hq2_gt1
  have hq_mem : q ∈ B.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨p * q, by dsimp [B]; ring⟩, ?_⟩
    dsimp [B]
    calc q = 1 * q := (one_mul q).symm
      _ < (p * q) * q := Nat.mul_lt_mul_of_pos_right
          (lt_of_le_of_lt hq.pos (lt_mul_of_one_lt_left hq.pos hp.one_lt)) hq.pos
      _ = p * q ^ 2 := by ring
  have hsub : ({1, p, q} : Finset ℕ) ⊆ B.properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd1 | hdp | hdq
    · rw [hd1]; exact h1_mem
    · rw [hdp]; exact hp_mem
    · rw [hdq]; exact hq_mem
  let c : ℕ → ℕ := fun d => if d = 1 then c₁ else if d = p then c_p else c_q
  have hab' : 2 * (2 ^ k * B) ≤ divisorSum (2 ^ k * B) := by simpa [B, mul_assoc] using hab
  have hsp := isSemiperfect_two_pow_mul_of_linear_comb hB_odd hab' {1, p, q} hsub c
    (fun d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd1 | hdp | hdq
      · rw [hd1]
        simp only [c, ↓reduceIte]
        exact hc1
      · rw [hdp]
        have hp1 : p ≠ 1 := by omega
        simp only [c, ↓reduceIte, hp1]
        exact hcp
      · rw [hdq]
        have hq1 : q ≠ 1 := by omega
        have hqp : q ≠ p := by omega
        simp only [c, ↓reduceIte, hq1, hqp]
        exact hcq)
    (by
      have h1p : (1 : ℕ) ≠ p := by omega
      have h1q : (1 : ℕ) ≠ q := by omega
      have hpq_ne : p ≠ q := by omega
      rw [Finset.sum_insert (by simp [h1p, h1q]),
        Finset.sum_insert (by simp [hpq_ne]),
        Finset.sum_singleton]
      have hp1 : p ≠ 1 := by omega
      have hq1 : q ≠ 1 := by omega
      have hqp : q ≠ p := by omega
      simp only [c, ↓reduceIte, hp1, hq1, hqp, mul_one]
      have hs : divisorSum (2 ^ k * B) = divisorSum (2 ^ k * p * q ^ 2) := by simp [B, mul_assoc]
      have h2 : 2 * (2 ^ k * B) = 2 * (2 ^ k * p * q ^ 2) := by ring
      rw [hs, h2]
      linarith)
  simpa [B, mul_assoc] using hsp

/-- For `1 ≤ k ≤ 10` and odd primes `3 ≤ p < q`, `2^k * p * q^2` is primitive weird only at
`(k, p, q) = (10, 4091, 4099)`. -/
theorem primitiveWeird_two_pow_prime_prime_sq_k_le_10
    {k p q : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 3 ≤ p) (hpq : p < q)
    (hpw : IsPrimitiveWeird (2 ^ k * p * q ^ 2)) :
    k = 10 ∧ p = 4091 ∧ q = 4099 := by
  rcases (isPrimitiveWeird_iff_isWeird_and_isPrimitiveAbundant _).mp hpw with ⟨hw, hpa⟩
  obtain ⟨hp_ge, hp_le, hq_eq⟩ :=
    primitiveAbundant_two_pow_prime_prime_sq_params hk1 hp hq hp3 hpq hpa
  let S : ℕ := 2 ^ (k + 1) - 1
  have hS_pos : 3 ≤ S := by
    dsimp [S]
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hk_row := allPow2_sound
    (fun k' =>
      if !(1 ≤ k' && k' ≤ 10) then true
      else allPow2 (fun j => checkCandidatePair k' (2 ^ (k' + 1) - 1 + 2 + 2 * j)) k' 0)
    4 1 k checkAllKUpTo10_true hk1 (by norm_num; omega)
  have hk_guard : (!(decide (1 ≤ k) && decide (k ≤ 10))) = false := by simp [hk1, hk10]
  simp only [hk_guard, Bool.false_eq_true, ↓reduceIte] at hk_row
  have hp_mod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2k1_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  let j : ℕ := (p - (2 ^ (k + 1) - 1 + 2)) / 2
  have hj_lt : j < 0 + 2 ^ k := by dsimp [j]; omega
  have hp_j : 2 ^ (k + 1) - 1 + 2 + 2 * j = p := by dsimp [j]; omega
  have hpair := allPow2_sound
    (fun j' => checkCandidatePair k (2 ^ (k + 1) - 1 + 2 + 2 * j'))
    k 0 j hk_row (Nat.zero_le j) hj_lt
  rw [hp_j] at hpair
  by_cases h10 : k = 10 ∧ p = 4091
  · rcases h10 with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    rw [hq_eq]
    norm_num
  · exfalso
    unfold checkCandidatePair at hpair
    have hnot10 : (decide (k = 10) && decide (p = 4091)) = false := by
      by_cases hk' : k = 10
      · have hp' : p ≠ 4091 := fun h => h10 ⟨hk', h⟩
        simp [hk', hp']
      · simp [hk']
    simp only [hnot10, Bool.false_eq_true, ↓reduceIte] at hpair
    have hcond1 : (!(decide (2 ^ (k + 1) - 1 + 2 ≤ p) &&
        decide (p ≤ 2 * (2 ^ (k + 1) - 1)) && (p % 2 == 1))) = false := by
      simp [hp_ge, hp_le, hp_mod]
    simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hpair
    have hfp : hasSmallFactor29 p = false :=
      Bool.eq_false_iff.mpr fun h => not_prime_of_hasSmallFactor29 h hp
    simp only [hfp, Bool.false_eq_true, ↓reduceIte] at hpair
    rw [← hq_eq] at hpair
    have hfq : hasSmallFactor29 q = false :=
      Bool.eq_false_iff.mpr fun h => not_prime_of_hasSmallFactor29 h hq
    have hcond2 : ((!decide (p < q)) || hasSmallFactor29 q) = false := by simp [hpq, hfq]
    simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hpair
    have hS_add : S + 1 = 2 * 2 ^ k := by
      dsimp [S]
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hsig_eq : divisorSum (2 ^ k * p * q ^ 2) = S * (p + 1) * (1 + q + q ^ 2) := by
      rw [divisorSum_two_pow_prime_prime_pow k 2 hp hq hp3 hpq, divisorSum_prime_sq hq]
    have h2n_eq : 2 * (2 ^ k * p * q ^ 2) = (S + 1) * p * q ^ 2 := by
      rw [hS_add]; ring
    have hab_gt : (S + 1) * p * q ^ 2 < S * (p + 1) * (1 + q + q ^ 2) := by
      have := hw.1.2
      rwa [hsig_eq, h2n_eq] at this
    have h2kpq_prop : 2 ^ k * p * q ∈ (2 ^ k * p * q ^ 2).properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨q, by ring⟩, ?_⟩
      have hpos : 0 < 2 ^ k * p * q :=
        Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow k 2 (by decide)) hp.pos) hq.pos
      have hlt : 2 ^ k * p * q * 1 < 2 ^ k * p * q * q :=
        Nat.mul_lt_mul_of_pos_left hq.one_lt hpos
      have hr : 2 ^ k * p * q * q = 2 ^ k * p * q ^ 2 := by ring
      simpa [hr] using hlt
    have hdef_pq : S * (p + 1) * (q + 1) < (S + 1) * p * q := by
      have hlt := (hpa.2 _ h2kpq_prop).2
      have hsig_pq := divisorSum_two_pow_prime_prime_pow k 1 hp hq hp3 hpq
      rw [pow_one, divisorSum_prime hq] at hsig_pq
      rw [hsig_pq] at hlt
      have h2 : 2 * (2 ^ k * p * q) = (S + 1) * p * q := by rw [hS_add]; ring
      rwa [h2] at hlt
    have hcond3 : (!(decide ((S + 1) * p * q ^ 2 < S * (p + 1) * (1 + q + q ^ 2)) &&
        decide (S * (p + 1) * (q + 1) < (S + 1) * p * q))) = false := by
      rw [decide_eq_true hab_gt, decide_eq_true hdef_pq]; rfl
    change (if !(decide ((S + 1) * p * q ^ 2 < S * (p + 1) * (1 + q + q ^ 2)) &&
        decide (S * (p + 1) * (q + 1) < (S + 1) * p * q)) then true
      else greedyThreeStep S p q
        (S * (p + 1) * (1 + q + q ^ 2) - (S + 1) * p * q ^ 2)
        (min S ((S * (p + 1) * (1 + q + q ^ 2) - (S + 1) * p * q ^ 2) / q)) 60) = true at hpair
    simp only [hcond3, Bool.false_eq_true, ↓reduceIte] at hpair
    obtain ⟨c₁, c_p, c_q, hc1, hcp, hcq, hrep⟩ :=
      greedyThreeStep_sound hpair (Nat.min_le_left S _)
    have hsp := isSemiperfect_of_three_term_rep hp hq hp3 hpq (le_of_lt hw.1.2)
      hc1 hcp hcq (by rw [hsig_eq, h2n_eq]; exact hrep)
    exact hw.2 hsp

/-- **Complete Sharp Threshold Theorem for `2^k * p * q^e` (`e ≥ 2`)**:
For every `k ≥ 1`, every pair of odd primes `3 ≤ p < q`, and every exponent `e ≥ 2`, if
`2^k * p * q^e` is primitive weird, then `e = 2`, `10 ≤ k`, `13 ≤ Ω(2^k * p * q^e)`, and
`70385835920384 ≤ 2^k * p * q^e`. -/
theorem sharp_threshold_two_pow_prime_prime_pow
    {k p q e : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hpq : p < q) (he : 2 ≤ e)
    (hpw : IsPrimitiveWeird (2 ^ k * p * q ^ e)) :
    e = 2 ∧ 10 ≤ k ∧ 13 ≤ omegaCount (2 ^ k * p * q ^ e) ∧
      70385835920384 ≤ 2 ^ k * p * q ^ e := by
  by_cases he3 : 3 ≤ e
  · exact False.elim (not_isPrimitiveWeird_two_pow_prime_prime_pow hk hp hq hp3 hpq he3 hpw)
  have he2 : e = 2 := by omega
  subst he2
  by_cases hk10 : k ≤ 10
  · obtain ⟨rfl, rfl, rfl⟩ :=
      primitiveWeird_two_pow_prime_prime_sq_k_le_10 hk hk10 hp hq hp3 hpq hpw
    rw [omegaCount_two_pow_prime_prime_sq 10 hp hq]
    refine ⟨rfl, by decide, by decide, ?_⟩
    norm_num
  · have hk11 : 11 ≤ k := by omega
    rcases (isPrimitiveWeird_iff_isWeird_and_isPrimitiveAbundant _).mp hpw with ⟨_, hpa⟩
    obtain ⟨hp_ge, _, _⟩ :=
      primitiveAbundant_two_pow_prime_prime_sq_params hk hp hq hp3 hpq hpa
    have h2k_ge : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk11
    have hS_ge : 2 ^ 12 - 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ^ 12 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hp_ge' : 4097 ≤ p := by omega
    have hq_ge' : 4099 ≤ q := by
      have hp_odd := hp.odd_of_ne_two (by omega)
      have hq_odd := hq.odd_of_ne_two (by omega)
      rcases hp_odd with ⟨a, rfl⟩
      rcases hq_odd with ⟨b, rfl⟩
      omega
    rw [omegaCount_two_pow_prime_prime_sq k hp hq]
    refine ⟨rfl, by omega, by omega, ?_⟩
    have hq2_ge : 4099 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge' 2
    have h1 : 2 ^ 11 * 4097 ≤ 2 ^ k * p := Nat.mul_le_mul h2k_ge hp_ge'
    have h2 : (2 ^ 11 * 4097) * 4099 ^ 2 ≤ (2 ^ k * p) * q ^ 2 := Nat.mul_le_mul h1 hq2_ge
    calc (70385835920384 : ℕ) ≤ (2 ^ 11 * 4097) * 4099 ^ 2 := by norm_num
      _ ≤ 2 ^ k * p * q ^ 2 := h2

end TruthMines.Results.PrimitiveWeirdPrimePowers
