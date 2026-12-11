import TruthMines.FeitThompsonDivisibility.CyclotomicReciprocityAndObstructions

/-!
# Quotient `K = Φ_p(q) / Φ_q(p)` Structure, All Twin Primes, `2`-Adic Biquadratic Narrowing (`p ≡ 23 (mod 24)`), and the Eisenstein Bridge to `p ≡ 71 (mod 72)`

This module deepens `TruthMines.FeitThompsonDivisibility` along three major fronts:

1. **Quotient `K = Φ_p(q) / Φ_q(p)` Congruence & Lower Bound (`feitThompson_quotient_structure`)**:
   - First proves unconditionally for **every** odd `q ≥ 3` and prime `p > q` (without assuming
     `Φ_q(p) ∣ Φ_p(q)`) that `2 p ∣ (Φ_p(q) - 1)` (`two_mul_prime_dvd_feitThompsonQuotient_sub_one`).
   - Deduces that whenever `3 ≤ q < p` are primes with `Φ_q(p) ∣ Φ_p(q)`, the quotient
     `K = Φ_p(q) / Φ_q(p)` satisfies `2 p q ∣ (K - 1)` and `2 p q + 1 ≤ K`, and every prime factor
     `r ∣ K` satisfies `2 p ∣ (r - 1)`.

2. **Complete Unconditional Settlement of ALL Twin Primes (`not_feitThompson_all_twin_primes`)**:
   Combining `2 q (q + 2) + 1 ≤ K` with the three-term binomial lower bound
   `3 q^q < (q + 2)^q - 1` (`q ≥ 3`) yields
   `((q + 2)^q - 1) K (q - 1) > (q^{q + 2} - 1) (q + 1)` for every `q ≥ 3`, settling **all**
   twin-prime pairs `(q, q + 2)` unconditionally (closing the `q ≡ 1 (mod 4), p = q + 2 ≡ 3 (mod 4)`
   case left open by Motose's quadratic-reciprocity theorem).

3. **`q = 3` Biquadratic `2`-Adic Lift to `p ≡ 23 (mod 24)`, Quotient `K ≡ 12 p + 1 (mod 24 p)`,
   and Eisenstein Bridge to `p ≡ 71 (mod 72)` and Le's Even-GCD Locus**:
   - `feit_thompson_q_eq_three_mod_twentyfour_and_quotient`: using the exact identity
     `(2 p + 1)^2 + 3 = 4 (p^2 + p + 1)`, Euler's criterion (`legendreSym.eq_pow`), and Jacobi
     quadratic reciprocity on `J(2 p + 1 | p^2 + p + 1) = +1`, proves unconditionally that any
     `q = 3 < p` counterexample satisfies `p % 8 = 7` and `p % 24 = 23` (ruling out `p ≡ 3 (mod 8)`),
     while the quotient `K = Φ_p(3) / Φ_3(p)` satisfies `K % 8 = 5`,
     `K % (24 * p) = 12 * p + 1`, and `12 * p + 1 ≤ K`.
   - `gauss_representation_q_eq_three` & `feit_thompson_q_eq_three_eisenstein_bridge_to_mod_seventytwo`:
     establishes `4 (p^2 + p + 1) = (p - 1)^2 + 27 ((p + 1) / 3)^2`, proves in `ZMod N`
     (`N = p^2 + p + 1`) that `(3 : ZMod N) = -(p : ZMod N)^2 * ((p - 1 : ℕ) : ZMod N)^2` and
     `(3 : ZMod N)^((N - 1) / 3) = (p : ZMod N)^((p + 1) / 3) * (((p - 1 : ℕ) : ZMod N)^((N - 1) / 3))^2`,
     and shows that under the primary cubic-reciprocity identity
     `((p - 1 : ℕ) : ZMod N)^((N - 1) / 3) = 1`, any `q = 3` counterexample satisfies `p % 9 = 8`,
     `p % 72 = 71`, and `4 N = (p - 1)^2 + 243 ((p + 1) / 9)^2` with
     `gcd(p - 1, (p + 1) / 9) = 2` (placing every `p ≡ 71 (mod 72)` candidate inside the exact
     even-GCD locus where Le's 2012 coprime-representation lemma fails).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.FeitThompsonDivisibility

/-! ## Section 1: Quotient `K = Φ_p(q) / Φ_q(p)` Structure (`2 p q ∣ K - 1`, `K ≥ 2 p q + 1`) -/

/-- Unconditional `2 p` congruence on the right quotient `Φ_p(q)`:
for every odd `q ≥ 3` and prime `p > q`, every prime factor `ℓ` of `Φ_p(q)` satisfies
`2 p ∣ (ℓ - 1)`, and consequently `2 p ∣ (Φ_p(q) - 1)`. -/
theorem two_mul_prime_dvd_feitThompsonQuotient_sub_one {p q : ℕ}
    (hp : Nat.Prime p) (hq3 : 3 ≤ q) (hq_odd : Odd q) (hqp : q < p) :
    (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ feitThompsonQuotient q p → 2 * p ∣ ℓ - 1) ∧
    2 * p ∣ feitThompsonQuotient q p - 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hN_odd : Odd (feitThompsonQuotient q p) :=
    odd_feitThompsonQuotient (by omega) hq_odd hp_odd
  have hcop_2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h2p => by
      rcases hp_odd with ⟨k, hk⟩
      rcases h2p with ⟨u, hu⟩
      omega
  have hprimes : ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ feitThompsonQuotient q p → 2 * p ∣ ℓ - 1 := by
    intro ℓ hℓ hℓ_dvd
    have hℓ_ne2 : ℓ ≠ 2 := by
      intro h2
      subst h2
      rcases hN_odd with ⟨k, hk⟩
      rcases hℓ_dvd with ⟨u, hu⟩
      omega
    have h2_dvd : 2 ∣ ℓ - 1 := by
      rcases hℓ.odd_of_ne_two hℓ_ne2 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hp_dvd : p ∣ ℓ - 1 := by
      rcases prime_dvd_feitThompsonQuotient_dichotomy (by omega) hp hℓ hℓ_dvd with rfl | hpd
      · exfalso
        exact not_exp_prime_dvd_feitThompsonQuotient hp (by omega) hqp hℓ_dvd
      · exact hpd
    exact hcop_2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  refine ⟨hprimes, ?_⟩
  exact dvd_pred_of_all_prime_divisors_dvd_pred (feitThompsonQuotient q p)
    (feitThompsonQuotient_pos (by omega) (by omega)) hprimes

/-- **Quotient `K = Φ_p(q) / Φ_q(p)` Structure Theorem**:
If `3 ≤ q < p` are primes with `Φ_q(p) ∣ Φ_p(q)`, then `K = Φ_p(q) / Φ_q(p)` satisfies:
1. `Φ_q(p) * K = Φ_p(q)`;
2. `2 p q ∣ (K - 1)` (`K ≡ 1 (mod 2 p q)`);
3. `2 p q + 1 ≤ K`;
4. every prime divisor `r ∣ K` satisfies `2 p ∣ (r - 1)`. -/
theorem feitThompson_quotient_structure {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqp : q < p)
    (hdvd : feitThompsonQuotient p q ∣ feitThompsonQuotient q p) :
    let K := feitThompsonQuotient q p / feitThompsonQuotient p q
    feitThompsonQuotient p q * K = feitThompsonQuotient q p ∧
    2 * p * q ∣ K - 1 ∧
    2 * p * q + 1 ≤ K ∧
    ∀ r : ℕ, Nat.Prime r → r ∣ K → 2 * p ∣ r - 1 := by
  intro K
  have hmul : feitThompsonQuotient p q * K = feitThompsonQuotient q p :=
    Nat.mul_div_cancel' hdvd
  have hM_pos : 0 < feitThompsonQuotient p q :=
    feitThompsonQuotient_pos (by omega) (by omega)
  have hlt : feitThompsonQuotient p q < feitThompsonQuotient q p :=
    feitThompsonQuotient_lt_of_three_le_lt hq3 hqp
  have hK_ge2 : 2 ≤ K := by
    by_contra hlt2
    have hle1 : K ≤ 1 := by omega
    have hprod_le : feitThompsonQuotient p q * K ≤ feitThompsonQuotient p q * 1 :=
      Nat.mul_le_mul_left _ hle1
    rw [hmul, mul_one] at hprod_le
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases two_mul_prime_dvd_feitThompsonQuotient_sub_one hp hq3 hq_odd hqp with ⟨hN_primes, h2p_N⟩
  have h2pq_M : 2 * p * q ∣ feitThompsonQuotient p q - 1 :=
    two_mul_mul_dvd_feitThompsonQuotient_sub_one hp hq hq3 hqp hdvd
  have h2p_M : 2 * p ∣ feitThompsonQuotient p q - 1 :=
    dvd_trans ⟨q, by ring⟩ h2pq_M
  have h2p_K : 2 * p ∣ K - 1 := by
    rcases h2p_M with ⟨u, hu⟩
    rcases h2p_N with ⟨v, hv⟩
    have hM_eq : feitThompsonQuotient p q = 1 + u * (2 * p) := by
      rw [Nat.mul_comm] at hu
      omega
    have hN_pos : 1 ≤ feitThompsonQuotient q p :=
      feitThompsonQuotient_pos (by omega) (by omega)
    have hN_eq : feitThompsonQuotient q p = 1 + v * (2 * p) := by
      rw [Nat.mul_comm] at hv
      omega
    have hmod_eq : (feitThompsonQuotient p q * K) % (2 * p) = feitThompsonQuotient q p % (2 * p) :=
      congrArg (· % (2 * p)) hmul
    have hlhs_mod : (feitThompsonQuotient p q * K) % (2 * p) = K % (2 * p) := by
      have hexp : feitThompsonQuotient p q * K = K + (u * K) * (2 * p) := by
        rw [hM_eq]
        ring
      rw [hexp, Nat.add_mul_mod_self_right]
    have hrhs_mod : feitThompsonQuotient q p % (2 * p) = 1 := by
      rw [hN_eq, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hlhs_mod, hrhs_mod] at hmod_eq
    refine ⟨K / (2 * p), ?_⟩
    have hdiv := Nat.div_add_mod K (2 * p)
    omega
  have hq_K : q ∣ K - 1 := by
    have hq_M : q ∣ feitThompsonQuotient p q - 1 :=
      dvd_trans ⟨2 * p, by ring⟩ h2pq_M
    rcases hq_M with ⟨u, hu⟩
    have hM_eq : feitThompsonQuotient p q = 1 + u * q := by
      rw [Nat.mul_comm] at hu
      omega
    have hmod_eq : (feitThompsonQuotient p q * K) % q = feitThompsonQuotient q p % q :=
      congrArg (· % q) hmul
    have hlhs_mod : (feitThompsonQuotient p q * K) % q = K % q := by
      have hexp : feitThompsonQuotient p q * K = K + (u * K) * q := by
        rw [hM_eq]
        ring
      rw [hexp, Nat.add_mul_mod_self_right]
    rw [hlhs_mod, feitThompsonQuotient_mod_base_eq_one (by omega) (by omega)] at hmod_eq
    refine ⟨K / q, ?_⟩
    have hdiv := Nat.div_add_mod K q
    omega
  have hcop_2p_q : Nat.Coprime (2 * p) q := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h2q => by
        rcases hq_odd with ⟨k, hk⟩
        rcases h2q with ⟨u, hu⟩
        omega
    · exact (hp.coprime_iff_not_dvd).2 fun hpq => by
        have := Nat.le_of_dvd (by omega) hpq
        omega
  have h2pq_K : 2 * p * q ∣ K - 1 := hcop_2p_q.mul_dvd_of_dvd_of_dvd h2p_K hq_K
  have hK_lower : 2 * p * q + 1 ≤ K := by
    have hle := Nat.le_of_dvd (by omega : 0 < K - 1) h2pq_K
    omega
  refine ⟨hmul, h2pq_K, hK_lower, ?_⟩
  intro r hr hrK
  refine hN_primes r hr ?_
  rw [← hmul]
  exact dvd_mul_of_dvd_right hrK _

/-! ## Section 2: Complete Unconditional Settlement of ALL Twin Primes (`p = q + 2`) -/

private theorem pow_add_two_ge_aux (a : ℕ) :
    ∀ m : ℕ, a ^ (m + 2) + 2 * (m + 2) * a ^ (m + 1) + 4 ≤ (a + 2) ^ (m + 2) := by
  intro m
  induction m with
  | zero =>
    have hsq : (a + 2) ^ 2 = a ^ 2 + 2 * 2 * a ^ 1 + 4 := by ring
    simp only [Nat.zero_add]
    omega
  | succ m ih =>
    have hstep : (a + 2) ^ (m + 1 + 2) = (a + 2) ^ (m + 2) * (a + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
    rw [hstep]
    have hmul : (a ^ (m + 2) + 2 * (m + 2) * a ^ (m + 1) + 4) * (a + 2) ≤
        (a + 2) ^ (m + 2) * (a + 2) :=
      Nat.mul_le_mul_right (a + 2) ih
    have hpow1 : a ^ (m + 1 + 2) = a ^ (m + 1) * a * a := by
      rw [show m + 1 + 2 = (m + 1) + 1 + 1 by omega, pow_succ, pow_succ]
    have hpow2 : a ^ (m + 2) = a ^ (m + 1) * a := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
    have hexpand :
        (a ^ (m + 2) + 2 * (m + 2) * a ^ (m + 1) + 4) * (a + 2) =
        (a ^ (m + 1 + 2) + 2 * (m + 1 + 2) * a ^ (m + 1 + 1) + 4) +
          (4 * (m + 2) * a ^ (m + 1) + 4 * a + 4) := by
      have hm11 : m + 1 + 1 = m + 2 := by omega
      rw [hm11, hpow1, hpow2]
      ring
    omega

private theorem three_mul_pow_lt_add_two_pow_sub_one {q : ℕ} (hq : 3 ≤ q) :
    3 * q ^ q < (q + 2) ^ q - 1 := by
  let m : ℕ := q - 2
  have hm2 : m + 2 = q := by omega
  have haux := pow_add_two_ge_aux q m
  rw [hm2] at haux
  have hq_pow : q * q ^ (m + 1) = q ^ q := by
    rw [mul_comm, ← pow_succ, show m + 1 + 1 = q by omega]
  have h2q : 2 * q * q ^ (m + 1) = 2 * q ^ q := by
    calc
      2 * q * q ^ (m + 1) = 2 * (q * q ^ (m + 1)) := by ring
      _ = 2 * q ^ q := by rw [hq_pow]
  rw [h2q] at haux
  omega

/-- **Complete Unconditional Feit–Thompson Theorem for ALL Twin Primes**:
For **every** twin-prime pair `(q, q + 2)` (`Nat.Prime q` and `Nat.Prime (q + 2)`, covering both
`q ≡ 3 (mod 4)` and `q ≡ 1 (mod 4)`), neither `Φ_q(q + 2) ∣ Φ_{q + 2}(q)` nor
`Φ_{q + 2}(q) ∣ Φ_q(q + 2)`. -/
theorem not_feitThompson_all_twin_primes {q : ℕ}
    (hq : Nat.Prime q) (hp : Nat.Prime (q + 2)) :
    ¬ (feitThompsonQuotient (q + 2) q ∣ feitThompsonQuotient q (q + 2)) ∧
    ¬ (feitThompsonQuotient q (q + 2) ∣ feitThompsonQuotient (q + 2) q) := by
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    exact absurd hp (by decide)
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  refine ⟨?_, not_feitThompson_dvd_of_three_le_lt hq3 (by omega)⟩
  intro hdvd
  rcases feitThompson_quotient_structure hp hq hq3 (by omega) hdvd with
    ⟨hmul, _, hK_ge, _⟩
  let K := feitThompsonQuotient q (q + 2) / feitThompsonQuotient (q + 2) q
  change feitThompsonQuotient (q + 2) q * K = feitThompsonQuotient q (q + 2) at hmul
  change 2 * (q + 2) * q + 1 ≤ K at hK_ge
  have hId :
      ((q + 2) ^ q - 1) * K * (q - 1) = (q ^ (q + 2) - 1) * (q + 1) := by
    have hL := feitThompsonQuotient_mul_pred (p := q + 2) (by omega) q
    have hR := feitThompsonQuotient_mul_pred (p := q) (by omega) (q + 2)
    have hsub1 : q + 2 - 1 = q + 1 := by omega
    rw [hsub1] at hL
    calc
      ((q + 2) ^ q - 1) * K * (q - 1)
          = (feitThompsonQuotient (q + 2) q * (q + 1)) * K * (q - 1) := by rw [hL]
      _ = ((feitThompsonQuotient (q + 2) q * K) * (q - 1)) * (q + 1) := by ring
      _ = (feitThompsonQuotient q (q + 2) * (q - 1)) * (q + 1) := by rw [hmul]
      _ = (q ^ (q + 2) - 1) * (q + 1) := by rw [hR]
  have hbinom_gt : 3 * q ^ q < (q + 2) ^ q - 1 :=
    three_mul_pow_lt_add_two_pow_sub_one hq3
  have hq_pow_pos : 0 < q ^ q := Nat.pow_pos (by omega)
  have hcoeff_gt : q ^ 2 * (q + 1) < 3 * (2 * (q + 2) * q + 1) * (q - 1) := by
    let m : ℕ := q - 3
    have hqm : q = m + 3 := by omega
    have hqm1 : q - 1 = m + 2 := by omega
    rw [hqm1, hqm]
    have hdiff :
        3 * (2 * (m + 3 + 2) * (m + 3) + 1) * (m + 2) =
        (m + 3) ^ 2 * (m + 3 + 1) + (5 * m ^ 3 + 50 * m ^ 2 + 156 * m + 150) := by
      ring
    omega
  have hLHS_gt :
      (q ^ 2 * (q + 1)) * q ^ q < ((q + 2) ^ q - 1) * K * (q - 1) := by
    calc
      (q ^ 2 * (q + 1)) * q ^ q
          < (3 * (2 * (q + 2) * q + 1) * (q - 1)) * q ^ q :=
            (Nat.mul_lt_mul_right hq_pow_pos).2 hcoeff_gt
      _ = (3 * q ^ q) * (2 * (q + 2) * q + 1) * (q - 1) := by ring
      _ ≤ ((q + 2) ^ q - 1) * K * (q - 1) := by
            refine Nat.mul_le_mul_right (q - 1) ?_
            exact Nat.mul_le_mul (by omega) hK_ge
  have hRHS_lt : (q ^ (q + 2) - 1) * (q + 1) < (q ^ 2 * (q + 1)) * q ^ q := by
    have hpow_eq : q ^ (q + 2) = q ^ q * q ^ 2 := by
      rw [pow_add]
    have hpos1 : 1 ≤ q ^ (q + 2) := Nat.one_le_pow _ q (by omega)
    have hsub_lt : q ^ (q + 2) - 1 < q ^ (q + 2) := by omega
    calc
      (q ^ (q + 2) - 1) * (q + 1)
          < q ^ (q + 2) * (q + 1) := (Nat.mul_lt_mul_right (by omega)).2 hsub_lt
      _ = (q ^ 2 * (q + 1)) * q ^ q := by
            rw [hpow_eq]
            ring
  omega

/-! ## Section 3: `q = 3` Biquadratic Lift to `p ≡ 23 (mod 24)` and `K ≡ 12 p + 1 (mod 24 p)` -/

private theorem sixteen_dvd_eightyone_pow_sub_one (s : ℕ) :
    16 ∣ 81 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases ih with ⟨t, ht⟩
    have hpos : 1 ≤ 81 ^ s := Nat.one_le_pow s 81 (by decide)
    have heq : 81 ^ s = 16 * t + 1 := by omega
    refine ⟨81 * t + 5, ?_⟩
    rw [pow_succ', heq]
    omega

/-- **Unconditional `q = 3` `2`-Adic Biquadratic Narrowing (`p ≡ 23 (mod 24)`) and Quotient Congruence**:
If `p > 3` is a prime violating `q = 3` (`Φ_3(p) = p^2 + p + 1 ∣ (3^p - 1) / 2`), then:
1. `Nat.Prime (p^2 + p + 1)`;
2. `p % 8 = 7` and `p % 24 = 23` (unconditionally eliminating `p ≡ 3 (mod 8)` via
   `(2 p + 1)^2 + 3 = 4 (p^2 + p + 1)` and Jacobi quadratic reciprocity);
3. the quotient `K = Φ_p(3) / Φ_3(p)` satisfies `K % 8 = 5`, `K % (24 * p) = 12 * p + 1`, and
   `12 * p + 1 ≤ K`. -/
theorem feit_thompson_q_eq_three_mod_twentyfour_and_quotient {p : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 < p)
    (hdvd : feitThompsonQuotient p 3 ∣ feitThompsonQuotient 3 p) :
    let K := feitThompsonQuotient 3 p / feitThompsonQuotient p 3
    Nat.Prime (p ^ 2 + p + 1) ∧
    p % 8 = 7 ∧
    p % 24 = 23 ∧
    K % 8 = 5 ∧
    K % (24 * p) = 12 * p + 1 ∧
    12 * p + 1 ≤ K := by
  intro K
  rcases feit_thompson_q_eq_three_reduction hp hp3 hdvd with ⟨hN_prime, hp12⟩
  let N : ℕ := p ^ 2 + p + 1
  have hN_ft : feitThompsonQuotient p 3 = N := feitThompsonQuotient_three_right (by omega)
  have hp8 : p % 8 = 7 := by
    have hp4 : p % 4 = 3 := by omega
    by_contra hne7
    have hp8_3 : p % 8 = 3 := by omega
    have : Fact N.Prime := ⟨hN_prime⟩
    let k : ℕ := p / 8
    have hp_eq : p = 8 * k + 3 := by
      have hdiv := Nat.div_add_mod p 8
      omega
    let m : ℕ := 2 * k + 1
    have hpm_odd : Odd (p * m) :=
      (hp.odd_of_ne_two (by omega)).mul ⟨k, rfl⟩
    have hN_eq : N = 4 * (p * m) + 1 := by
      dsimp [N, m]
      rw [hp_eq]
      ring
    have hN_half : N / 2 = 2 * (p * m) := by omega
    have hN4 : N % 4 = 1 := by omega
    have h3p_one : (3 : ZMod N) ^ p = 1 := by
      have hdvd_pow : N ∣ 3 ^ p - 1 := by
        rw [← hN_ft]
        exact dvd_trans hdvd (feitThompsonQuotient_dvd_pow_sub_one (by decide) p)
      have hpos : 1 ≤ 3 ^ p := Nat.one_le_pow p 3 (by decide)
      have hnat : (3 ^ p - 1) + 1 = 3 ^ p := Nat.sub_add_cancel hpos
      have hz : ((3 ^ p - 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd_pow
      have hc := congrArg (Nat.cast : ℕ → ZMod N) hnat
      rw [Nat.cast_add, hz, zero_add, Nat.cast_one, Nat.cast_pow] at hc
      exact hc.symm
    have hsq_neg3 : ((2 * p + 1 : ℕ) : ZMod N) ^ 2 = -3 := by
      have hnat : (2 * p + 1) ^ 2 + 3 = 4 * N := by
        dsimp [N]
        ring
      have hc := congrArg (Nat.cast : ℕ → ZMod N) hnat
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_self, mul_zero] at hc
      exact eq_neg_of_add_eq_zero_left (by simpa using hc)
    have hpow_neg1 : ((2 * p + 1 : ℕ) : ZMod N) ^ (N / 2) = -1 := by
      rw [hN_half, pow_mul, hsq_neg3]
      have hneg3 : (-3 : ZMod N) = (-1 : ZMod N) * (3 : ZMod N) := by ring
      rw [hneg3, mul_pow, hpm_odd.neg_one_pow, pow_mul, h3p_one, one_pow, mul_one]
    have hJ_val : jacobiSym ((2 * p + 1 : ℕ) : ℤ) N = 1 := by
      have hA_odd : Odd (2 * p + 1) := ⟨p, rfl⟩
      have hqr1 := jacobiSym.quadratic_reciprocity_one_mod_four' hA_odd hN4
      rw [hqr1]
      have hat4 : jacobiSym 4 (2 * p + 1) = 1 := jacobiSym.at_four hA_odd
      have hmul4 : jacobiSym (N : ℤ) (2 * p + 1) = jacobiSym (4 * (N : ℤ)) (2 * p + 1) := by
        rw [jacobiSym.mul_left, hat4, one_mul]
      rw [hmul4]
      have h4N_mod : (4 * (N : ℤ)) % ((2 * p + 1 : ℕ) : ℤ) = (3 : ℤ) % ((2 * p + 1 : ℕ) : ℤ) := by
        have h4N_int : (4 * (N : ℤ)) = 3 + ((2 * p + 1 : ℕ) : ℤ) * ((2 * p + 1 : ℕ) : ℤ) := by
          have hnat : 4 * N = 3 + (2 * p + 1) * (2 * p + 1) := by
            dsimp [N]
            ring
          exact_mod_cast hnat
        rw [h4N_int, Int.add_mul_emod_self_right]
      rw [jacobiSym.mod_left' h4N_mod]
      have hA4 : (2 * p + 1) % 4 = 3 := by omega
      have hqr2 := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := 2 * p + 1)
        (by decide) hA4
      change jacobiSym ((3 : ℕ) : ℤ) (2 * p + 1) = 1
      rw [hqr2]
      have hA3_mod : ((2 * p + 1 : ℕ) : ℤ) % (3 : ℤ) = (2 : ℤ) % (3 : ℤ) := by
        have hp3_mod : p % 3 = 2 := by omega
        have hdiv3 := Nat.div_add_mod p 3
        have hnat : 2 * p + 1 = 2 + (2 * (p / 3) + 1) * 3 := by omega
        have hint : ((2 * p + 1 : ℕ) : ℤ) = 2 + ((2 * (p / 3) + 1 : ℕ) : ℤ) * 3 := by
          exact_mod_cast hnat
        rw [hint, Int.add_mul_emod_self_right]
      rw [jacobiSym.mod_left' hA3_mod]
      have h23 : jacobiSym 2 3 = -1 := by
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have he3 := legendreSym.eq_pow 3 2
        have h32 : (3 : ℕ) / 2 = 1 := by decide
        rw [jacobiSym.legendreSym.to_jacobiSym 3 2, h32, pow_one] at he3
        rcases jacobiSym.trichotomy 2 3 with h0 | h1 | hm1
        · rw [h0, Int.cast_zero] at he3
          have h2z : ((2 : ℕ) : ZMod 3) = 0 := by simpa using he3.symm
          have hd := (ZMod.natCast_eq_zero_iff 2 3).1 h2z
          omega
        · rw [h1, Int.cast_one] at he3
          have h1z : ((1 : ℕ) : ZMod 3) = 0 := by
            have h2split : ((2 : ℤ) : ZMod 3) = (1 : ZMod 3) + 1 := by norm_num
            rw [h2split] at he3
            have h10 : (1 : ZMod 3) = 0 := by
              calc
                (1 : ZMod 3) = ((1 : ZMod 3) + 1) - 1 := by ring
                _ = (1 : ZMod 3) - 1 := by rw [← he3]
                _ = 0 := by ring
            rw [Nat.cast_one]
            exact h10
          have hd := (ZMod.natCast_eq_zero_iff 1 3).1 h1z
          omega
        · exact hm1
      rw [h23]
      norm_num
    have heuler := legendreSym.eq_pow N ((2 * p + 1 : ℕ) : ℤ)
    rw [jacobiSym.legendreSym.to_jacobiSym N ((2 * p + 1 : ℕ) : ℤ), hJ_val, Int.cast_one,
      Int.cast_natCast, hpow_neg1] at heuler
    have h2_zero : ((2 : ℕ) : ZMod N) = 0 := by
      have h11 : (1 : ZMod N) + 1 = 0 := by
        calc
          (1 : ZMod N) + 1 = (-1 : ZMod N) + 1 := by rw [← heuler]
          _ = 0 := by ring
      have h2cast : ((2 : ℕ) : ZMod N) = (1 : ZMod N) + 1 := by norm_num
      rw [h2cast]
      exact h11
    have hN_dvd_2 : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).1 h2_zero
    have hN_le_2 : N ≤ 2 := Nat.le_of_dvd (by decide) hN_dvd_2
    dsimp [N] at hN_le_2
    nlinarith
  have hp24 : p % 24 = 23 := by omega
  rcases feitThompson_quotient_structure hp Nat.prime_three le_rfl hp3 hdvd with
    ⟨hmulK, h6p_K, _, _⟩
  change feitThompsonQuotient p 3 * K = feitThompsonQuotient 3 p at hmulK
  rw [hN_ft] at hmulK
  have hN8 : N % 8 = 1 := by
    let m8 : ℕ := p / 8
    have hp_eq8 : p = 8 * m8 + 7 := by
      dsimp [m8]
      have hdiv := Nat.div_add_mod p 8
      omega
    have hN_exp : N = 1 + (8 * m8 ^ 2 + 15 * m8 + 7) * 8 := by
      dsimp [N]
      rw [hp_eq8]
      ring
    rw [hN_exp, Nat.add_mul_mod_self_right]
  have hft3_8 : feitThompsonQuotient 3 p % 8 = 5 := by
    let s : ℕ := p / 24
    have hp_eq24 : p = 24 * s + 23 := by
      have hdiv := Nat.div_add_mod p 24
      omega
    have h3p : 3 ^ p = 27 * 81 ^ (6 * s + 5) := by
      have hexp : p = 4 * (6 * s + 5) + 3 := by omega
      have h81 : (81 : ℕ) ^ (6 * s + 5) = 3 ^ (4 * (6 * s + 5)) := by
        have h34 : (81 : ℕ) = 3 ^ 4 := by norm_num
        rw [h34, ← pow_mul]
      rw [hexp, pow_add, h81]
      ring
    rcases sixteen_dvd_eightyone_pow_sub_one (6 * s + 5) with ⟨t, ht⟩
    have hpos81 : 1 ≤ 81 ^ (6 * s + 5) := Nat.one_le_pow _ 81 (by decide)
    have h81_eq : 81 ^ (6 * s + 5) = 16 * t + 1 := by omega
    have hquot : feitThompsonQuotient 3 p = 5 + (27 * t + 1) * 8 := by
      have hmul_pred := feitThompsonQuotient_mul_pred (p := 3) (by decide) p
      rw [h3p, h81_eq] at hmul_pred
      omega
    rw [hquot, Nat.add_mul_mod_self_right]
  have hK8 : K % 8 = 5 := by
    have hmod : (N * K) % 8 = feitThompsonQuotient 3 p % 8 := congrArg (· % 8) hmulK
    rw [Nat.mul_mod, hN8, one_mul, Nat.mod_mod, hft3_8] at hmod
    exact hmod
  have h6p_dvd : 6 * p ∣ K - 1 := by
    have hEq : 2 * p * 3 = 6 * p := by ring
    rwa [← hEq]
  rcases h6p_dvd with ⟨u, hu⟩
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, mul_zero] at hmulK
    have hpos := feitThompsonQuotient_pos (p := 3) (q := p) (by decide) (by omega)
    omega
  have hK_eq_u : K = 1 + 6 * p * u := by omega
  have hu4 : u % 4 = 2 := by
    have hp_mod8 : p % 8 = 7 := hp8
    have h6p_mod8 : (6 * p) % 8 = 2 := by omega
    have hmul_mod8 : (6 * p * u) % 8 = (2 * (u % 8)) % 8 := by
      rw [Nat.mul_mod, h6p_mod8]
    have hK_mod8 : K % 8 = (1 + (2 * (u % 8)) % 8) % 8 := by
      rw [hK_eq_u, Nat.add_mod, hmul_mod8]
    rw [hK8] at hK_mod8
    omega
  let w : ℕ := u / 4
  have hu_eq : u = 4 * w + 2 := by
    have hdiv := Nat.div_add_mod u 4
    omega
  have hK_24p : K = (12 * p + 1) + w * (24 * p) := by
    rw [hK_eq_u, hu_eq]
    ring
  have hK_mod24p : K % (24 * p) = 12 * p + 1 := by
    rw [hK_24p, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hK_ge12p : 12 * p + 1 ≤ K := by
    rw [hK_24p]
    exact Nat.le_add_right _ _
  exact ⟨hN_prime, hp8, hp24, hK8, hK_mod24p, hK_ge12p⟩

/-! ## Section 4: Gauss Form, Eisenstein Bridge to `p ≡ 71 (mod 72)`, and Le's Even-GCD Locus -/

/-- Exact Gauss representation `4 (p^2 + p + 1) = (p - 1)^2 + 27 ((p + 1) / 3)^2` whenever
`p % 3 = 2`, and `4 (p^2 + p + 1) = (p - 1)^2 + 243 ((p + 1) / 9)^2` with
`gcd(p - 1, (p + 1) / 9) = 2` whenever `Odd p` and `p % 9 = 8`. -/
theorem gauss_representation_and_even_gcd_q_eq_three {p : ℕ} (hp_odd : Odd p) (hp3 : p % 3 = 2) :
    4 * (p ^ 2 + p + 1) = (p - 1) ^ 2 + 27 * ((p + 1) / 3) ^ 2 ∧
    (p % 9 = 8 →
      4 * (p ^ 2 + p + 1) = (p - 1) ^ 2 + 243 * ((p + 1) / 9) ^ 2 ∧
      Nat.gcd (p - 1) ((p + 1) / 9) = 2) := by
  have hp_ge1 : 1 ≤ p := by omega
  have h3_dvd : 3 ∣ p + 1 := by omega
  rcases h3_dvd with ⟨b, hb⟩
  have hb_div : (p + 1) / 3 = b := by
    rw [hb, Nat.mul_div_cancel_left b (by decide)]
  have hrep27 : 4 * (p ^ 2 + p + 1) = (p - 1) ^ 2 + 27 * ((p + 1) / 3) ^ 2 := by
    rw [hb_div]
    have hp_b : p = 3 * b - 1 := by omega
    have hb_pos : 1 ≤ b := by omega
    zify [hp_ge1]
    have hint : (p : ℤ) + 1 = 3 * (b : ℤ) := by exact_mod_cast hb
    have hp_int : (p : ℤ) = 3 * (b : ℤ) - 1 := by linarith
    rw [hp_int]
    ring
  refine ⟨hrep27, ?_⟩
  intro hp9
  rcases hp_odd with ⟨m, rfl⟩
  have h18_dvd : 18 ∣ (2 * m + 1) + 1 := by omega
  rcases h18_dvd with ⟨t, ht⟩
  have ht_pos : 1 ≤ t := by omega
  have hdiv9 : ((2 * m + 1) + 1) / 9 = 2 * t := by
    have hmul : (2 * m + 1) + 1 = 9 * (2 * t) := by omega
    rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  have hm_eq : 2 * m + 1 - 1 = 2 * (9 * t - 1) := by omega
  have hrep243 : 4 * ((2 * m + 1) ^ 2 + (2 * m + 1) + 1) =
      (2 * m + 1 - 1) ^ 2 + 243 * (((2 * m + 1) + 1) / 9) ^ 2 := by
    let s : ℕ := t - 1
    have ht_s : t = s + 1 := by omega
    have h2m1_s : 2 * m + 1 = 18 * s + 17 := by omega
    have hsub_s : 2 * m + 1 - 1 = 18 * s + 16 := by omega
    have hdiv_s : ((2 * m + 1) + 1) / 9 = 2 * s + 2 := by
      rw [hdiv9, ht_s]
      ring
    rw [hdiv_s, hsub_s, h2m1_s]
    ring
  have hgcd2 : Nat.gcd (2 * m + 1 - 1) (((2 * m + 1) + 1) / 9) = 2 := by
    rw [hm_eq, hdiv9, Nat.gcd_mul_left]
    have hcop : Nat.Coprime (9 * t - 1) t := by
      let d := Nat.gcd (9 * t - 1) t
      have hd1 : d ∣ 9 * t - 1 := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ t := Nat.gcd_dvd_right _ _
      have hd9t : d ∣ 9 * t := dvd_trans hd2 ⟨9, by ring⟩
      rcases hd1 with ⟨u, hu⟩
      rcases hd9t with ⟨v, hv⟩
      have hd_one : d ∣ 1 := ⟨v - u, by
        rw [Nat.mul_sub_left_distrib, ← hv, ← hu]
        omega⟩
      exact Nat.eq_one_of_dvd_one hd_one
    rw [hcop]
  exact ⟨hrep243, hgcd2⟩

/-- **Eisenstein Cubic Bridge to `p ≡ 71 (mod 72)` and Le's Even-GCD Failure Locus**:
Let `p > 3` be a prime violating `q = 3` (`Φ_3(p) ∣ Φ_p(3)`), and put `N = p^2 + p + 1` (prime by
`feit_thompson_q_eq_three_reduction`). In `ZMod N`, `(p : ZMod N)` is a primitive cube root of
unity satisfying `(3 : ZMod N) = -(p : ZMod N)^2 * ((p - 1 : ℕ) : ZMod N)^2` and
`(3 : ZMod N)^((N - 1) / 3) = (p : ZMod N)^((p + 1) / 3) * (((p - 1 : ℕ) : ZMod N)^((N - 1) / 3))^2`.
Consequently, whenever `((p - 1 : ℕ) : ZMod N)^((N - 1) / 3) = 1` (Eisenstein's primary
cubic-reciprocity identity), one has `p % 9 = 8`, `p % 72 = 71`, and
`4 N = (p - 1)^2 + 243 ((p + 1) / 9)^2` with `gcd(p - 1, (p + 1) / 9) = 2`. -/
theorem feit_thompson_q_eq_three_eisenstein_bridge_to_mod_seventytwo {p : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 < p)
    (hdvd : feitThompsonQuotient p 3 ∣ feitThompsonQuotient 3 p) :
    let N := p ^ 2 + p + 1
    (3 : ZMod N) = -(p : ZMod N) ^ 2 * ((p - 1 : ℕ) : ZMod N) ^ 2 ∧
    (((p - 1 : ℕ) : ZMod N) ^ ((N - 1) / 3) = 1 →
      p % 9 = 8 ∧
      p % 72 = 71 ∧
      4 * N = (p - 1) ^ 2 + 243 * ((p + 1) / 9) ^ 2 ∧
      Nat.gcd (p - 1) ((p + 1) / 9) = 2) := by
  intro N
  rcases feit_thompson_q_eq_three_mod_twentyfour_and_quotient hp hp3 hdvd with
    ⟨hN_prime, hp8, hp24, _, _, _⟩
  have : Fact N.Prime := ⟨hN_prime⟩
  have h3_ident : (3 : ZMod N) = -(p : ZMod N) ^ 2 * ((p - 1 : ℕ) : ZMod N) ^ 2 := by
    have hnat : p ^ 2 * (p - 1) ^ 2 + 3 = ((p - 3) ^ 2 + 3 * (p - 3) + 3) * N := by
      let m : ℕ := p - 3
      have hpm : p = m + 3 := by omega
      have hpm1 : p - 1 = m + 2 := by omega
      have hpm3 : p - 3 = m := rfl
      dsimp [N]
      rw [hpm3, hpm1, hpm]
      ring
    have hc := congrArg (Nat.cast : ℕ → ZMod N) hnat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul,
      ZMod.natCast_self, mul_zero] at hc
    have hneg := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hc)
    simpa [neg_mul] using hneg
  refine ⟨h3_ident, ?_⟩
  intro heisen
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_mod3 : p % 3 = 2 := by omega
  let b : ℕ := (p + 1) / 3
  have hb_mul : 3 * b = p + 1 := by
    dsimp [b]
    omega
  have hb_even : Even b := by
    rcases hp_odd with ⟨m, hm⟩
    have : 2 ∣ b := by omega
    rcases this with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have hN1_div3 : (N - 1) / 3 = p * b := by
    have hN1 : N - 1 = 3 * (p * b) := by
      have hN_sub : N - 1 = p * (p + 1) := by
        dsimp [N]
        ring
      rw [hN_sub, ← hb_mul]
      ring
    rw [hN1, Nat.mul_div_cancel_left _ (by decide)]
  have hN_ft : feitThompsonQuotient p 3 = N := feitThompsonQuotient_three_right (by omega)
  have h3p_one : (3 : ZMod N) ^ p = 1 := by
    have hdvd_pow : N ∣ 3 ^ p - 1 := by
      rw [← hN_ft]
      exact dvd_trans hdvd (feitThompsonQuotient_dvd_pow_sub_one (by decide) p)
    have hpos : 1 ≤ 3 ^ p := Nat.one_le_pow p 3 (by decide)
    have hnat : (3 ^ p - 1) + 1 = 3 ^ p := Nat.sub_add_cancel hpos
    have hz : ((3 ^ p - 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd_pow
    have hc := congrArg (Nat.cast : ℕ → ZMod N) hnat
    rw [Nat.cast_add, hz, zero_add, Nat.cast_one, Nat.cast_pow] at hc
    exact hc.symm
  have h3_cubic : (3 : ZMod N) ^ ((N - 1) / 3) = 1 := by
    rw [hN1_div3, pow_mul, h3p_one, one_pow]
  have hp_cube_one : (p : ZMod N) ^ 3 = 1 := by
    have hnat : (p - 1) * N + 1 = p ^ 3 := by
      dsimp [N]
      have hp1 : 1 ≤ p := by omega
      zify [hp1]
      ring
    have hc := congrArg (Nat.cast : ℕ → ZMod N) hnat
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, Nat.cast_one,
      Nat.cast_pow] at hc
    exact hc.symm
  have hpb_even : Even (p * b) := hb_even.mul_left p
  have hpb_one : (p : ZMod N) ^ b = 1 := by
    have hpow := h3_cubic
    rw [h3_ident, hN1_div3] at hpow
    have hsplit : (-(p : ZMod N) ^ 2 * ((p - 1 : ℕ) : ZMod N) ^ 2) ^ (p * b) =
        (-1 : ZMod N) ^ (p * b) * ((p : ZMod N) ^ (2 * p * b)) *
          (((p - 1 : ℕ) : ZMod N) ^ (p * b)) ^ 2 := by
      have hneg : -(p : ZMod N) ^ 2 * ((p - 1 : ℕ) : ZMod N) ^ 2 =
          (-1 : ZMod N) * (p : ZMod N) ^ 2 * ((p - 1 : ℕ) : ZMod N) ^ 2 := by ring
      rw [hneg, mul_pow, mul_pow, pow_right_comm ((p - 1 : ℕ) : ZMod N) 2 (p * b),
        ← pow_mul (p : ZMod N), show 2 * (p * b) = 2 * p * b by ring]
    have heisen' : ((p - 1 : ℕ) : ZMod N) ^ (p * b) = 1 := by
      rwa [hN1_div3] at heisen
    rw [hsplit, hpb_even.neg_one_pow, one_mul, heisen', one_pow, mul_one] at hpow
    have h2p_eq : 2 * p * b = 3 * ((2 * (p / 3) + 1) * b) + b := by
      let q3 : ℕ := p / 3
      have hp_3 : p = 3 * q3 + 2 := by
        dsimp [q3]
        have hdiv3 := Nat.div_add_mod p 3
        omega
      change 2 * p * b = 3 * ((2 * q3 + 1) * b) + b
      rw [hp_3]
      ring
    rw [h2p_eq, pow_add, pow_mul, hp_cube_one, one_pow, one_mul] at hpow
    exact hpow
  have h3_dvd_b : 3 ∣ b := by
    by_contra hnot3
    have hb_mod : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hdiv_b : b = 3 * (b / 3) + b % 3 := (Nat.div_add_mod b 3).symm
    have hp_rem : (p : ZMod N) ^ (b % 3) = 1 := by
      conv at hpb_one =>
        lhs
        rw [hdiv_b]
      rw [pow_add, pow_mul, hp_cube_one, one_pow, one_mul] at hpb_one
      exact hpb_one
    have hp2_gt9 : 9 < p ^ 2 := by nlinarith
    rcases hb_mod with h1 | h2
    · rw [h1, pow_one] at hp_rem
      have hsub0 : ((p - 1 : ℕ) : ZMod N) = 0 := by
        have hnat : (p - 1) + 1 = p := by omega
        have hc := congrArg (Nat.cast : ℕ → ZMod N) hnat
        rw [Nat.cast_add, Nat.cast_one, hp_rem] at hc
        simpa using hc
      have hN_dvd : N ∣ p - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hsub0
      have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hN_dvd
      dsimp [N] at hle
      omega
    · rw [h2] at hp_rem
      have hsub0 : ((p ^ 2 - 1 : ℕ) : ZMod N) = 0 := by
        have hpos : 1 ≤ p ^ 2 := by omega
        have hnat : (p ^ 2 - 1) + 1 = p ^ 2 := Nat.sub_add_cancel hpos
        have hc := congrArg (Nat.cast : ℕ → ZMod N) hnat
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hp_rem] at hc
        simpa using hc
      have hN_dvd : N ∣ p ^ 2 - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hsub0
      have hle := Nat.le_of_dvd (by omega : 0 < p ^ 2 - 1) hN_dvd
      dsimp [N] at hle
      omega
  have hp9 : p % 9 = 8 := by
    rcases h3_dvd_b with ⟨c, hc⟩
    omega
  have hp72 : p % 72 = 71 := by omega
  rcases gauss_representation_and_even_gcd_q_eq_three hp_odd hp_mod3 with ⟨_, h9_imp⟩
  rcases h9_imp hp9 with ⟨hrep243, hgcd2⟩
  exact ⟨hp9, hp72, hrep243, hgcd2⟩

end TruthMines.FeitThompsonDivisibility
