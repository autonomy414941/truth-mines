import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import TruthMines.FeitThompsonDivisibility.SizeAndSmallPrimeReductions

/-!
# Cyclotomic Order Laws, Motose's Reciprocity Exclusion, and Literature Obstructions for Feit–Thompson

Building on the one-quadrant reduction (`3 ≤ q < p`) in `SizeAndSmallPrimeReductions.lean`, this
module establishes the deep multiplicative, quadratic-reciprocity, and `q = 3` structural
reductions of the Feit–Thompson Conjecture together with machine-checked refutations of two major
over-strong claims in the literature:

1. **Cyclotomic `2 p q` prime-divisor law (`two_mul_mul_dvd_pred_prime_of_feitThompson_dvd`)**:
   Whenever `3 ≤ q < p` are primes with `Φ_q(p) ∣ Φ_p(q)`:
   - `p % q ≠ 1` (`mod_ne_one_of_feitThompson_dvd`, unconditionally settling `p ≡ 1 (mod q)`);
   - every prime divisor `ℓ` of `Φ_q(p)` satisfies `2 p q ∣ (ℓ - 1)` (`ℓ ≡ 1 (mod 2 p q)`), and
     `2 p q ∣ (Φ_q(p) - 1)`.

2. **Motose's Quadratic-Reciprocity Exclusion (`not_feitThompson_dvd_of_mod_four`)**:
   Using Mathlib's Jacobi symbol `jacobiSym` and Quadratic Reciprocity, proves unconditionally that
   no pair of primes `3 ≤ q < p` with `q ≡ 3 (mod 4)` and `p ≡ 1 (mod 4)` can satisfy
   `Φ_q(p) ∣ Φ_p(q)` (in particular settling all twin-prime pairs `(q, q + 2)` with `q ≡ 3 (mod 4)`).

3. **Primality and `p ≡ 11 (mod 12)` narrowing for `q = 3` (`feit_thompson_q_eq_three_reduction`)**:
   If `q = 3 < p` satisfies `Φ_3(p) = p^2 + p + 1 ∣ (3^p - 1) / 2`, then `p^2 + p + 1` must itself
   be prime and `p % 12 = 11`.

4. **Machine-checked literature obstructions**:
   - **Stephens's counterexample `(p, q) = (17, 3313)` (`stephens_1971_strong_coprimality_obstruction`)**:
     proves in pure-kernel Lean 4 (`ZMod 112643`, zero `native_decide`) that `17`, `3313`, and
     `2 · 17 · 3313 + 1 = 112643` are prime and `112643 ∣ gcd(Φ_{3313}(17), Φ_{17}(3313))`,
     refuting the Strong Feit–Thompson Coprimality Conjecture (`gcd(Φ_q(p), Φ_p(q)) = 1`, Stephens
     1971, *Math. Comp.* **25**, 625) and obstructing all resultant / local-coprimality approaches.
   - **Refutation of Le's 2012 cubic-residue coprime-representation lemma
     (`le_2012_cubic_residue_coprime_lemma_obstruction`)**:
     at prime `ℓ = 307 ≡ 1 (mod 3)`, `3` is a cubic residue (`192^3 ≡ 3 (mod 307)`) and
     `4 · 307 = 16^2 + 243 · 2^2`, yet no coprime integers `(a, b)` satisfy `a^2 + 243 b^2 = 4 · 307`,
     refuting the cubic-residue lemma underlying Mao-Hua Le's claimed `q = 3` proof (*Pure Appl.
     Math. Q.* **8** (2012), 689–691).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.FeitThompsonDivisibility

/-! ## Section 1: Cyclotomic Order Laws and `2 p q ∣ (ℓ - 1)` -/

/-- For `q ≥ 2` and `m ≥ 1`, `Φ_m(q) = ∑_{j = 0}^{m - 1} q^j ≡ 1 (mod q)`. -/
theorem feitThompsonQuotient_mod_base_eq_one {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    feitThompsonQuotient q m % q = 1 := by
  rw [feitThompsonQuotient_eq_geom_sum hq m]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ' _ k]
  simp only [pow_zero]
  have hdvd : q ∣ ∑ i ∈ Finset.range k, q ^ (i + 1) := by
    refine Finset.dvd_sum fun i _ => ?_
    exact ⟨q ^ i, by rw [pow_succ']⟩
  rcases hdvd with ⟨t, ht⟩
  rw [ht, add_comm]
  have h1 : (1 + q * t) % q = (1 + t * q) % q := by
    rw [Nat.mul_comm]
  rw [h1, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem not_base_dvd_feitThompsonQuotient {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ¬ (q ∣ feitThompsonQuotient q m) := by
  intro hdvd
  have h0 : feitThompsonQuotient q m % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h1 := feitThompsonQuotient_mod_base_eq_one hq hm
  omega

/-- Unconditional settlement of `p ≡ 1 (mod q)` (Motose): if `p % q = 1` for `q ≥ 2` and `p ≥ 2`,
then `q ∣ Φ_q(p)` while `q ∤ Φ_p(q)`, so `Φ_q(p) ∤ Φ_p(q)`. -/
theorem mod_ne_one_of_feitThompson_dvd {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hdvd : feitThompsonQuotient p q ∣ feitThompsonQuotient q p) :
    p % q ≠ 1 := by
  intro hmod1
  have hp_zmod : (p : ZMod q) = 1 := by
    conv_lhs => rw [← Nat.div_add_mod p q]
    rw [hmod1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  have hquot_zmod : (feitThompsonQuotient p q : ZMod q) = 0 := by
    rw [feitThompsonQuotient_eq_geom_sum hp q, Nat.cast_sum]
    have hones :
        ∑ j ∈ Finset.range q, ((p ^ j : ℕ) : ZMod q) = ∑ _j ∈ Finset.range q, (1 : ZMod q) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_pow, hp_zmod, one_pow]
    rw [hones, Finset.sum_const, Finset.card_range, nsmul_one, ZMod.natCast_self]
  have hq_dvd_left : q ∣ feitThompsonQuotient p q :=
    (ZMod.natCast_eq_zero_iff _ _).1 hquot_zmod
  exact not_base_dvd_feitThompsonQuotient hq (by omega) (dvd_trans hq_dvd_left hdvd)

/-- For prime `p` and `2 ≤ q < p`, `p` never divides `Φ_p(q) = (q^p - 1) / (q - 1)`. -/
theorem not_exp_prime_dvd_feitThompsonQuotient {p q : ℕ} (hp : Nat.Prime p)
    (hq : 2 ≤ q) (hqp : q < p) :
    ¬ (p ∣ feitThompsonQuotient q p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hdvd_pow : p ∣ q ^ p - 1 :=
    dvd_trans hdvd (feitThompsonQuotient_dvd_pow_sub_one hq p)
  have hqp_pos : 1 ≤ q ^ p := Nat.one_le_pow p q (by omega)
  have heq_nat : (q ^ p - 1) + 1 = q ^ p := Nat.sub_add_cancel hqp_pos
  have hz : ((q ^ p - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd_pow
  have hcast := congrArg (Nat.cast : ℕ → ZMod p) heq_nat
  rw [Nat.cast_add, hz, zero_add, Nat.cast_one, Nat.cast_pow, ZMod.pow_card] at hcast
  have hq1_nat : 1 + (q - 1) = q := by omega
  have hcast2 := congrArg (Nat.cast : ℕ → ZMod p) hq1_nat
  rw [Nat.cast_add, Nat.cast_one, ← hcast] at hcast2
  have hsub0 : ((q - 1 : ℕ) : ZMod p) = 0 := by
    simpa using hcast2
  have hp_dvd_q1 : p ∣ q - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hsub0
  have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hp_dvd_q1
  omega

/-- Cyclotomic prime-divisor dichotomy: for `p ≥ 2`, prime `q`, and prime `ℓ ∣ Φ_q(p)`,
either `ℓ = q` or `q ∣ (ℓ - 1)`. -/
theorem prime_dvd_feitThompsonQuotient_dichotomy {p q ℓ : ℕ} (hp : 2 ≤ p)
    (hq : Nat.Prime q) (hℓ : Nat.Prime ℓ) (hdvd : ℓ ∣ feitThompsonQuotient p q) :
    ℓ = q ∨ q ∣ ℓ - 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hdvd_pow : ℓ ∣ p ^ q - 1 :=
    dvd_trans hdvd (feitThompsonQuotient_dvd_pow_sub_one hp q)
  have hpq_pos : 1 ≤ p ^ q := Nat.one_le_pow q p (by omega)
  have heq_nat : (p ^ q - 1) + 1 = p ^ q := Nat.sub_add_cancel hpq_pos
  have hz : ((p ^ q - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd_pow
  have hpow1 : (p : ZMod ℓ) ^ q = 1 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod ℓ) heq_nat
    rw [Nat.cast_add, hz, zero_add, Nat.cast_one, Nat.cast_pow] at hc
    exact hc.symm
  by_cases hp1 : (p : ZMod ℓ) = 1
  · left
    have hsum0 : (feitThompsonQuotient p q : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [feitThompsonQuotient_eq_geom_sum hp q, Nat.cast_sum] at hsum0
    have hones :
        ∑ j ∈ Finset.range q, ((p ^ j : ℕ) : ZMod ℓ) = ∑ _j ∈ Finset.range q, (1 : ZMod ℓ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_pow, hp1, one_pow]
    rw [hones, Finset.sum_const, Finset.card_range, nsmul_one] at hsum0
    have hℓ_dvd_q : ℓ ∣ q := (ZMod.natCast_eq_zero_iff _ _).1 hsum0
    rcases (Nat.dvd_prime hq).1 hℓ_dvd_q with h1 | hEq
    · exact absurd h1 hℓ.ne_one
    · exact hEq
  · right
    have hp0 : (p : ZMod ℓ) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne_zero] at hpow1
      exact zero_ne_one hpow1
    have hd_q : orderOf (p : ZMod ℓ) ∣ q := orderOf_dvd_of_pow_eq_one hpow1
    rcases (Nat.dvd_prime hq).1 hd_q with hd1 | hdq
    · exfalso
      exact hp1 (orderOf_eq_one_iff.1 hd1)
    · rw [← hdq]
      exact ZMod.orderOf_dvd_card_sub_one hp0

/-- **Joint `2 p q` Cyclotomic Prime-Divisor Congruence**:
If `3 ≤ q < p` are primes with `Φ_q(p) ∣ Φ_p(q)`, then every prime divisor `ℓ` of `Φ_q(p)`
satisfies `2 p q ∣ (ℓ - 1)`. -/
theorem two_mul_mul_dvd_pred_prime_of_feitThompson_dvd {p q ℓ : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqp : q < p)
    (hdvd : feitThompsonQuotient p q ∣ feitThompsonQuotient q p)
    (hℓ : Nat.Prime ℓ) (hℓ_dvd : ℓ ∣ feitThompsonQuotient p q) :
    2 * p * q ∣ ℓ - 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hM_odd : Odd (feitThompsonQuotient p q) :=
    odd_feitThompsonQuotient (by omega) hp_odd hq_odd
  have hℓ_ne2 : ℓ ≠ 2 := by
    intro h2
    subst h2
    rcases hM_odd with ⟨k, hk⟩
    rcases hℓ_dvd with ⟨u, hu⟩
    omega
  have h2_dvd : 2 ∣ ℓ - 1 := by
    rcases hℓ.odd_of_ne_two hℓ_ne2 with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hq_dvd : q ∣ ℓ - 1 := by
    rcases prime_dvd_feitThompsonQuotient_dichotomy (by omega) hq hℓ hℓ_dvd with rfl | hqd
    · exfalso
      exact not_base_dvd_feitThompsonQuotient (by omega) (by omega) (dvd_trans hℓ_dvd hdvd)
    · exact hqd
  have hp_dvd : p ∣ ℓ - 1 := by
    have hℓ_right : ℓ ∣ feitThompsonQuotient q p := dvd_trans hℓ_dvd hdvd
    rcases prime_dvd_feitThompsonQuotient_dichotomy (by omega) hp hℓ hℓ_right with rfl | hpd
    · exfalso
      exact not_exp_prime_dvd_feitThompsonQuotient hp (by omega) hqp hℓ_right
    · exact hpd
  have hcop_2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h2p => by
      rcases hp_odd with ⟨k, hk⟩
      rcases h2p with ⟨u, hu⟩
      omega
  have h2p_dvd : 2 * p ∣ ℓ - 1 := hcop_2p.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  have hcop_2p_q : Nat.Coprime (2 * p) q := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h2q => by
        rcases hq_odd with ⟨k, hk⟩
        rcases h2q with ⟨u, hu⟩
        omega
    · exact (hp.coprime_iff_not_dvd).2 fun hpq => by
        have := Nat.le_of_dvd (by omega) hpq
        omega
  exact hcop_2p_q.mul_dvd_of_dvd_of_dvd h2p_dvd hq_dvd

private theorem dvd_pred_of_all_prime_divisors_dvd_pred {d : ℕ} :
    ∀ m : ℕ, 1 ≤ m → (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ m → d ∣ ℓ - 1) → d ∣ m - 1 := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro n ih hn hprimes
  by_cases hn1 : n = 1
  · subst hn1
    simp
  · let ℓ : ℕ := Nat.minFac n
    have hℓ : Nat.Prime ℓ := Nat.minFac_prime hn1
    have hℓ_dvd : ℓ ∣ n := Nat.minFac_dvd n
    rcases hℓ_dvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_lt : k < n := by
      have hℓ2 : 2 ≤ ℓ := hℓ.two_le
      calc
        k = 1 * k := (one_mul k).symm
        _ < ℓ * k := (Nat.mul_lt_mul_right (by omega)).2 (by omega)
        _ = n := hk.symm
    have hd_ℓ : d ∣ ℓ - 1 := hprimes ℓ hℓ ⟨k, hk⟩
    have hd_k : d ∣ k - 1 :=
      ih k hk_lt hk_pos (fun r hr hrk => hprimes r hr (dvd_trans hrk ⟨ℓ, by rw [hk, mul_comm]⟩))
    rcases hd_ℓ with ⟨u, hu⟩
    rcases hd_k with ⟨v, hv⟩
    have hℓ_eq : ℓ = d * u + 1 := by
      have := hℓ.pos
      omega
    have hk_eq : k = d * v + 1 := by omega
    refine ⟨d * u * v + u + v, ?_⟩
    have hn_eq : n = d * (d * u * v + u + v) + 1 := by
      rw [hk, hℓ_eq, hk_eq]
      ring
    omega

/-- Whenever `3 ≤ q < p` are primes with `Φ_q(p) ∣ Φ_p(q)`, `2 p q ∣ (Φ_q(p) - 1)`. -/
theorem two_mul_mul_dvd_feitThompsonQuotient_sub_one {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqp : q < p)
    (hdvd : feitThompsonQuotient p q ∣ feitThompsonQuotient q p) :
    2 * p * q ∣ feitThompsonQuotient p q - 1 :=
  dvd_pred_of_all_prime_divisors_dvd_pred (feitThompsonQuotient p q)
    (feitThompsonQuotient_pos (by omega) (by omega))
    (fun _ hℓ hℓ_dvd =>
      two_mul_mul_dvd_pred_prime_of_feitThompson_dvd hp hq hq3 hqp hdvd hℓ hℓ_dvd)

/-! ## Section 2: Motose's Quadratic-Reciprocity Exclusion and `q = 3` Primality/Mod-12 Narrowing -/

/-- **Motose's Quadratic-Reciprocity Exclusion (`q ≡ 3 (mod 4)`, `p ≡ 1 (mod 4)`)**:
No pair of primes `3 ≤ q < p` with `q % 4 = 3` and `p % 4 = 1` can satisfy `Φ_q(p) ∣ Φ_p(q)`. -/
theorem not_feitThompson_dvd_of_mod_four {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqp : q < p)
    (hq4 : q % 4 = 3) (hp4 : p % 4 = 1) :
    ¬ (feitThompsonQuotient p q ∣ feitThompsonQuotient q p) := by
  intro hdvd
  let M : ℕ := feitThompsonQuotient p q
  have hM_pos : 1 ≤ M := feitThompsonQuotient_pos (by omega) (by omega)
  have hM4 : M % 4 = 3 := by
    have hp_z4 : (p : ZMod 4) = 1 := by
      conv_lhs => rw [← Nat.div_add_mod p 4]
      rw [hp4, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
    have hM_z4 : (M : ZMod 4) = (q : ZMod 4) := by
      dsimp [M]
      rw [feitThompsonQuotient_eq_geom_sum (by omega) q, Nat.cast_sum]
      have hones :
          ∑ j ∈ Finset.range q, ((p ^ j : ℕ) : ZMod 4) = ∑ _j ∈ Finset.range q, (1 : ZMod 4) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.cast_pow, hp_z4, one_pow]
      rw [hones, Finset.sum_const, Finset.card_range, nsmul_one]
    have hval := congrArg ZMod.val hM_z4
    rwa [ZMod.val_natCast, ZMod.val_natCast, hq4] at hval
  have h2pq_dvd : 2 * p * q ∣ M - 1 :=
    two_mul_mul_dvd_feitThompsonQuotient_sub_one hp hq hq3 hqp hdvd
  have hq_dvd_M1 : q ∣ M - 1 := dvd_trans ⟨2 * p, by ring⟩ h2pq_dvd
  have hM_mod_q_int : (M : ℤ) % (q : ℤ) = (1 : ℤ) % (q : ℤ) := by
    rcases hq_dvd_M1 with ⟨t, ht⟩
    rw [Nat.mul_comm] at ht
    have hM_eq : (M : ℤ) = 1 + (t : ℤ) * (q : ℤ) := by
      have hnat : M = 1 + t * q := by omega
      exact_mod_cast hnat
    rw [hM_eq, Int.add_mul_emod_self_right]
  have hM_dvd_qp1 : M ∣ q ^ p - 1 :=
    dvd_trans hdvd (feitThompsonQuotient_dvd_pow_sub_one (by omega) p)
  have hqp_mod_M_int : ((q : ℤ) ^ p) % (M : ℤ) = (1 : ℤ) % (M : ℤ) := by
    rcases hM_dvd_qp1 with ⟨s, hs⟩
    rw [Nat.mul_comm] at hs
    have hqp_pos : 1 ≤ q ^ p := Nat.one_le_pow p q (by omega)
    have hnat : q ^ p = 1 + s * M := by omega
    have hint : (q : ℤ) ^ p = 1 + (s : ℤ) * (M : ℤ) := by exact_mod_cast hnat
    rw [hint, Int.add_mul_emod_self_right]
  have hJ_pow : jacobiSym (q : ℤ) M ^ p = 1 := by
    rw [← jacobiSym.pow_left (q : ℤ) p M, jacobiSym.mod_left' hqp_mod_M_int,
      jacobiSym.one_left M]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hJ_pos1 : jacobiSym (q : ℤ) M = 1 := by
    rcases jacobiSym.trichotomy (q : ℤ) M with h0 | h1 | hm1
    · rw [h0, zero_pow hp.ne_zero] at hJ_pow
      omega
    · exact h1
    · rw [hm1, hp_odd.neg_one_pow] at hJ_pow
      omega
  have hJ_neg1 : jacobiSym (q : ℤ) M = -1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hq4 hM4,
      jacobiSym.mod_left' hM_mod_q_int, jacobiSym.one_left q]
  omega

/-- Corollary for twin primes: for every twin-prime pair `(q, q + 2)` with `q % 4 = 3`,
both `Φ_q(q + 2) ∤ Φ_{q + 2}(q)` and `Φ_{q + 2}(q) ∤ Φ_q(q + 2)` hold unconditionally. -/
theorem not_feitThompson_twin_primes_three_mod_four {q : ℕ}
    (hq : Nat.Prime q) (hp : Nat.Prime (q + 2)) (hq4 : q % 4 = 3) :
    ¬ (feitThompsonQuotient (q + 2) q ∣ feitThompsonQuotient q (q + 2)) ∧
    ¬ (feitThompsonQuotient q (q + 2) ∣ feitThompsonQuotient (q + 2) q) := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  refine ⟨?_, not_feitThompson_dvd_of_three_le_lt hq3 (by omega)⟩
  exact not_feitThompson_dvd_of_mod_four hp hq hq3 (by omega) hq4 (by omega)

/-- **`q = 3` Primality and `p ≡ 11 (mod 12)` Reduction (Motose)**:
If `p > 3` is a prime violating the `q = 3` case of the Feit–Thompson conjecture
(`p^2 + p + 1 ∣ (3^p - 1) / 2`), then `p^2 + p + 1` is itself prime and `p % 12 = 11`. -/
theorem feit_thompson_q_eq_three_reduction {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p)
    (hdvd : feitThompsonQuotient p 3 ∣ feitThompsonQuotient 3 p) :
    Nat.Prime (p ^ 2 + p + 1) ∧ p % 12 = 11 := by
  have hq_prime : Nat.Prime 3 := Nat.prime_three
  have h3_eq : feitThompsonQuotient p 3 = p ^ 2 + p + 1 :=
    feitThompsonQuotient_three_right (by omega)
  have hprime_N : Nat.Prime (p ^ 2 + p + 1) := by
    let N : ℕ := p ^ 2 + p + 1
    let ℓ : ℕ := Nat.minFac N
    have hN1 : N ≠ 1 := by
      dsimp [N]
      nlinarith
    have hℓ_prime : Nat.Prime ℓ := Nat.minFac_prime hN1
    have hℓ_dvd_N : ℓ ∣ N := Nat.minFac_dvd N
    have hℓ_dvd_ft : ℓ ∣ feitThompsonQuotient p 3 := by
      rwa [h3_eq]
    have h6p_dvd : 2 * p * 3 ∣ ℓ - 1 :=
      two_mul_mul_dvd_pred_prime_of_feitThompson_dvd hp hq_prime le_rfl hp3 hdvd hℓ_prime hℓ_dvd_ft
    have hℓ_pos : 1 ≤ ℓ - 1 := by
      have := hℓ_prime.two_le
      omega
    have h6p_le : 2 * p * 3 ≤ ℓ - 1 := Nat.le_of_dvd hℓ_pos h6p_dvd
    rcases hℓ_dvd_N with ⟨k, hk⟩
    by_cases hk1 : k = 1
    · rw [hk1, mul_one] at hk
      simpa [N, hk] using hℓ_prime
    · exfalso
      have hk0 : k ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hk
        dsimp [N] at hk
        nlinarith
      let r : ℕ := Nat.minFac k
      have hr_prime : Nat.Prime r := Nat.minFac_prime hk1
      have hr_dvd_N : r ∣ N := dvd_trans (Nat.minFac_dvd k) ⟨ℓ, by rw [hk, mul_comm]⟩
      have hr_dvd_ft : r ∣ feitThompsonQuotient p 3 := by
        rwa [h3_eq]
      have h6p_r : 2 * p * 3 ∣ r - 1 :=
        two_mul_mul_dvd_pred_prime_of_feitThompson_dvd hp hq_prime le_rfl hp3 hdvd hr_prime hr_dvd_ft
      have hr_pos : 1 ≤ r - 1 := by
        have := hr_prime.two_le
        omega
      have h6p_le_r : 2 * p * 3 ≤ r - 1 := Nat.le_of_dvd hr_pos h6p_r
      have hr_le_k : r ≤ k := Nat.le_of_dvd (by omega) (Nat.minFac_dvd k)
      have hprod_le : (6 * p + 1) * (6 * p + 1) ≤ N := by
        calc
          (6 * p + 1) * (6 * p + 1) ≤ ℓ * r :=
            Nat.mul_le_mul (by omega) (by omega)
          _ ≤ ℓ * k := Nat.mul_le_mul_left ℓ hr_le_k
          _ = N := hk.symm
      dsimp [N] at hprod_le
      nlinarith
  have hp_not_1_mod3 : p % 3 ≠ 1 :=
    mod_ne_one_of_feitThompson_dvd (by omega) (by decide) hdvd
  have hp_not_0_mod3 : p % 3 ≠ 0 := by
    intro h0
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).1 h3p with h1 | h3
    · omega
    · omega
  have hp_not_1_mod4 : p % 4 ≠ 1 := by
    intro hp4
    exact not_feitThompson_dvd_of_mod_four hp hq_prime le_rfl hp3 (by decide) hp4 hdvd
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨m, hm⟩
  exact ⟨hprime_N, by omega⟩

/-! ## Section 3: Machine-Checked Obstructions to Strong Coprimality and Le's Cubic Lemma -/

/-- Pure-kernel `ZMod ℓ` divisibility criterion for `Φ_q(p)` avoiding large integer expansion. -/
theorem dvd_feitThompsonQuotient_of_zmod_pow_eq_one {p q ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hp : 2 ≤ p)
    (hpred : ((p - 1 : ℕ) : ZMod ℓ) ≠ 0)
    (hpow : (p : ZMod ℓ) ^ q = 1) :
    ℓ ∣ feitThompsonQuotient p q := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hmul_nat : feitThompsonQuotient p q * (p - 1) + 1 = p ^ q := by
    rw [feitThompsonQuotient_mul_pred hp q]
    exact Nat.sub_add_cancel (Nat.one_le_pow q p (by omega))
  have hc := congrArg (Nat.cast : ℕ → ZMod ℓ) hmul_nat
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, hpow] at hc
  have hprod0 : (feitThompsonQuotient p q : ZMod ℓ) * ((p - 1 : ℕ) : ZMod ℓ) = 0 := by
    simpa using hc
  rcases mul_eq_zero.1 hprod0 with hq0 | hp0
  · exact (ZMod.natCast_eq_zero_iff _ _).1 hq0
  · exact absurd hp0 hpred

private theorem zmod_natCast_eq_of_mod_eq {N a b : ℕ} (h : a % N = b % N) :
    (a : ZMod N) = (b : ZMod N) := by
  conv_lhs => rw [← Nat.div_add_mod a N]
  conv_rhs => rw [← Nat.div_add_mod b N]
  simp only [h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

/-- **Stephens's Counterexample `(p, q) = (17, 3313)` (`Math. Comp.` 25 (1971), 625)**:
Refutes the Strong Feit–Thompson Coprimality Conjecture (`gcd(Φ_q(p), Φ_p(q)) = 1` for all distinct
primes `p ≠ q`) in pure-kernel Lean 4: `17`, `3313`, and `2 · 17 · 3313 + 1 = 112643` are prime,
and `112643` divides both `Φ_{3313}(17)` and `Φ_{17}(3313)`, hence divides their GCD (showing that
no resultant or prime-by-prime local-coprimality method can establish the Feit–Thompson conjecture). -/
theorem stephens_1971_strong_coprimality_obstruction :
    Nat.Prime 17 ∧
    Nat.Prime 3313 ∧
    Nat.Prime 112643 ∧
    112643 = 2 * 17 * 3313 + 1 ∧
    112643 ∣ Nat.gcd (feitThompsonQuotient 17 3313) (feitThompsonQuotient 3313 17) ∧
    Nat.gcd (feitThompsonQuotient 17 3313) (feitThompsonQuotient 3313 17) ≠ 1 := by
  have hp17 : Nat.Prime 17 := by norm_num
  have hp3313 : Nat.Prime 3313 := by norm_num
  have hℓ : Nat.Prime 112643 := by norm_num
  have hdvd1 : 112643 ∣ feitThompsonQuotient 17 3313 := by
    refine dvd_feitThompsonQuotient_of_zmod_pow_eq_one hℓ (by decide) ?_ ?_
    · intro h0
      have hd : 112643 ∣ 16 := (ZMod.natCast_eq_zero_iff 16 112643).1 h0
      exact absurd hd (by decide)
    · have hexp : ((17 : ℕ) : ZMod 112643) ^ 3313 =
          ((((17 : ℕ) : ZMod 112643) ^ 16) ^ 9) ^ 23 * ((17 : ℕ) : ZMod 112643) := by
        rw [← pow_mul, ← pow_mul, ← pow_succ]
      have hr1 : ((17 : ℕ) : ZMod 112643) ^ 16 = ((88451 : ℕ) : ZMod 112643) := by
        rw [← Nat.cast_pow]
        exact zmod_natCast_eq_of_mod_eq (by norm_num)
      have hr2 : ((88451 : ℕ) : ZMod 112643) ^ 9 = ((49219 : ℕ) : ZMod 112643) := by
        rw [← Nat.cast_pow]
        exact zmod_natCast_eq_of_mod_eq (by norm_num)
      have hr3 : ((49219 : ℕ) : ZMod 112643) ^ 23 * ((17 : ℕ) : ZMod 112643) = 1 := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_one]
        exact zmod_natCast_eq_of_mod_eq (by norm_num)
      simpa only [Nat.cast_ofNat] using (by rw [hexp, hr1, hr2, hr3] : ((17 : ℕ) : ZMod 112643) ^ 3313 = 1)
  have hdvd2 : 112643 ∣ feitThompsonQuotient 3313 17 := by
    refine dvd_feitThompsonQuotient_of_zmod_pow_eq_one hℓ (by decide) ?_ ?_
    · intro h0
      have hd : 112643 ∣ 3312 := (ZMod.natCast_eq_zero_iff 3312 112643).1 h0
      exact absurd hd (by decide)
    · have hs : ((3313 : ℕ) : ZMod 112643) ^ 17 = 1 := by
        rw [← Nat.cast_pow, ← Nat.cast_one]
        exact zmod_natCast_eq_of_mod_eq (by norm_num)
      simpa only [Nat.cast_ofNat] using hs
  have hdvd_gcd : 112643 ∣ Nat.gcd (feitThompsonQuotient 17 3313) (feitThompsonQuotient 3313 17) :=
    Nat.dvd_gcd hdvd1 hdvd2
  refine ⟨hp17, hp3313, hℓ, by norm_num, hdvd_gcd, ?_⟩
  intro h1
  rw [h1] at hdvd_gcd
  exact absurd hdvd_gcd (by decide)

/-- **Refutation of Le's 2012 Cubic-Residue Coprime-Representation Lemma**:
At the prime `ℓ = 307 ≡ 1 (mod 3)`, `3` is a cubic residue modulo `307` (`192^3 ≡ 3 (mod 307)`) and
`4 · 307 = 16^2 + 243 · 2^2`, yet no coprime integers `(a, b)` satisfy `a^2 + 243 b^2 = 4 · 307`
(every solution in `ℕ` has `(a, b) = (16, 2)` with `gcd(a, b) = 2`), refuting the coprime
binary-quadratic lemma underlying M. H. Le's claimed `q = 3` proof (*Pure Appl. Math. Q.* **8**
(2012), 689–691). -/
theorem le_2012_cubic_residue_coprime_lemma_obstruction :
    Nat.Prime 307 ∧
    307 % 3 = 1 ∧
    (∃ x : ZMod 307, x ^ 3 = 3) ∧
    16 ^ 2 + 243 * 2 ^ 2 = 4 * 307 ∧
    (∀ a b : ℕ, a ^ 2 + 243 * b ^ 2 = 4 * 307 → a = 16 ∧ b = 2 ∧ Nat.gcd a b = 2) ∧
    ¬ ∃ a b : ℤ, a ^ 2 + 243 * b ^ 2 = 4 * 307 ∧ IsCoprime a b := by
  have h307 : Nat.Prime 307 := by norm_num
  have hnat_unique : ∀ a b : ℕ, a ^ 2 + 243 * b ^ 2 = 4 * 307 → a = 16 ∧ b = 2 ∧ Nat.gcd a b = 2 := by
    intro a b heq
    have hb_lt3 : b < 3 := by
      by_contra hge
      have hb3 : 3 ≤ b := by omega
      have hb9 : 9 ≤ b ^ 2 := by nlinarith
      nlinarith
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · exfalso
      have ha2 : a ^ 2 = 1228 := by omega
      by_cases hle : a ≤ 35
      · nlinarith
      · have h36 : 36 ≤ a := by omega
        nlinarith
    · exfalso
      have ha2 : a ^ 2 = 985 := by omega
      by_cases hle : a ≤ 31
      · nlinarith
      · have h32 : 32 ≤ a := by omega
        nlinarith
    · have ha2 : a ^ 2 = 256 := by omega
      have ha16 : a = 16 := by
        by_cases hlt : a < 16
        · have h15 : a ≤ 15 := by omega
          nlinarith
        · by_cases hgt : 16 < a
          · have h17 : 17 ≤ a := by omega
            nlinarith
          · omega
      subst ha16
      exact ⟨rfl, rfl, by decide⟩
  have hcube307 : ((192 : ZMod 307) ^ 3) = 3 := by
    have h0 : ((192 : ℕ) : ZMod 307) ^ 3 = ((3 : ℕ) : ZMod 307) := by
      rw [← Nat.cast_pow]
      exact zmod_natCast_eq_of_mod_eq (by norm_num)
    simpa only [Nat.cast_ofNat] using h0
  refine ⟨h307, by norm_num, ⟨(192 : ZMod 307), hcube307⟩, by norm_num, hnat_unique, ?_⟩
  rintro ⟨a, b, heq_int, hcop⟩
  have hnat_eq : a.natAbs ^ 2 + 243 * b.natAbs ^ 2 = 4 * 307 := by
    have hcast : ((a.natAbs ^ 2 + 243 * b.natAbs ^ 2 : ℕ) : ℤ) = (4 * 307 : ℕ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
      simpa using heq_int
    exact Int.ofNat.inj hcast
  rcases hnat_unique a.natAbs b.natAbs hnat_eq with ⟨ha16, hb2, _⟩
  have h2a : (2 : ℤ) ∣ a := Int.ofNat_dvd_left.2 ⟨8, ha16⟩
  have h2b : (2 : ℤ) ∣ b := Int.ofNat_dvd_left.2 ⟨1, hb2⟩
  rcases hcop with ⟨u, v, huv⟩
  rcases h2a with ⟨qa, rfl⟩
  rcases h2b with ⟨qb, rfl⟩
  have h2_one : (2 : ℤ) ∣ 1 := ⟨u * qa + v * qb, by linarith⟩
  have hne : ¬ ((2 : ℤ) ∣ 1) := by decide
  exact hne h2_one

end TruthMines.FeitThompsonDivisibility
