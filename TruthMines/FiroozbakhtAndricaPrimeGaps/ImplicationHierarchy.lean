import TruthMines.FiroozbakhtAndricaPrimeGaps.Defs

set_option autoImplicit false

/-!
# Unconditional Implication Hierarchy Among Prime-Gap Conjectures

Establishes the unconditional logical implications linking Oppermann's, Legendre's,
Brocard's, and Andrica's prime-gap conjectures:

- `nthPrime_succ_le_of_prime_gt`: Minimality of `nthPrime (n + 1)` among primes `> nthPrime n`.
- `oppermann_implies_two_primes_between_squares`: Oppermann's conjecture forces **at least two**
  distinct primes strictly between `m^2` and `(m + 1)^2` for every `m ≥ 1`.
- `oppermann_implies_legendre`: `OppermannConjecture → LegendrePrimeSquareConjecture`.
- `oppermann_implies_brocard`: `OppermannConjecture → BrocardPrimeSquareConjecture` (`≥ 4`
  primes in `(p_n^2, p_{n+1}^2)` for all `n ≥ 2`, since `p_{n+1} ≥ p_n + 2` spans at least two
  consecutive square intervals).
- `oppermann_implies_andrica`: `OppermannConjecture → AndricaConjecture` (`√p_{n+1} - √p_n < 1`
  for all `n ≥ 1`), proved via the exact integer characterization
  `(primeGap n - 1)^2 < 4 * nthPrime n`.
- `legendre_implies_weak_andrica`: `LegendrePrimeSquareConjecture` implies
  `√p_{n+1} - √p_n < 2` and `primeGap n ≤ 4 * Nat.sqrt (nthPrime n) + 3` for all `n ≥ 1`.
-/

namespace TruthMines.FiroozbakhtAndricaPrimeGaps

/-- Every prime `q > nthPrime n` (`n ≥ 1`) satisfies `nthPrime (n + 1) ≤ q`. -/
theorem nthPrime_succ_le_of_prime_gt {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q)
    (hgt : nthPrime n < q) : nthPrime (n + 1) ≤ q := by
  have hq_eq : nthPrimeZero (Nat.count Nat.Prime q) = q := by
    unfold nthPrimeZero
    exact Nat.nth_count hq
  have hn_eq : nthPrime n = nthPrimeZero (n - 1) := rfl
  rw [hn_eq, ← hq_eq] at hgt
  have hlt_idx : n - 1 < Nat.count Nat.Prime q :=
    nthPrimeZero_strictMono.lt_iff_lt.mp hgt
  have hle_idx : n ≤ Nat.count Nat.Prime q := by omega
  have hsucc : nthPrime (n + 1) = nthPrimeZero n := rfl
  rw [hsucc, ← hq_eq]
  exact nthPrimeZero_strictMono.monotone hle_idx

/-- Oppermann's Conjecture implies that every consecutive square interval `(m^2, (m + 1)^2)`
(`m ≥ 1`) contains at least two distinct primes `p < q`. -/
theorem oppermann_implies_two_primes_between_squares (hopp : OppermannConjecture) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m ^ 2 < p ∧ p < q ∧ q < (m + 1) ^ 2 := by
  intro m hm
  by_cases hm_one : m = 1
  · subst hm_one
    exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by norm_num, by norm_num, by norm_num⟩
  · have hm_two : 2 ≤ m := by omega
    rcases (hopp m hm_two).2 with ⟨p, hp, hmp, hpm⟩
    rcases (hopp (m + 1) (by omega)).1 with ⟨q, hq, hmq, hqm⟩
    have hmid : (m + 1) * ((m + 1) - 1) = m * (m + 1) := by
      have hsub : (m + 1) - 1 = m := by omega
      rw [hsub, Nat.mul_comm]
    rw [hmid] at hmq
    exact ⟨p, q, hp, hq, hmp, lt_trans hpm hmq, hqm⟩

/-- Oppermann's Conjecture unconditionally implies Legendre's Conjecture. -/
theorem oppermann_implies_legendre (hopp : OppermannConjecture) :
    LegendrePrimeSquareConjecture := by
  intro m hm
  rcases oppermann_implies_two_primes_between_squares hopp m hm with
    ⟨p, q, hp, _, hmp, hpq, hqm⟩
  exact ⟨p, hp, hmp, lt_trans hpq hqm⟩

/-- Oppermann's Conjecture unconditionally implies Brocard's Conjecture (`≥ 4` primes between
`p_n^2` and `p_{n+1}^2` for every `n ≥ 2`). -/
theorem oppermann_implies_brocard (hopp : OppermannConjecture) :
    BrocardPrimeSquareConjecture := by
  intro n hn
  have hodd_n := odd_nthPrime_of_two_le hn
  have hodd_succ := odd_nthPrime_of_two_le (by omega : 2 ≤ n + 1)
  have hlt := nthPrime_lt_succ (by omega : 1 ≤ n)
  have hgap_two : nthPrime n + 2 ≤ nthPrime (n + 1) := by
    rcases hodd_n with ⟨a, ha⟩
    rcases hodd_succ with ⟨b, hb⟩
    omega
  have hm1 : 1 ≤ nthPrime n := le_trans (by omega) (two_le_nthPrime (by omega : 1 ≤ n))
  rcases oppermann_implies_two_primes_between_squares hopp (nthPrime n) hm1 with
    ⟨qa, qb, hqa, hqb, ha_lo, hab, hb_hi⟩
  rcases oppermann_implies_two_primes_between_squares hopp (nthPrime n + 1) (by omega) with
    ⟨qc, qd, hqc, hqd, hc_lo, hcd, hd_hi⟩
  have hsq_le : (nthPrime n + 2) ^ 2 ≤ nthPrime (n + 1) ^ 2 :=
    Nat.pow_le_pow_left hgap_two 2
  have hd_top : qd < nthPrime (n + 1) ^ 2 := lt_of_lt_of_le hd_hi (by simpa [add_assoc] using hsq_le)
  have hbc : qb < qc := lt_trans hb_hi hc_lo
  let S : Finset ℕ := {qa, qb, qc, qd}
  have hsub : S ⊆ (Finset.Ioo (nthPrime n ^ 2) (nthPrime (n + 1) ^ 2)).filter Nat.Prime := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_Ioo]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨⟨ha_lo, lt_trans hab (lt_trans hbc (lt_trans hcd hd_top))⟩, hqa⟩
    · exact ⟨⟨lt_trans ha_lo hab, lt_trans hbc (lt_trans hcd hd_top)⟩, hqb⟩
    · exact ⟨⟨lt_trans ha_lo (lt_trans hab hbc), lt_trans hcd hd_top⟩, hqc⟩
    · exact ⟨⟨lt_trans ha_lo (lt_trans hab (lt_trans hbc hcd)), hd_top⟩, hqd⟩
  have hcardS : S.card = 4 := by
    have hne_ab : qa ≠ qb := ne_of_lt hab
    have hne_ac : qa ≠ qc := ne_of_lt (lt_trans hab hbc)
    have hne_ad : qa ≠ qd := ne_of_lt (lt_trans hab (lt_trans hbc hcd))
    have hne_bc : qb ≠ qc := ne_of_lt hbc
    have hne_bd : qb ≠ qd := ne_of_lt (lt_trans hbc hcd)
    have hne_cd : qc ≠ qd := ne_of_lt hcd
    simp [S, hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd]
  rw [← hcardS]
  exact Finset.card_le_card hsub

private theorem not_prime_sq (s : ℕ) : ¬Nat.Prime (s ^ 2) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd s (⟨s, by ring⟩ : s ∣ s ^ 2) with rfl | hss
  · exact Nat.not_prime_one hp
  · cases s with
    | zero => exact Nat.not_prime_zero hp
    | succ s' =>
        cases s' with
        | zero => exact Nat.not_prime_one hp
        | succ t =>
            have hgt : t + 1 + 1 < (t + 1 + 1) ^ 2 := by nlinarith
            omega

private theorem not_prime_mul_pred {m : ℕ} (hm : 3 ≤ m) : ¬Nat.Prime (m * (m - 1)) := by
  intro hp
  have hdvd : m ∣ m * (m - 1) := dvd_mul_right m (m - 1)
  rcases hp.eq_one_or_self_of_dvd m hdvd with hm1 | hmeq
  · omega
  · have hsub : 2 ≤ m - 1 := by omega
    nlinarith

/-- Oppermann's Conjecture unconditionally implies Andrica's Conjecture (`√p_{n+1} - √p_n < 1`
for all `n ≥ 1`). -/
theorem oppermann_implies_andrica (hopp : OppermannConjecture) :
    AndricaConjecture := by
  rw [andricaConjecture_iff_nat]
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    rcases (hopp 2 (by omega)).1 with ⟨q, hq, hq_lo, hq_hi⟩
    have hq3 : q = 3 := by omega
    subst hq3
    have hle3 : nthPrime 2 ≤ 3 :=
      nthPrime_succ_le_of_prime_gt (by omega) Nat.prime_three (by rw [nthPrime_one]; omega)
    have hgt2 : 2 < nthPrime 2 := by
      have h12 := nthPrime_lt_succ (by omega : 1 ≤ 1)
      rw [nthPrime_one] at h12
      exact h12
    have hp2 : nthPrime 2 = 3 := by omega
    unfold primeGap
    rw [nthPrime_one, hp2]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    let p := nthPrime n
    have hp_prime : Nat.Prime p := prime_nthPrime (by omega)
    have hp3 : 3 ≤ p := by
      have hgt2 : 2 < p := by
        dsimp [p]
        rw [← nthPrime_one]
        exact nthPrime_strictMono (by omega) hn2
      omega
    let s := Nat.sqrt p
    have hs_ge1 : 1 ≤ s := by
      dsimp [s]
      exact Nat.le_sqrt.mpr (by omega)
    have hs_sq_le : s ^ 2 ≤ p := by
      dsimp [s]
      simpa [sq] using Nat.sqrt_le p
    have hp_lt_succ_sq : p < (s + 1) ^ 2 := by
      dsimp [s]
      simpa [sq] using Nat.lt_succ_sqrt p
    have hs_sq_lt : s ^ 2 < p :=
      lt_of_le_of_ne hs_sq_le (fun heq => not_prime_sq s (heq ▸ hp_prime))
    let m := s + 1
    have hm_two : 2 ≤ m := by omega
    have hp_ne_half : p ≠ m * (m - 1) := by
      by_cases hm3 : 3 ≤ m
      · exact fun heq => not_prime_mul_pred hm3 (heq ▸ hp_prime)
      · have hm2 : m = 2 := by omega
        rw [hm2]
        omega
    by_cases hhalf : p < m * (m - 1)
    · rcases (hopp m hm_two).1 with ⟨q, hq, hq_lo, hq_hi⟩
      have hp_lt_q : nthPrime n < q := lt_trans hhalf hq_lo
      have hsucc_le : nthPrime (n + 1) ≤ q :=
        nthPrime_succ_le_of_prime_gt (by omega) hq hp_lt_q
      have hq_le : q ≤ m ^ 2 - 1 := by omega
      have hp_ge : s ^ 2 + 1 ≤ p := by omega
      have hgap_le : primeGap n - 1 ≤ 2 * s - 1 := by
        unfold primeGap
        change nthPrime (n + 1) - p - 1 ≤ 2 * s - 1
        have hm_sq : m ^ 2 = s ^ 2 + 2 * s + 1 := by dsimp [m]; ring
        omega
      calc (primeGap n - 1) ^ 2
          ≤ (2 * s - 1) ^ 2 := Nat.pow_le_pow_left hgap_le 2
        _ < 4 * (s ^ 2 + 1) := by
            rcases Nat.exists_eq_add_of_le hs_ge1 with ⟨t, ht⟩
            rw [ht]
            have hsub : 2 * (1 + t) - 1 = 2 * t + 1 := by omega
            rw [hsub]
            nlinarith
        _ ≤ 4 * nthPrime n := Nat.mul_le_mul_left 4 hp_ge
    · have hhalf_gt : m * (m - 1) < p := lt_of_le_of_ne (by omega) (Ne.symm hp_ne_half)
      rcases (hopp m hm_two).2 with ⟨q, hq, hq_lo, hq_hi⟩
      have hp_lt_q : nthPrime n < q := lt_trans hp_lt_succ_sq hq_lo
      have hsucc_le : nthPrime (n + 1) ≤ q :=
        nthPrime_succ_le_of_prime_gt (by omega) hq hp_lt_q
      have hp_ge : (s + 1) * s + 1 ≤ p := by
        dsimp [m] at hhalf_gt
        omega
      have hq_le : q ≤ (s + 1) * (s + 2) - 1 := by
        change q < (s + 1) * (s + 2) at hq_hi
        omega
      have hgap_le : primeGap n - 1 ≤ 2 * s - 1 := by
        unfold primeGap
        change nthPrime (n + 1) - p - 1 ≤ 2 * s - 1
        have hprod1 : (s + 1) * s = s ^ 2 + s := by ring
        have hprod2 : (s + 1) * (s + 2) = s ^ 2 + 3 * s + 2 := by ring
        omega
      calc (primeGap n - 1) ^ 2
          ≤ (2 * s - 1) ^ 2 := Nat.pow_le_pow_left hgap_le 2
        _ < 4 * ((s + 1) * s + 1) := by
            rcases Nat.exists_eq_add_of_le hs_ge1 with ⟨t, ht⟩
            rw [ht]
            have hsub : 2 * (1 + t) - 1 = 2 * t + 1 := by omega
            rw [hsub]
            nlinarith
        _ ≤ 4 * nthPrime n := Nat.mul_le_mul_left 4 hp_ge

/-- Legendre's Conjecture implies `primeGap n ≤ 4 * Nat.sqrt (nthPrime n) + 3` and
`√p_{n+1} - √p_n < 2` for every `n ≥ 1`. -/
theorem legendre_implies_weak_andrica (hleg : LegendrePrimeSquareConjecture) :
    ∀ n : ℕ, 1 ≤ n →
      primeGap n ≤ 4 * Nat.sqrt (nthPrime n) + 3 ∧
      Real.sqrt (nthPrime (n + 1) : ℝ) - Real.sqrt (nthPrime n : ℝ) < 2 := by
  intro n hn
  let p := nthPrime n
  have hp_prime : Nat.Prime p := prime_nthPrime hn
  have hp2 : 2 ≤ p := two_le_nthPrime hn
  let s := Nat.sqrt p
  have hs_ge1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq_le : s ^ 2 ≤ p := by simpa [sq] using Nat.sqrt_le p
  have hs_sq_lt : s ^ 2 < p :=
    lt_of_le_of_ne hs_sq_le (fun heq => not_prime_sq s (heq ▸ hp_prime))
  have hp_lt_succ_sq : p < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt p
  rcases hleg (s + 1) (by omega) with ⟨q, hq, hq_lo, hq_hi⟩
  have hsucc_le : nthPrime (n + 1) ≤ q :=
    nthPrime_succ_le_of_prime_gt hn hq (lt_trans hp_lt_succ_sq hq_lo)
  have hsucc_lt_sq : nthPrime (n + 1) < (s + 2) ^ 2 :=
    lt_of_le_of_lt hsucc_le (by simpa [add_assoc] using hq_hi)
  have hgap : primeGap n ≤ 4 * s + 3 := by
    unfold primeGap
    change nthPrime (n + 1) - p ≤ 4 * s + 3
    have hsq2 : (s + 2) ^ 2 = s ^ 2 + 4 * s + 4 := by ring
    omega
  refine ⟨hgap, ?_⟩
  have h1 : Real.sqrt (nthPrime (n + 1) : ℝ) < ((s + 2 : ℕ) : ℝ) := by
    have hltR : (nthPrime (n + 1) : ℝ) < (((s + 2 : ℕ) : ℝ)) ^ 2 := by
      exact_mod_cast hsucc_lt_sq
    have hnonneg : (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq1 : Real.sqrt (nthPrime (n + 1) : ℝ) ^ 2 = (nthPrime (n + 1) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg (nthPrime (n + 1)))
    nlinarith [Real.sqrt_nonneg (nthPrime (n + 1) : ℝ), hnonneg, hsq1]
  have h2 : (s : ℝ) < Real.sqrt (nthPrime n : ℝ) := by
    have hltR : ((s : ℝ)) ^ 2 < (nthPrime n : ℝ) := by exact_mod_cast hs_sq_lt
    have hsq2 : Real.sqrt (nthPrime n : ℝ) ^ 2 = (nthPrime n : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg (nthPrime n))
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith [Real.sqrt_nonneg (nthPrime n : ℝ), hs0, hsq2]
  push_cast at h1
  linarith

end TruthMines.FiroozbakhtAndricaPrimeGaps
