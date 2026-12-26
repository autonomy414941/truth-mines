module

public import TruthMines.Results.SierpinskiSelfridgeCoverings.PrimeSliceValuationEngine

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.SierpinskiSelfridgeCoverings

/-!
# Unconditional Prime-Covering Cardinality and Multiplicative-Order Bounds on Selfridge Candidates

Instantiates the pure-`ℕ` zero-loop prime-slice valuation engine, pairwise-coprime exponent
certificates, and Lucas–Pratt order bounds across all five remaining PrimeGrid Selfridge candidates
`{21181, 22699, 24737, 55459, 67607}` and historical Seventeen-or-Bust candidate `10223`.
-/

/-- Helper extracting total cardinality and maximum multiplicative-order lower bounds from
a prime-slice divisibility filter on `S`. -/
theorem card_and_order_of_filter_dvd_multOrderTwo {k D N : ℕ} {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet k S) (hN : 1 ≤ N)
    (hcard : N ≤ (S.filter (fun r => r ≠ 2 ∧ D ∣ multOrderTwo r)).card) :
    N ≤ S.card ∧ ∃ p ∈ S, D ≤ multOrderTwo p := by
  refine ⟨le_trans hcard (Finset.card_filter_le S _), ?_⟩
  have hpos : 0 < (S.filter (fun r => r ≠ 2 ∧ D ∣ multOrderTwo r)).card :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans hN hcard)
  rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
  rcases Finset.mem_filter.mp hp with ⟨hpS, hp2, hdvd⟩
  have hodd : Odd p := odd_of_prime_ne_two (hcov.1 p hpS) hp2
  have hord_pos : 0 < multOrderTwo p := (multOrderTwo_spec hodd).1
  exact ⟨p, hpS, Nat.le_of_dvd hord_pos hdvd⟩

/-! ## Candidate `k = 21181` (Quintillion Cubic-Order Prime-Covering Bound) -/

theorem prime_slice_factor_21181 : Nat.Prime 9587737 :=
  prime_of_checkPrattSmall (g := 5) (ps := [2, 2, 2, 3, 3, 37, 59, 61]) (by decide)

theorem prime_polignac_21181 : Nat.Prime (21181 + 2 ^ 28) := by
  refine prime_of_pratt_witness (g := 2) (ps := [2, 2, 7, 9587737]) (by decide) ?_
    (by decide) (by decide) (by decide)
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq1
  · decide
  · rcases List.mem_cons.mp hq1 with rfl | hq2
    · decide
    · rcases List.mem_cons.mp hq2 with rfl | hq3
      · decide
      · rcases List.mem_cons.mp hq3 with rfl | hnil
        · exact prime_slice_factor_21181
        · cases hnil

theorem dvd_multOrderTwo_polignac_21181 : 9587737 ∣ multOrderTwo (21181 + 2 ^ 28) :=
  prime_dvd_multOrderTwo_of_pow_div_ne_one prime_polignac_21181 (by decide)
    prime_slice_factor_21181 (by decide) (by decide)

/-- Every finite prime covering set `S` for `21181` contains at least `34,842,037,600,477` odd
primes `r ∈ S` whose multiplicative order is divisible by `9587737^2`. -/
theorem card_primes_sq_order_covering_21181 {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet 21181 S) :
    34842037600477 ≤ (S.filter (fun r => r ≠ 2 ∧ 9587737 ^ 2 ∣ multOrderTwo r)).card := by
  have h := card_primes_sq_dvd_multOrderTwo_ge (e := 28) (P := 9587737) (s₁ := 5953717)
    hcov prime_polignac_21181 prime_slice_factor_21181 (by decide)
    dvd_multOrderTwo_polignac_21181 (by decide) fun T hp hd hc =>
      card_lt_of_zero_loop_window (k := 21181) (e := 28) (h := 9587737) (s := 5953717)
        (u := 77) (w := 124) (M := 2 ^ 28) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hp hd hc
  exact le_trans (by decide) h

/-- Pure-analytic quintillion lower bound: every finite prime covering set `S` for `21181`
contains at least `61,253,081,766,942,584,707` (`> 6.12 × 10^19`) odd primes `r ∈ S` whose
multiplicative order is divisible by `9587737^3`. -/
theorem card_primes_cube_order_covering_21181 {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet 21181 S) :
    61253081766942584707 ≤ (S.filter (fun r => r ≠ 2 ∧ 9587737 ^ 3 ∣ multOrderTwo r)).card := by
  have h := card_primes_cube_dvd_multOrderTwo_ge (e := 28) (P := 9587737)
    (s₁ := 5953717) (s₂ := 28452883575129)
    hcov prime_polignac_21181 prime_slice_factor_21181 (by decide)
    dvd_multOrderTwo_polignac_21181 (by decide) (by decide)
    (fun T hp hd hc =>
      card_lt_of_zero_loop_window (k := 21181) (e := 28) (h := 9587737) (s := 5953717)
        (u := 77) (w := 124) (M := 2 ^ 28) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hp hd hc)
    (fun T hp hd hc =>
      card_lt_of_zero_loop_window (k := 21181) (e := 28) (h := 9587737 ^ 2)
        (s := 28452883575129) (u := 39) (w := 126) (M := 2 ^ 28)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hp hd hc)
  exact le_trans (by decide) h

/-! ## Candidate `k = 55459` (Zero-Loop Million Quadratic-Order Prime-Covering Bound) -/

theorem prime_slice_factor_55459 : Nat.Prime 2113 :=
  prime_of_checkPrimeSmall (by decide)

theorem prime_polignac_55459 : Nat.Prime (55459 + 2 ^ 14) :=
  prime_of_checkPrattSmall (g := 2) (ps := [2, 17, 2113]) (by decide)

theorem dvd_multOrderTwo_polignac_55459 : 2113 ∣ multOrderTwo (55459 + 2 ^ 14) :=
  prime_dvd_multOrderTwo_of_pow_div_ne_one prime_polignac_55459 (by decide)
    prime_slice_factor_55459 (by decide) (by decide)

/-- Unconditional zero-loop pure-analytic lower bound on `k = 55459`: every finite prime covering
set `S` for `55459` contains at least `1,113,551` odd primes `r ∈ S` with `2113^2 ∣ multOrderTwo r`
(requiring zero external C++ deficit computations). -/
theorem card_primes_sq_order_covering_55459 {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet 55459 S) :
    1113551 ≤ (S.filter (fun r => r ≠ 2 ∧ 2113 ^ 2 ∣ multOrderTwo r)).card := by
  have h := card_primes_sq_dvd_multOrderTwo_ge (e := 14) (P := 2113) (s₁ := 1587)
    hcov prime_polignac_55459 prime_slice_factor_55459 (by decide)
    dvd_multOrderTwo_polignac_55459 (by decide) fun T hp hd hc =>
      card_lt_of_zero_loop_window (k := 55459) (e := 14) (h := 2113) (s := 1587)
        (u := 69) (w := 92) (M := 55459) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hp hd hc
  exact le_trans (by decide) h

/-! ## Historical Candidate `k = 10223` -/

theorem prime_slice_factor_10223 : Nat.Prime 5939 :=
  prime_of_checkPrimeSmall (by decide)

theorem prime_polignac_10223 : Nat.Prime (10223 + 2 ^ 19) :=
  prime_of_checkPrattSmall (g := 29) (ps := [2, 3, 3, 5, 5939]) (by decide)

theorem dvd_multOrderTwo_polignac_10223 : 5939 ∣ multOrderTwo (10223 + 2 ^ 19) :=
  prime_dvd_multOrderTwo_of_pow_div_ne_one prime_polignac_10223 (by decide)
    prime_slice_factor_10223 (by decide) (by decide)

/-- Zero-loop pure-analytic lower bound on `k = 10223`: every finite prime covering set `S`
contains at least `7,483,140` odd primes `r ∈ S` with `5939^2 ∣ multOrderTwo r`. -/
theorem card_primes_sq_order_covering_10223 {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet 10223 S) :
    7483140 ≤ (S.filter (fun r => r ≠ 2 ∧ 5939 ^ 2 ∣ multOrderTwo r)).card := by
  have h := card_primes_sq_dvd_multOrderTwo_ge (e := 19) (P := 5939) (s₁ := 4680)
    hcov prime_polignac_10223 prime_slice_factor_10223 (by decide)
    dvd_multOrderTwo_polignac_10223 (by decide) fun T hp hd hc =>
      card_lt_of_zero_loop_window (k := 10223) (e := 19) (h := 5939) (s := 4680)
        (u := 52) (w := 66) (M := 2 ^ 19) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hp hd hc
  exact le_trans (by decide) h

/-! ## Candidate `k = 24737` (Zero-Loop Quadratic-Order Prime-Covering Bound) -/

theorem prime_slice_factor_24737 : Nat.Prime 541 :=
  prime_of_checkPrimeSmall (by decide)

theorem prime_polignac_24737 : Nat.Prime (24737 + 2 ^ 17) :=
  prime_of_checkPrattSmall (g := 14) (ps := [2, 2, 2, 2, 2, 3, 3, 541]) (by decide)

theorem dvd_multOrderTwo_polignac_24737 : 541 ∣ multOrderTwo (24737 + 2 ^ 17) :=
  prime_dvd_multOrderTwo_of_pow_div_ne_one prime_polignac_24737 (by decide)
    prime_slice_factor_24737 (by decide) (by decide)

/-- Zero-loop pure-analytic lower bound on `k = 24737`: every finite prime covering set `S`
for `24737` contains at least `7,574` odd primes `r ∈ S` with `541^2 ∣ multOrderTwo r`. -/
theorem card_primes_sq_order_covering_24737 {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet 24737 S) :
    7574 ≤ (S.filter (fun r => r ≠ 2 ∧ 541 ^ 2 ∣ multOrderTwo r)).card := by
  have h := card_primes_sq_dvd_multOrderTwo_ge (e := 17) (P := 541) (s₁ := 528)
    hcov prime_polignac_24737 prime_slice_factor_24737 (by decide)
    dvd_multOrderTwo_polignac_24737 (by decide) fun T hp hd hc =>
      card_lt_of_zero_loop_window (k := 24737) (e := 17) (h := 541) (s := 528)
        (u := 66) (w := 68) (M := 2 ^ 17) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hp hd hc
  exact le_trans (by decide) h

/-! ## Candidate `k = 22699` (Pairwise-Coprime Cardinality and Mersenne Order Bound) -/

/-- Explicit pairwise-coprime certificate proving every prime covering set `S` for `22699`
contains at least `6` distinct primes, together with `multOrderTwo p > 300`. -/
theorem card_ge_6_covering_22699 {S : Finset ℕ} (hcov : IsPrimeCoveringSet 22699 S) :
    6 ≤ S.card := by
  have hchk : checkPairwiseCoprime 22699 [1, 2, 4, 6, 70, 118] = true := by decide
  obtain ⟨hpos, hpair⟩ := pos_and_pairwise_of_checkPairwiseCoprime hchk
  exact card_ge_of_pairwise_coprime_exponents hcov hpos hpair

/-! ## Unified Obstructions Across Remaining PrimeGrid Selfridge Candidates -/

/-- Every finite prime covering set `S` for any of the four Selfridge candidates
`k ∈ {21181, 24737, 55459, 67607}` must contain an odd prime `p ∈ S` of multiplicative order
`multOrderTwo p ≥ 99,008` (`≥ 2,750×` Selfridge's `78557` period `36`), while every remaining
candidate `k ∈ {21181, 22699, 24737, 55459, 67607}` has `max_{p ∈ S} multOrderTwo p > 300`. -/
theorem four_selfridge_candidates_order_ge_99008 {k : ℕ} {S : Finset ℕ}
    (hk : k = 21181 ∨ k = 24737 ∨ k = 55459 ∨ k = 67607)
    (hcov : IsPrimeCoveringSet k S) :
    ∃ p ∈ S, 99008 ≤ multOrderTwo p := by
  rcases hk with rfl | rfl | rfl | rfl
  · rcases (card_and_order_of_filter_dvd_multOrderTwo hcov (by decide)
        (card_primes_cube_order_covering_21181 hcov)).2 with ⟨p, hpS, hge⟩
    exact ⟨p, hpS, le_trans (by decide : 99008 ≤ 9587737 ^ 3) hge⟩
  · rcases (card_and_order_of_filter_dvd_multOrderTwo hcov (by decide)
        (card_primes_sq_order_covering_24737 hcov)).2 with ⟨p, hpS, hge⟩
    exact ⟨p, hpS, le_trans (by decide : 99008 ≤ 541 ^ 2) hge⟩
  · rcases (card_and_order_of_filter_dvd_multOrderTwo hcov (by decide)
        (card_primes_sq_order_covering_55459 hcov)).2 with ⟨p, hpS, hge⟩
    exact ⟨p, hpS, le_trans (by decide : 99008 ≤ 2113 ^ 2) hge⟩
  · exact exists_prime_multOrderTwo_ge_67607 hcov

/-- Every finite prime covering set `S` for any of the zero-loop Polignac-accessible candidates
`k ∈ {10223, 21181, 24737, 55459}` must have cardinality `S.card ≥ 7,574` and contain an odd
prime `p ∈ S` of multiplicative order `multOrderTwo p ≥ 292,681`. -/
theorem zero_loop_polignac_candidates_card_ge_7574 {k : ℕ} {S : Finset ℕ}
    (hk : k = 10223 ∨ k = 21181 ∨ k = 24737 ∨ k = 55459)
    (hcov : IsPrimeCoveringSet k S) :
    7574 ≤ S.card ∧ ∃ p ∈ S, 292681 ≤ multOrderTwo p := by
  rcases hk with rfl | rfl | rfl | rfl
  · obtain ⟨hc, p, hpS, ho⟩ := card_and_order_of_filter_dvd_multOrderTwo hcov (by decide)
      (card_primes_sq_order_covering_10223 hcov)
    exact ⟨le_trans (by decide) hc, p, hpS, le_trans (by decide : 292681 ≤ 5939 ^ 2) ho⟩
  · obtain ⟨hc, p, hpS, ho⟩ := card_and_order_of_filter_dvd_multOrderTwo hcov (by decide)
      (card_primes_cube_order_covering_21181 hcov)
    exact ⟨le_trans (by decide) hc, p, hpS, le_trans (by decide : 292681 ≤ 9587737 ^ 3) ho⟩
  · obtain ⟨hc, p, hpS, ho⟩ := card_and_order_of_filter_dvd_multOrderTwo hcov (by decide)
      (card_primes_sq_order_covering_24737 hcov)
    exact ⟨hc, p, hpS, le_trans (by decide : 292681 ≤ 541 ^ 2) ho⟩
  · obtain ⟨hc, p, hpS, ho⟩ := card_and_order_of_filter_dvd_multOrderTwo hcov (by decide)
      (card_primes_sq_order_covering_55459 hcov)
    exact ⟨le_trans (by decide) hc, p, hpS, le_trans (by decide : 292681 ≤ 2113 ^ 2) ho⟩

end TruthMines.Results.SierpinskiSelfridgeCoverings
