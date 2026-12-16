import TruthMines.ZarembaFourPowers.CertificatesSixTen
import TruthMines.ZarembaFourPowers.CertificatesTwelveTwentyEighteen
import TruthMines.ZarembaFourPowers.Sharpness

set_option autoImplicit false

/-!
# Hensley's Sharp `4`-Zaremba Bound on Classical Composite Power Sequences

This module assembles the half-integer continuant pair-folding engine (`PairEngine`), the
kernel-checked dyadic shell certificates (`CertificatesSixTen`,
`CertificatesTwelveTwentyEighteen`), and the sound Euclidean sharpness certificates (`Sharpness`)
to verify Hensley's `4`-Zaremba bound (`ZarembaBounded q 4`) across six infinite `{2, 3}`- and
`{2, 5}`-composite geometric families:

* `6^n` for all `n ≥ 2`, with the exact characterization `ZarembaBounded (6 ^ n) 4 ↔ 2 ≤ n` for
  `n ≥ 1` (`¬ ZarembaBounded 6 4`) and uniform sharpness `¬ ZarembaBounded (6 ^ 3) 3`;
* `10^n` for all `n ≥ 1` and `2 · 10^n` for all `n ≥ 0`, with uniform sharpness
  `¬ ZarembaBounded (2 * 10 ^ 1) 3`;
* `12^n` for all `n ≥ 1` and `18^n` for all `n ≥ 1`;
* `20^n` for all `n ≥ 1`, with uniform sharpness `¬ ZarembaBounded (20 ^ 1) 3`.
-/

namespace TruthMines.ZarembaFourPowers

open TruthMines.ZarembaHyperbinaryRadical

/-- **Powers of `6` at Hensley's bound `4`**: for every `n ≥ 2`, `6^n` admits a coprime numerator
whose regular continued fraction has all partial quotients at most `4` (improving
Yodphotong–Laohakosol 2002 and Shulga 2024 from `5` to the optimal uniform bound `4`). -/
theorem zarembaBounded_six_pow_four {n : ℕ} (hn : 2 ≤ n) :
    ZarembaBounded (6 ^ n) 4 := by
  by_cases hlt : n < 10
  · exact zarembaBounded_six_small hn hlt
  · have hpair : HalfPair4 ((2 * 3) ^ n) := (twoOddState_six_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Exact `4`-Zaremba characterization for powers of `6`**: for `n ≥ 1`,
`ZarembaBounded (6 ^ n) 4 ↔ 2 ≤ n`, reflecting the unique exception `6^1 = 6` (`K(6) = 5`). -/
theorem zarembaBounded_six_pow_four_iff {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (6 ^ n) 4 ↔ 2 ≤ n := by
  constructor
  · intro hz
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    exact not_zarembaBounded_six_four (by simpa using hz)
  · exact zarembaBounded_six_pow_four

/-- **Powers of `10` at Hensley's bound `4`**: for every `n ≥ 1`, `ZarembaBounded (10 ^ n) 4`
(improving Shulga 2024 from `9` to `4`). -/
theorem zarembaBounded_ten_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (10 ^ n) 4 := by
  by_cases hlt : n < 8
  · exact zarembaBounded_ten_small hn hlt
  · have hpair : HalfPair4 ((2 * 5) ^ n) := (twoOddState_ten_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Doubled powers `2 · 10^n` at Hensley's optimal bound `4`**: for every `n : ℕ`,
`ZarembaBounded (2 * 10 ^ n) 4`. -/
theorem zarembaBounded_two_mul_ten_pow_four (n : ℕ) :
    ZarembaBounded (2 * 10 ^ n) 4 := by
  by_cases hlt : n < 8
  · exact zarembaBounded_two_mul_ten_small hlt
  · have hpair : HalfPair4 (2 * (2 * 5) ^ n) := (twoOddState_ten_all (by omega)).2.2
    simpa using hpair.zarembaBounded

/-- **Powers of `12` at Hensley's bound `4`**: for every `n ≥ 1`, `ZarembaBounded (12 ^ n) 4`
(improving Dubno *Amer. Math. Monthly* 2024, Corollary 7 and Shulga 2024 from `5` to `4`). -/
theorem zarembaBounded_twelve_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (12 ^ n) 4 := by
  by_cases hlt : n < 6
  · exact zarembaBounded_twelve_small hn hlt
  · have hpair : HalfPair4 ((4 * 3) ^ n) := (fourOddState_twelve_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Powers of `18` at Hensley's bound `4`**: for every `n ≥ 1`, `ZarembaBounded (18 ^ n) 4`
(improving Dubno *Amer. Math. Monthly* 2024, Corollary 7 and Shulga 2024 from `5` to `4`). -/
theorem zarembaBounded_eighteen_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (18 ^ n) 4 := by
  by_cases hlt : n < 6
  · exact zarembaBounded_eighteen_small hn hlt
  · have hpair : HalfPair4 ((2 * 3 ^ 2) ^ n) := (twoSqState_eighteen_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Powers of `20` at Hensley's optimal bound `4`**: for every `n ≥ 1`,
`ZarembaBounded (20 ^ n) 4` (improving Shulga 2024 and Dubno 2024 from `9` to the optimal uniform
bound `4`). -/
theorem zarembaBounded_twenty_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ZarembaBounded (20 ^ n) 4 := by
  by_cases hlt : n < 5
  · exact zarembaBounded_twenty_small hn hlt
  · have hpair : HalfPair4 ((4 * 5) ^ n) := (fourOddState_twenty_all (by omega)).2.1
    simpa using hpair.zarembaBounded

/-- **Combined Sharp `4`-Zaremba Theorem for Composite Power Sequences**: simultaneous bound-`4`
bounds across `6^n`, `10^n`, `2 · 10^n`, `12^n`, `18^n`, and `20^n`, together with the direct
uniform-optimality certificates `¬ ZarembaBounded (6 ^ 3) 3` and `¬ ZarembaBounded 20 3`. -/
def HensleyFourZarembaCompositePowers : Prop :=
  (∀ n : ℕ, 1 ≤ n → (ZarembaBounded (6 ^ n) 4 ↔ 2 ≤ n)) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (10 ^ n) 4) ∧
  (∀ n : ℕ, ZarembaBounded (2 * 10 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (12 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (18 ^ n) 4) ∧
  (∀ n : ℕ, 1 ≤ n → ZarembaBounded (20 ^ n) 4) ∧
  ¬ ZarembaBounded (6 ^ 3) 3 ∧
  ¬ ZarembaBounded 20 3

theorem hensley_four_zaremba_composite_powers : HensleyFourZarembaCompositePowers :=
  ⟨fun _ hn => zarembaBounded_six_pow_four_iff hn,
   fun _ hn => zarembaBounded_ten_pow_four hn,
   zarembaBounded_two_mul_ten_pow_four,
   fun _ hn => zarembaBounded_twelve_pow_four hn,
   fun _ hn => zarembaBounded_eighteen_pow_four hn,
   fun _ hn => zarembaBounded_twenty_pow_four hn,
   not_zarembaBounded_216_three,
   not_zarembaBounded_twenty_three⟩

end TruthMines.ZarembaFourPowers
