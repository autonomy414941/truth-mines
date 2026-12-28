module

public import TruthMines.Results.ZarembaFourPowers.CertificatesSixTen
public import TruthMines.Results.ZarembaFourPowers.CertificatesTwelveTwentyEighteen
public import TruthMines.Results.ZarembaFourPowers.CertificatesConeThree
public import TruthMines.Results.ZarembaFourPowers.CertificatesConeFive
public import TruthMines.Results.ZarembaFourPowers.CertificatesConeFiveSmooth
public import TruthMines.Results.ZarembaFourPowers.Sharpness


set_option autoImplicit false

/-!
# Hensley's Sharp `4`-Zaremba Bound on `5`-Smooth Cones and Composite Power Sequences

This module assembles the half-integer continuant pair-folding engine (`PairEngine`, `ConeEngine`),
the kernel-checked dyadic shell certificates (`CertificatesSixTen`,
`CertificatesTwelveTwentyEighteen`, `CertificatesConeThree`, `CertificatesConeFive`,
`CertificatesConeFiveSmooth`), and the sound Euclidean sharpness certificates (`Sharpness`) to
establish Hensley's `4`-Zaremba bound (`ZarembaBounded q 4`) across three-parameter and
two-parameter `5`-smooth cones as well as classical composite geometric sequences:

* **Exact three-parameter `5`-smooth cone characterization**
  (`zarembaBounded_five_smooth_cone_four_iff`): for all `a, b, c : ℕ` with `1 ≤ a + b + c`,
  `b + c ≤ 2 * a + 4`, and bit-disjoint odd-prime exponents `b &&& c = 0`,
  `ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 ↔
    ¬ (a = 1 ∧ b = 1 ∧ c = 0) ∧ ¬ (a = 1 ∧ b = 3 ∧ c = 0) ∧ ¬ (a = 1 ∧ b = 1 ∧ c = 2)`,
  improving Shulga (*Bull. London Math. Soc.* 2024, Theorem 1.2) on three-prime `5`-smooth
  denominators from radical bound `29` to Hensley's optimal bound `4` (without any carry
  restriction on `a`) and recovering the entire classical Hensley exceptional set `{6, 54, 150}`
  (OEIS A195901) as the exact counterexample set;
* **Exact two-parameter `{2, 3}`-cone characterization**
  (`zarembaBounded_two_pow_mul_three_pow_four_cone_iff`) and **zero-exception `{2, 5}`-cone bound**
  (`zarembaBounded_two_pow_mul_five_pow_four_cone`), covering `3/4` of `[0, N]²` asymptotically
  (`2/3` of `{a + b ≤ N}`);
* Classical one-parameter geometric families `6^n` (`n ≥ 2`), `10^n` (`n ≥ 1`), `2 · 10^n`
  (`n ≥ 0`), `12^n` (`n ≥ 1`), `18^n` (`n ≥ 1`), and `20^n` (`n ≥ 1`).
-/

@[expose] public section

namespace TruthMines.Results.ZarembaFourPowers

open TruthMines.Results.ZarembaHyperbinaryRadical

/-- **Exact Three-Parameter `5`-Smooth Cone `4`-Zaremba Characterization**: for all `a, b, c : ℕ`
with `1 ≤ a + b + c`, `b + c ≤ 2 * a + 4`, and `b &&& c = 0`,
`ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 ↔
  ¬ (a = 1 ∧ b = 1 ∧ c = 0) ∧ ¬ (a = 1 ∧ b = 3 ∧ c = 0) ∧ ¬ (a = 1 ∧ b = 1 ∧ c = 2)`,
improving Shulga (*Bull. London Math. Soc.* 2024, Theorem 1.2) on three-prime `5`-smooth
denominators from `29` to Hensley's optimal bound `4` and identifying `{6, 54, 150}` as the exact
three counterexamples. -/
theorem zarembaBounded_five_smooth_cone_four_iff_proof {a b c : ℕ}
    (habc : 1 ≤ a + b + c) (hcone : b + c ≤ 2 * a + 4) (hdisj : b &&& c = 0) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 4 ↔
      ¬ (a = 1 ∧ b = 1 ∧ c = 0) ∧
      ¬ (a = 1 ∧ b = 3 ∧ c = 0) ∧
      ¬ (a = 1 ∧ b = 1 ∧ c = 2) := by
  constructor
  · intro hz
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact not_zarembaBounded_six_four (by simpa using hz)
    · rintro ⟨rfl, rfl, rfl⟩
      exact not_zarembaBounded_54_four (by simpa using hz)
    · rintro ⟨rfl, rfl, rfl⟩
      exact not_zarembaBounded_150_four (by simpa using hz)
  · rintro ⟨h6, h54, h150⟩
    exact zarembaBounded_five_smooth_cone_four habc hcone hdisj h6 h54 h150

/-- **Exact Two-Parameter Cone `4`-Zaremba Characterization for `2^a · 3^b`**: for all `a, b : ℕ`
with `1 ≤ a + b` and `b ≤ 2 * a + 4`,
`ZarembaBounded (2 ^ a * 3 ^ b) 4 ↔ ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 3)`,
improving Shulga (*Bull. London Math. Soc.* 2024, Corollary 1.4) from `5` to Hensley's optimal
bound `4` across the cone `b ≤ 2 a + 4` and identifying `6 = 2 · 3` and `54 = 2 · 3^3` as the
exact two counterexamples. -/
theorem zarembaBounded_two_pow_mul_three_pow_four_cone_iff_proof {a b : ℕ}
    (hab : 1 ≤ a + b) (hcone : b ≤ 2 * a + 4) :
    ZarembaBounded (2 ^ a * 3 ^ b) 4 ↔ ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 3) := by
  constructor
  · intro hz
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      exact not_zarembaBounded_six_four (by simpa using hz)
    · rintro ⟨rfl, rfl⟩
      exact not_zarembaBounded_54_four (by simpa using hz)
  · rintro ⟨h11, h13⟩
    exact zarembaBounded_two_pow_mul_three_pow_four_cone hab hcone h11 h13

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

theorem hensley_four_zaremba_composite_powers_proof : HensleyFourZarembaCompositePowers :=
  ⟨fun _ hn => zarembaBounded_six_pow_four_iff hn,
   fun _ hn => zarembaBounded_ten_pow_four hn,
   zarembaBounded_two_mul_ten_pow_four,
   fun _ hn => zarembaBounded_twelve_pow_four hn,
   fun _ hn => zarembaBounded_eighteen_pow_four hn,
   fun _ hn => zarembaBounded_twenty_pow_four hn,
   not_zarembaBounded_216_three,
   not_zarembaBounded_twenty_three⟩

end TruthMines.Results.ZarembaFourPowers
