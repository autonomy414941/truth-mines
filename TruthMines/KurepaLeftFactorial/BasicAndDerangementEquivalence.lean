import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Kurepa's Left Factorial Function, `2`-Adic Structure, and Universal Derangement Equivalence

In 1971, Đuro Kurepa (*On the left factorial function `!n`*, Math. Balkanica **1** (1971), 147–153)
introduced the **left factorial**
`!n = ∑_{k = 0}^{n - 1} k!`
and posed his celebrated open conjecture:
* **GCD formulation**: `gcd(!n, n!) = 2` for every integer `n ≥ 2`;
* **Non-divisibility formulation**: `n ∤ !n` for every integer `n > 2`;
* **Odd-prime formulation**: `p ∤ !p` for every odd prime `p`.

Computational searches by Andrejić and Tatarević (*Searching for a counterexample to Kurepa's
conjecture*, Math. Comp. **85** (2016), 3061–3068, `arXiv:1409.0800`) have verified `p ∤ !p` for all
odd primes `p < 2^{34}`, yet the conjecture remains completely open.

This module establishes the foundational arithmetic reductions and universal combinatorial bridge
to Mathlib's derangement numbers `numDerangements`:

1. **Tail-truncation invariance and exact `2`-adic valuation**:
   - `exists_leftFactorial_eq_add_factorial_mul`: for `m ≤ n`, `!n = !m + m! · t` for some `t : ℕ`;
   - `two_dvd_leftFactorial` & `leftFactorial_mod_four_eq_two`: `!n` is even for `n ≥ 2`, satisfies
     `!n ≡ 2 (mod 4)` for every `n ≥ 4`, and satisfies `4 ∣ !n ↔ n = 3` (`n ≥ 2`);
   - `not_four_dvd_gcd_leftFactorial_factorial`: `4 ∤ gcd(!n, n!)` for **every** `n : ℕ`;
   - `dvd_leftFactorial_iff_of_le`: for `1 ≤ d ≤ n`, `d ∣ !n ↔ d ∣ !d`.

2. **Pointwise GCD criterion and unconditional equivalence of Kurepa's three classical forms**:
   - `gcd_leftFactorial_factorial_eq_two_iff`: for each individual `n ≥ 2`,
     `gcd(!n, n!) = 2 ↔ ∀ p, Nat.Prime p → 3 ≤ p → p ≤ n → ¬ (p ∣ !p)`;
   - `kurepa_gcd_iff_odd_prime` & `kurepa_non_divisibility_iff_odd_prime`: unconditional equivalence
     `KurepaGcdConjecture ↔ KurepaNonDivisibilityConjecture ↔ KurepaOddPrimeConjecture`.

3. **Universal Horner–Derangement congruence (valid for all `n ≥ 1`, prime or composite)**:
   - Without appealing to Wilson's theorem or primality, Horner factoring of `!n` yields an exact
     `ℕ` recurrence whose reduction in `ZMod n` coincides term-by-term with the signed derangement
     recurrence `(-1)^m D_m`:
     `(!n : ZMod n) = (-1)^(n - 1) * (numDerangements (n - 1) : ZMod n)` for **every** `n ≥ 1`;
   - Consequently, `n ∣ !n ↔ n ∣ numDerangements (n - 1)` for every `n ≥ 1`, and for every odd `n`
     (in particular every odd prime `p`), `!n % n = numDerangements (n - 1) % n`, proving
     `KurepaOddPrimeConjecture ↔ KurepaDerangementConjecture`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KurepaLeftFactorial

/-! ## Section 1: Definition, Small Values, and Tail-Truncation Divisibility -/

/-- Kurepa's left factorial `!n = ∑_{k = 0}^{n - 1} k!` (Kurepa 1971). -/
def leftFactorial (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.factorial k

@[simp]
theorem leftFactorial_zero : leftFactorial 0 = 0 := rfl

theorem leftFactorial_succ (n : ℕ) :
    leftFactorial (n + 1) = leftFactorial n + Nat.factorial n := by
  unfold leftFactorial
  exact Finset.sum_range_succ Nat.factorial n

@[simp]
theorem leftFactorial_one : leftFactorial 1 = 1 := by
  rw [leftFactorial_succ, leftFactorial_zero]
  rfl

@[simp]
theorem leftFactorial_two : leftFactorial 2 = 2 := by
  rw [leftFactorial_succ, leftFactorial_one]
  rfl

@[simp]
theorem leftFactorial_three : leftFactorial 3 = 4 := by
  rw [leftFactorial_succ, leftFactorial_two]
  rfl

@[simp]
theorem leftFactorial_four : leftFactorial 4 = 10 := by
  rw [leftFactorial_succ, leftFactorial_three]
  rfl

@[simp]
theorem leftFactorial_five : leftFactorial 5 = 34 := by
  rw [leftFactorial_succ, leftFactorial_four]
  rfl

/-- Every tail `∑_{k = m}^{m + d - 1} k!` of the left factorial is a multiple of `m!`. -/
theorem exists_leftFactorial_add_eq (m d : ℕ) :
    ∃ t : ℕ, leftFactorial (m + d) = leftFactorial m + Nat.factorial m * t := by
  induction d with
  | zero =>
    exact ⟨0, by simp⟩
  | succ d ih =>
    rcases ih with ⟨t, ht⟩
    rcases Nat.factorial_dvd_factorial (Nat.le_add_right m d) with ⟨q, hq⟩
    refine ⟨t + q, ?_⟩
    rw [← Nat.add_assoc, leftFactorial_succ, ht, hq]
    ring

/-- For `m ≤ n`, `!n - !m` is an integer multiple of `m!`: `!n = !m + m! · t`. -/
theorem exists_leftFactorial_eq_add_factorial_mul {m n : ℕ} (hmn : m ≤ n) :
    ∃ t : ℕ, leftFactorial n = leftFactorial m + Nat.factorial m * t := by
  have h := exists_leftFactorial_add_eq m (n - m)
  rwa [Nat.add_sub_of_le hmn] at h

/-- For every `n ≥ 2`, `!n` is even (`2 ∣ !n`). -/
theorem two_dvd_leftFactorial {n : ℕ} (hn : 2 ≤ n) : 2 ∣ leftFactorial n := by
  rcases exists_leftFactorial_eq_add_factorial_mul hn with ⟨t, ht⟩
  refine ⟨1 + t, ?_⟩
  rw [ht, leftFactorial_two]
  have hf2 : Nat.factorial 2 = 2 := rfl
  rw [hf2]
  ring

/-- For every `n ≥ 4`, `!n ≡ 2 (mod 4)`, so the `2`-adic valuation of `!n` stabilizes at `1`. -/
theorem leftFactorial_mod_four_eq_two {n : ℕ} (hn : 4 ≤ n) :
    leftFactorial n % 4 = 2 := by
  rcases exists_leftFactorial_eq_add_factorial_mul hn with ⟨t, ht⟩
  have hf4 : Nat.factorial 4 = 24 := rfl
  rw [ht, leftFactorial_four, hf4]
  omega

/-- Among all integers `n ≥ 2`, `!n` is divisible by `4` if and only if `n = 3` (`!3 = 4`). -/
theorem four_dvd_leftFactorial_iff {n : ℕ} (hn : 2 ≤ n) :
    4 ∣ leftFactorial n ↔ n = 3 := by
  by_cases hn4 : 4 ≤ n
  · have hmod := leftFactorial_mod_four_eq_two hn4
    omega
  · rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;> simp

/-- `4` never divides `gcd(!n, n!)` for any natural number `n` (`n ≤ 3` fails on `n!`; `n ≥ 4`
fails on `!n ≡ 2 (mod 4)`). -/
theorem not_four_dvd_gcd_leftFactorial_factorial (n : ℕ) :
    ¬ (4 ∣ Nat.gcd (leftFactorial n) (Nat.factorial n)) := by
  intro hdvd
  by_cases hn4 : 4 ≤ n
  · have h1 : 4 ∣ leftFactorial n := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
    have hmod := leftFactorial_mod_four_eq_two hn4
    omega
  · have h2 : 4 ∣ Nat.factorial n := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
      exact absurd h2 (by decide)

/-- Tail-truncation congruence: for `1 ≤ d ≤ n`, `!n ≡ !d (mod d)`. -/
theorem leftFactorial_zmod_eq_of_le {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (leftFactorial n : ZMod d) = (leftFactorial d : ZMod d) := by
  rcases exists_leftFactorial_eq_add_factorial_mul hdn with ⟨t, ht⟩
  have hdvd : d ∣ Nat.factorial d := Nat.dvd_factorial (by omega) le_rfl
  have hz : ((Nat.factorial d : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  rw [ht, Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero]

/-- Tail-truncation divisibility invariance: for `1 ≤ d ≤ n`, `d ∣ !n ↔ d ∣ !d`. -/
theorem dvd_leftFactorial_iff_of_le {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    d ∣ leftFactorial n ↔ d ∣ leftFactorial d := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, leftFactorial_zmod_eq_of_le hd hdn]

/-! ## Section 2: Classical Formulations of Kurepa's Conjecture and Unconditional Equivalence -/

/-- **Kurepa's Left Factorial Conjecture (GCD Formulation, 1971)**:
`gcd(!n, n!) = 2` for every integer `n ≥ 2`. -/
def KurepaGcdConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → Nat.gcd (leftFactorial n) (Nat.factorial n) = 2

/-- **Kurepa's Left Factorial Conjecture (Non-Divisibility Formulation, 1971)**:
`n ∤ !n` for every integer `n > 2`. -/
def KurepaNonDivisibilityConjecture : Prop :=
  ∀ n : ℕ, 2 < n → ¬ (n ∣ leftFactorial n)

/-- **Kurepa's Left Factorial Conjecture (Odd-Prime Formulation, 1971)**:
`p ∤ !p` for every odd prime `p` (`p ≥ 3`). -/
def KurepaOddPrimeConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬ (p ∣ leftFactorial p)

/-- **Kurepa's Left Factorial Conjecture (Derangement Formulation)**:
`p ∤ D_{p - 1}` for every odd prime `p`, where `D_m = numDerangements m` counts fixed-point-free
permutations of an `m`-element set. -/
def KurepaDerangementConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 ≤ p → ¬ (p ∣ numDerangements (p - 1))

/-- Pointwise local-to-global GCD criterion: for each individual `n ≥ 2`, `gcd(!n, n!) = 2` holds
if and only if no odd prime `p ≤ n` divides `!p`. -/
theorem gcd_leftFactorial_factorial_eq_two_iff {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (leftFactorial n) (Nat.factorial n) = 2 ↔
      ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ n → ¬ (p ∣ leftFactorial p) := by
  constructor
  · intro hg p hp hp3 hpn hp_dvd
    have hdvd_n : p ∣ leftFactorial n := (dvd_leftFactorial_iff_of_le (by omega) hpn).2 hp_dvd
    have hdvd_fact : p ∣ Nat.factorial n := Nat.dvd_factorial (by omega) hpn
    have hdvd_gcd : p ∣ Nat.gcd (leftFactorial n) (Nat.factorial n) :=
      Nat.dvd_gcd hdvd_n hdvd_fact
    rw [hg] at hdvd_gcd
    have hp_le_two : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd_gcd
    omega
  · intro hno
    have h2_left : 2 ∣ leftFactorial n := two_dvd_leftFactorial hn
    have h2_right : 2 ∣ Nat.factorial n := Nat.dvd_factorial (by decide) hn
    have h2_gcd : 2 ∣ Nat.gcd (leftFactorial n) (Nat.factorial n) :=
      Nat.dvd_gcd h2_left h2_right
    rcases h2_gcd with ⟨m, hm_eq⟩
    have hg_pos : 0 < Nat.gcd (leftFactorial n) (Nat.factorial n) :=
      Nat.gcd_pos_of_pos_right (leftFactorial n) (Nat.factorial_pos n)
    have hm_pos : 1 ≤ m := by omega
    by_cases hm1 : m = 1
    · omega
    · exfalso
      let p : ℕ := Nat.minFac m
      have hp : Nat.Prime p := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_ne_two : p ≠ 2 := by
        intro hp2
        rw [hp2] at hpm
        rcases hpm with ⟨k, hk⟩
        have h4 : 4 ∣ Nat.gcd (leftFactorial n) (Nat.factorial n) := ⟨k, by omega⟩
        exact not_four_dvd_gcd_leftFactorial_factorial n h4
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hpg : p ∣ Nat.gcd (leftFactorial n) (Nat.factorial n) := by
        rw [hm_eq]
        exact dvd_mul_of_dvd_right hpm 2
      have hp_left : p ∣ leftFactorial n := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hp_fact : p ∣ Nat.factorial n := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hpn : p ≤ n := (hp.dvd_factorial).1 hp_fact
      have hp_p : p ∣ leftFactorial p := (dvd_leftFactorial_iff_of_le (by omega) hpn).1 hp_left
      exact hno p hp hp3 hpn hp_p

/-- Every integer `n ≥ 3` is either divisible by `4` (with `n ≥ 4`) or divisible by an odd prime. -/
private theorem four_dvd_or_exists_odd_prime_dvd {n : ℕ} (hn : 3 ≤ n) :
    (4 ≤ n ∧ 4 ∣ n) ∨ ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · have hm2 : 2 ≤ m := by omega
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd_m
    · left
      exact ⟨by omega, ⟨k, by ring⟩⟩
    · right
      have hm1 : m ≠ 1 := by omega
      refine ⟨Nat.minFac m, Nat.minFac_prime hm1, ?_, ?_⟩
      · have hp2 : 2 ≤ Nat.minFac m := (Nat.minFac_prime hm1).two_le
        have hne2 : Nat.minFac m ≠ 2 := by
          intro h2
          rcases hodd_m with ⟨k, hk⟩
          have hd : 2 ∣ m := h2 ▸ Nat.minFac_dvd m
          omega
        omega
      · exact dvd_trans (Nat.minFac_dvd m) ⟨2, by ring⟩
  · right
    have hn1 : n ≠ 1 := by omega
    refine ⟨Nat.minFac n, Nat.minFac_prime hn1, ?_, Nat.minFac_dvd n⟩
    have hp2 : 2 ≤ Nat.minFac n := (Nat.minFac_prime hn1).two_le
    have hne2 : Nat.minFac n ≠ 2 := by
      intro h2
      rcases hodd with ⟨k, hk⟩
      have hd : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
      omega
    omega

/-- Unconditional equivalence of the GCD formulation and the odd-prime formulation. -/
theorem kurepa_gcd_iff_odd_prime :
    KurepaGcdConjecture ↔ KurepaOddPrimeConjecture := by
  constructor
  · intro hgcd p hp hp3
    have h := (gcd_leftFactorial_factorial_eq_two_iff (n := p) (by omega)).1 (hgcd p (by omega))
    exact h p hp hp3 le_rfl
  · intro hodd n hn
    exact (gcd_leftFactorial_factorial_eq_two_iff hn).2
      (fun p hp hp3 _ => hodd p hp hp3)

/-- Unconditional equivalence of the non-divisibility formulation (`n ∤ !n` for all `n > 2`) and
the odd-prime formulation (`p ∤ !p` for all odd primes `p`). -/
theorem kurepa_non_divisibility_iff_odd_prime :
    KurepaNonDivisibilityConjecture ↔ KurepaOddPrimeConjecture := by
  constructor
  · intro hnd p hp hp3
    exact hnd p (by omega)
  · intro hodd n hn hn_dvd
    rcases four_dvd_or_exists_odd_prime_dvd (by omega : 3 ≤ n) with ⟨hn4, h4n⟩ | ⟨p, hp, hp3, hpn_dvd⟩
    · have h4_lf : 4 ∣ leftFactorial n := dvd_trans h4n hn_dvd
      have hmod := leftFactorial_mod_four_eq_two hn4
      omega
    · have hpn : p ≤ n := Nat.le_of_dvd (by omega) hpn_dvd
      have hp_lf : p ∣ leftFactorial n := dvd_trans hpn_dvd hn_dvd
      have hp_p : p ∣ leftFactorial p := (dvd_leftFactorial_iff_of_le (by omega) hpn).1 hp_lf
      exact hodd p hp hp3 hp_p

/-! ## Section 3: Universal Horner–Derangement Congruence (All `n ≥ 1`, Prime or Composite) -/

/-- Auxiliary Horner accumulator for `!n = 0! (1 + 1 (1 + 2 (1 + ⋯ + (n - 1))))`. -/
def hornerFact (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => 1 + (n - 1 - m) * hornerFact n m

/-- Exact `ℕ` Horner identity: for `a + m + 1 = n`,
`a! · hornerFact n m = ∑_{j = 0}^m (a + j)!`. -/
theorem factorial_mul_hornerFact (n m : ℕ) :
    ∀ a : ℕ, a + m + 1 = n →
      Nat.factorial a * hornerFact n m = ∑ j ∈ Finset.range (m + 1), Nat.factorial (a + j) := by
  induction m with
  | zero =>
    intro a _
    simp [hornerFact]
  | succ m ih =>
    intro a ha
    have hsub : n - 1 - m = a + 1 := by omega
    have ih' := ih (a + 1) (by omega)
    rw [hornerFact, hsub]
    calc
      Nat.factorial a * (1 + (a + 1) * hornerFact n m)
          = Nat.factorial a + ((a + 1) * Nat.factorial a) * hornerFact n m := by ring
      _ = Nat.factorial a + Nat.factorial (a + 1) * hornerFact n m := by
            rw [Nat.factorial_succ]
      _ = Nat.factorial (a + 0) + ∑ j ∈ Finset.range (m + 1), Nat.factorial (a + 1 + j) :=
            congrArg (Nat.factorial a + ·) ih'
      _ = Nat.factorial (a + 0) + ∑ j ∈ Finset.range (m + 1), Nat.factorial (a + (j + 1)) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.add_assoc, Nat.add_comm 1 j]
      _ = ∑ j ∈ Finset.range (m + 2), Nat.factorial (a + j) := by
            rw [Finset.sum_range_succ' (fun j => Nat.factorial (a + j)) (m + 1), add_comm]

/-- Evaluating the Horner recurrence at `m = n - 1` recovers `!n` identically in `ℕ`. -/
theorem hornerFact_pred_eq_leftFactorial {n : ℕ} (hn : 1 ≤ n) :
    hornerFact n (n - 1) = leftFactorial n := by
  have h := factorial_mul_hornerFact n (n - 1) 0 (by omega)
  have hsub : n - 1 + 1 = n := by omega
  rw [Nat.factorial_zero, one_mul, hsub] at h
  simpa [leftFactorial] using h

/-- Stepwise `ZMod n` comparison between `hornerFact n m` and `(-1)^m * numDerangements m`. -/
private theorem hornerFact_zmod_eq_signed_numDerangements (n : ℕ) :
    ∀ m : ℕ, m + 1 ≤ n →
      (hornerFact n m : ZMod n) = (-1 : ZMod n) ^ m * (numDerangements m : ZMod n) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [hornerFact]
  | succ m ih =>
    intro hm
    have ih_m : (hornerFact n m : ZMod n) = (-1 : ZMod n) ^ m * (numDerangements m : ZMod n) :=
      ih (by omega)
    have hsum_nat : (n - 1 - m) + (m + 1) = n := by omega
    have hsum_zmod : ((n - 1 - m : ℕ) : ZMod n) + ((m + 1 : ℕ) : ZMod n) = 0 := by
      rw [← Nat.cast_add, hsum_nat, ZMod.natCast_self]
    have hcoeff : ((n - 1 - m : ℕ) : ZMod n) = -((m + 1 : ℕ) : ZMod n) :=
      eq_neg_of_add_eq_zero_left hsum_zmod
    have hder_int := congrArg (Int.cast : ℤ → ZMod n) (numDerangements_succ m)
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_one,
      Int.cast_pow, Int.cast_neg] at hder_int
    have hpow_sq : (-1 : ZMod n) ^ m * (-1 : ZMod n) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hornerFact, Nat.cast_add, Nat.cast_one, Nat.cast_mul, hcoeff, ih_m]
    have hcast_m1 : ((m + 1 : ℕ) : ZMod n) = (m : ZMod n) + 1 := by push_cast; ring
    rw [hcast_m1, hder_int, pow_succ]
    calc
      (1 : ZMod n) + -((m : ZMod n) + 1) * ((-1 : ZMod n) ^ m * (numDerangements m : ZMod n))
          = (-1 : ZMod n) ^ m * (-1 : ZMod n) ^ m -
              ((m : ZMod n) + 1) * (-1 : ZMod n) ^ m * (numDerangements m : ZMod n) := by
            rw [hpow_sq]
            ring
      _ = ((-1 : ZMod n) ^ m * (-1 : ZMod n)) *
            (((m : ZMod n) + 1) * (numDerangements m : ZMod n) - (-1 : ZMod n) ^ m) := by
            ring

/-- **Universal Horner–Derangement Congruence**:
For **every** integer `n ≥ 1` (whether prime or composite, without Wilson's theorem),
`!n ≡ (-1)^{n - 1} D_{n - 1} (mod n)`. -/
theorem leftFactorial_zmod_eq_signed_numDerangements {n : ℕ} (hn : 1 ≤ n) :
    (leftFactorial n : ZMod n) =
      (-1 : ZMod n) ^ (n - 1) * (numDerangements (n - 1) : ZMod n) := by
  rw [← hornerFact_pred_eq_leftFactorial hn]
  exact hornerFact_zmod_eq_signed_numDerangements n (n - 1) (by omega)

/-- For **every** integer `n ≥ 1` (prime or composite), `n` divides `!n` if and only if `n` divides
the derangement number `D_{n - 1} = numDerangements (n - 1)`. -/
theorem dvd_leftFactorial_iff_dvd_numDerangements {n : ℕ} (hn : 1 ≤ n) :
    n ∣ leftFactorial n ↔ n ∣ numDerangements (n - 1) := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
    leftFactorial_zmod_eq_signed_numDerangements hn]
  constructor
  · intro h
    have hmul := congrArg (fun x : ZMod n => (-1 : ZMod n) ^ (n - 1) * x) h
    have hpow_sq : (-1 : ZMod n) ^ (n - 1) * (-1 : ZMod n) ^ (n - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    simpa [← mul_assoc, hpow_sq] using hmul
  · intro h
    rw [h, mul_zero]

/-- For every odd positive integer `n` (in particular every odd prime `p`),
`(!n : ZMod n) = (numDerangements (n - 1) : ZMod n)`. -/
theorem leftFactorial_zmod_eq_numDerangements_of_odd {n : ℕ} (hodd : Odd n) :
    (leftFactorial n : ZMod n) = (numDerangements (n - 1) : ZMod n) := by
  rcases hodd with ⟨k, rfl⟩
  have hn : 1 ≤ 2 * k + 1 := by omega
  rw [leftFactorial_zmod_eq_signed_numDerangements hn]
  have heven : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
  rw [heven.neg_one_pow, one_mul]

/-- Unconditional equivalence between Kurepa's odd-prime conjecture and the derangement
non-divisibility conjecture `p ∤ D_{p - 1}` for all odd primes `p`. -/
theorem kurepa_odd_prime_iff_derangement :
    KurepaOddPrimeConjecture ↔ KurepaDerangementConjecture := by
  constructor
  · intro h p hp hp3
    rw [← dvd_leftFactorial_iff_dvd_numDerangements (by omega)]
    exact h p hp hp3
  · intro h p hp hp3
    rw [dvd_leftFactorial_iff_dvd_numDerangements (by omega)]
    exact h p hp hp3

end TruthMines.KurepaLeftFactorial
