import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# The Feit–Thompson Divisibility Conjecture: Exponential Dominance and One-Quadrant Reduction

In their 1962 *PNAS* announcement (*A solvability criterion for finite groups and some consequences*,
Proc. Nat. Acad. Sci. U.S.A. **48** (1962), 968–970) and their 1963 Odd Order Theorem monograph
(*Solvability of groups of odd order*, Pacific J. Math. **13** (1963), 775–1029), Walter Feit and
John G. Thompson posed the **Feit–Thompson Conjecture**:

For all distinct primes `p ≠ q`, the prime-exponent repunit quotient
`Φ_q(p) = (p^q - 1) / (p - 1)` never divides `Φ_p(q) = (q^p - 1) / (q - 1)`.

A proof of this conjecture would bypass the entire Chapter VI generator-and-relations analysis of
maximal subgroups of minimal simple groups of odd order.

This module establishes the exact size inequalities, small-prime cases (`p = 2` and `q = 2`),
unconditional diagonal Goormaghtigh exclusion (`Φ_q(p) ≠ Φ_p(q)` for all distinct primes `p ≠ q`),
and the non-weakening one-quadrant reduction of the full two-sided conjecture to strictly ordered
odd primes `3 ≤ q < p`:

1. **Pure-`ℕ` exponential dominance (`pow_lt_pow_of_three_le_lt` &
   `feitThompsonQuotient_lt_of_three_le_lt`)**:
   Without appealing to real logarithms or analysis, binomial `2`-power bounding proves
   `(b + 1)^n < 3 · b^n` whenever `1 ≤ n ≤ b`, yielding `b^a < a^b` and
   `(b^a - 1) / (b - 1) < (a^b - 1) / (a - 1)` for **all** integers `3 ≤ a < b`.
2. **Unconditional elimination of `p = 2`, `q = 2`, and `3 ≤ p < q`**:
   - `not_feitThompson_dvd_two_left`: `(2^q - 1) / (2 - 1) > (q^2 - 1) / (q - 1)` for `q ≥ 3`;
   - `not_feitThompson_dvd_two_right`: `2 ∣ (p + 1)` whereas `2^p - 1` is odd for odd `p ≥ 3`;
   - `not_feitThompson_dvd_of_three_le_lt`: `Φ_q(p) > Φ_p(q) > 0` for all `3 ≤ p < q`.
3. **Diagonal Goormaghtigh exclusion (`feitThompsonQuotient_ne_of_prime_ne`)** and **equivalent
   one-quadrant reduction (`feit_thompson_iff_ordered_odd_primes`)**:
   `FeitThompsonConjecture ↔ ∀ p q, Nat.Prime p → Nat.Prime q → 3 ≤ q → q < p → ¬ (Φ_q(p) ∣ Φ_p(q))`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.FeitThompsonDivisibility

/-! ## Section 1: Prime-Exponent Repunit Quotients and Geometric Sums -/

/-- The Feit–Thompson repunit quotient `Φ_q(p) = (p^q - 1) / (p - 1)`. -/
def feitThompsonQuotient (p q : ℕ) : ℕ :=
  (p ^ q - 1) / (p - 1)

/-- Exact `ℕ` geometric series product `(∑_{j = 0}^{q - 1} p^j) * (p - 1) = p^q - 1` for `p ≥ 1`. -/
theorem geom_sum_mul_pred {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    (∑ j ∈ Finset.range q, p ^ j) * (p - 1) = p ^ q - 1 := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    have h1 : 1 ≤ p ^ q := Nat.one_le_pow q p hp
    have h2 : p ^ q ≤ p ^ (q + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right (p ^ q) hp
    omega

/-- For `p ≥ 2`, `feitThompsonQuotient p q = ∑_{j = 0}^{q - 1} p^j`. -/
theorem feitThompsonQuotient_eq_geom_sum {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    feitThompsonQuotient p q = ∑ j ∈ Finset.range q, p ^ j := by
  unfold feitThompsonQuotient
  rw [← geom_sum_mul_pred (by omega : 1 ≤ p) q]
  exact Nat.mul_div_cancel _ (by omega : 0 < p - 1)

/-- Exact multiplicative identity `Φ_q(p) * (p - 1) = p^q - 1` for `p ≥ 2`. -/
theorem feitThompsonQuotient_mul_pred {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    feitThompsonQuotient p q * (p - 1) = p ^ q - 1 := by
  rw [feitThompsonQuotient_eq_geom_sum hp q]
  exact geom_sum_mul_pred (by omega) q

/-- In particular, `Φ_q(p)` divides `p^q - 1` whenever `p ≥ 2`. -/
theorem feitThompsonQuotient_dvd_pow_sub_one {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    feitThompsonQuotient p q ∣ p ^ q - 1 :=
  ⟨p - 1, (feitThompsonQuotient_mul_pred hp q).symm⟩

@[simp]
theorem feitThompsonQuotient_two_left (q : ℕ) :
    feitThompsonQuotient 2 q = 2 ^ q - 1 := by
  simp [feitThompsonQuotient]

theorem feitThompsonQuotient_two_right {p : ℕ} (hp : 2 ≤ p) :
    feitThompsonQuotient p 2 = p + 1 := by
  rw [feitThompsonQuotient_eq_geom_sum hp 2, Finset.sum_range_succ, Finset.sum_range_one]
  ring

theorem feitThompsonQuotient_three_right {p : ℕ} (hp : 2 ≤ p) :
    feitThompsonQuotient p 3 = p ^ 2 + p + 1 := by
  rw [feitThompsonQuotient_eq_geom_sum hp 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

theorem feitThompsonQuotient_pos {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    0 < feitThompsonQuotient p q := by
  rw [feitThompsonQuotient_eq_geom_sum hp q]
  have hq_eq : q = (q - 1) + 1 := by omega
  rw [hq_eq, Finset.sum_range_succ' _ (q - 1)]
  simp only [pow_zero]
  omega

theorem odd_feitThompsonQuotient {p q : ℕ} (hp : 2 ≤ p) (hp_odd : Odd p) (hq_odd : Odd q) :
    Odd (feitThompsonQuotient p q) := by
  rw [feitThompsonQuotient_eq_geom_sum hp q]
  rcases hq_odd with ⟨m, rfl⟩
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have h1 : Odd (p ^ (2 * m + 1)) := hp_odd.pow
    have h2 : Odd (p ^ (2 * m + 1 + 1)) := hp_odd.pow
    exact ih.add_even (h1.add_odd h2)

/-! ## Section 2: Pure-`ℕ` Proof of Exponential Dominance `b^a < a^b` (`3 ≤ a < b`) -/

private theorem choose_succ_mul_two_pow_le_pow (n : ℕ) :
    ∀ k : ℕ, n.choose (k + 1) * 2 ^ k ≤ n ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      n.choose (k + 2) * 2 ^ (k + 1)
          = (n.choose (k + 2) * 2) * 2 ^ k := by
            rw [pow_succ']
            ring
      _ ≤ (n.choose (k + 2) * (k + 2)) * 2 ^ k :=
            Nat.mul_le_mul_right (2 ^ k) (Nat.mul_le_mul_left _ (by omega : 2 ≤ k + 2))
      _ = (n.choose (k + 1) * 2 ^ k) * (n - (k + 1)) := by
            rw [Nat.choose_succ_right_eq n (k + 1)]
            ring
      _ ≤ n ^ (k + 1) * n :=
            Nat.mul_le_mul ih (Nat.sub_le n (k + 1))
      _ = n ^ (k + 2) := by
            rw [← pow_succ]

private theorem sum_two_pow_reflect_add_one (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), 2 ^ (m - k)) + 1 = 2 ^ (m + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ' (fun k => 2 ^ (m + 1 - k)) (m + 1)]
    have hshift :
        ∑ k ∈ Finset.range (m + 1), 2 ^ (m + 1 - (k + 1)) =
          ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) :=
      Finset.sum_congr rfl fun k _ => congrArg (2 ^ ·) (Nat.succ_sub_succ_eq_sub m k)
    rw [hshift, Nat.sub_zero]
    calc
      (∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) + 2 ^ (m + 1)) + 1
          = ((∑ k ∈ Finset.range (m + 1), 2 ^ (m - k)) + 1) + 2 ^ (m + 1) := by ring
      _ = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [ih]
      _ = 2 ^ (m + 2) := by
            rw [pow_succ]
            ring

/-- Elementary pure-`ℕ` upper bound `(1 + 1 / b)^n < 3` in cleared form:
whenever `1 ≤ n ≤ b`, `(b + 1)^n < 3 · b^n`. -/
theorem succ_pow_lt_three_mul_pow {b n : ℕ} (hn : 1 ≤ n) (hnb : n ≤ b) :
    (b + 1) ^ n < 3 * b ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos_2m : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hpos_bm : 0 < b ^ (m + 1) := Nat.pow_pos (by omega)
  suffices hmul : 2 ^ m * (b + 1) ^ (m + 1) < 2 ^ m * (3 * b ^ (m + 1)) from
    (Nat.mul_lt_mul_left hpos_2m).1 hmul
  have hbinom :
      (b + 1) ^ (m + 1) =
        b ^ (m + 1) +
          ∑ k ∈ Finset.range (m + 1), b ^ (m - k) * (m + 1).choose (k + 1) := by
    have h1 : (b + 1) ^ (m + 1) = (1 + b) ^ (m + 1) := by ring
    rw [h1, add_pow 1 b (m + 1), Finset.sum_range_succ' _ (m + 1)]
    simp only [one_pow, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_id,
      mul_one, Nat.succ_sub_succ_eq_sub]
    rw [add_comm]
  rw [hbinom, mul_add, Finset.mul_sum]
  have hterm_le :
      ∑ k ∈ Finset.range (m + 1), 2 ^ m * (b ^ (m - k) * (m + 1).choose (k + 1)) ≤
        ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) * b ^ (m + 1) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have h2split : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have hbsplit : b ^ (m + 1) = b ^ (m - k) * b ^ (k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hchoose : (m + 1).choose (k + 1) * 2 ^ k ≤ b ^ (k + 1) :=
      le_trans (choose_succ_mul_two_pow_le_pow (m + 1) k) (Nat.pow_le_pow_left hnb (k + 1))
    calc
      2 ^ m * (b ^ (m - k) * (m + 1).choose (k + 1))
          = (2 ^ (m - k) * b ^ (m - k)) * ((m + 1).choose (k + 1) * 2 ^ k) := by
            rw [h2split]
            ring
      _ ≤ (2 ^ (m - k) * b ^ (m - k)) * b ^ (k + 1) :=
            Nat.mul_le_mul_left _ hchoose
      _ = 2 ^ (m - k) * b ^ (m + 1) := by
            rw [hbsplit]
            ring
  rw [← Finset.sum_mul] at hterm_le
  have hsum2 := sum_two_pow_reflect_add_one m
  have hlt_coeff :
      2 ^ m + (∑ k ∈ Finset.range (m + 1), 2 ^ (m - k)) < 2 ^ m * 3 := by
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
      rw [pow_succ']
    omega
  calc
    2 ^ m * b ^ (m + 1) +
        ∑ k ∈ Finset.range (m + 1), 2 ^ m * (b ^ (m - k) * (m + 1).choose (k + 1))
        ≤ 2 ^ m * b ^ (m + 1) +
            (∑ k ∈ Finset.range (m + 1), 2 ^ (m - k)) * b ^ (m + 1) :=
          Nat.add_le_add_left hterm_le _
    _ = (2 ^ m + ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k)) * b ^ (m + 1) := by ring
    _ < (2 ^ m * 3) * b ^ (m + 1) := (Nat.mul_lt_mul_right hpos_bm).2 hlt_coeff
    _ = 2 ^ m * (3 * b ^ (m + 1)) := by ring

/-- **Pure-`ℕ` Exponential Dominance**: for every pair of integers `3 ≤ a < b`, `b^a < a^b`. -/
theorem pow_lt_pow_of_three_le_lt {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    b ^ a < a ^ b := by
  have hab1 : a + 1 ≤ b := by omega
  induction b, hab1 using Nat.le_induction with
  | base =>
    calc
      (a + 1) ^ a < 3 * a ^ a := succ_pow_lt_three_mul_pow (by omega) le_rfl
      _ ≤ a * a ^ a := Nat.mul_le_mul_right (a ^ a) ha
      _ = a ^ (a + 1) := by rw [pow_succ']
  | succ b hge ih =>
    calc
      (b + 1) ^ a < 3 * b ^ a := succ_pow_lt_three_mul_pow (by omega) (by omega)
      _ ≤ a * b ^ a := Nat.mul_le_mul_right (b ^ a) ha
      _ < a * a ^ b := (Nat.mul_lt_mul_left (by omega : 0 < a)).2 (ih (by omega))
      _ = a ^ (b + 1) := by rw [pow_succ']

/-- For every pair of integers `3 ≤ a < b`,
`Φ_a(b) = (b^a - 1) / (b - 1) < (a^b - 1) / (a - 1) = Φ_b(a)`. -/
theorem feitThompsonQuotient_lt_of_three_le_lt {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    feitThompsonQuotient b a < feitThompsonQuotient a b := by
  have hpow : b ^ a < a ^ b := pow_lt_pow_of_three_le_lt ha hab
  have hba_pos : 1 ≤ b ^ a := Nat.one_le_pow a b (by omega)
  have hsub_lt : b ^ a - 1 < a ^ b - 1 := by omega
  rw [← feitThompsonQuotient_mul_pred (by omega) a,
    ← feitThompsonQuotient_mul_pred (by omega) b] at hsub_lt
  have hden_le :
      feitThompsonQuotient b a * (a - 1) ≤ feitThompsonQuotient b a * (b - 1) :=
    Nat.mul_le_mul_left _ (by omega : a - 1 ≤ b - 1)
  have hmul_lt :
      feitThompsonQuotient b a * (a - 1) < feitThompsonQuotient a b * (a - 1) :=
    lt_of_le_of_lt hden_le hsub_lt
  exact (Nat.mul_lt_mul_right (by omega : 0 < a - 1)).1 hmul_lt

/-! ## Section 3: Unconditional Small-Prime / Upper-Quadrant Cases and One-Quadrant Reduction -/

/-- **The Feit–Thompson Divisibility Conjecture (Feit & Thompson, 1962)**:
For all distinct primes `p ≠ q`, `(p^q - 1) / (p - 1)` does not divide `(q^p - 1) / (q - 1)`. -/
def FeitThompsonConjecture : Prop :=
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q →
    ¬ (feitThompsonQuotient p q ∣ feitThompsonQuotient q p)

/-- **Ordered Odd-Prime Feit–Thompson Conjecture (`3 ≤ q < p`)**:
For all odd primes `3 ≤ q < p`, `(p^q - 1) / (p - 1)` does not divide `(q^p - 1) / (q - 1)`. -/
def OrderedOddFeitThompsonConjecture : Prop :=
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 3 ≤ q → q < p →
    ¬ (feitThompsonQuotient p q ∣ feitThompsonQuotient q p)

private theorem add_two_lt_two_pow {q : ℕ} (hq : 3 ≤ q) : q + 2 < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hge ih =>
    have hpow : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by
      rw [pow_succ]
      ring
    omega

/-- Unconditional Feit–Thompson non-divisibility for `p = 2` and any integer `q ≥ 3`. -/
theorem not_feitThompson_dvd_two_left {q : ℕ} (hq : 3 ≤ q) :
    ¬ (feitThompsonQuotient 2 q ∣ feitThompsonQuotient q 2) := by
  intro hdvd
  rw [feitThompsonQuotient_two_left, feitThompsonQuotient_two_right (by omega)] at hdvd
  have hle : 2 ^ q - 1 ≤ q + 1 := Nat.le_of_dvd (by omega) hdvd
  have hlt : q + 2 < 2 ^ q := add_two_lt_two_pow hq
  omega

/-- Unconditional Feit–Thompson non-divisibility for `q = 2` and any odd integer `p ≥ 3`. -/
theorem not_feitThompson_dvd_two_right {p : ℕ} (hp : 3 ≤ p) (hp_odd : Odd p) :
    ¬ (feitThompsonQuotient p 2 ∣ feitThompsonQuotient 2 p) := by
  intro hdvd
  rw [feitThompsonQuotient_two_right (by omega), feitThompsonQuotient_two_left] at hdvd
  rcases hp_odd with ⟨k, rfl⟩
  have h2_dvd_p1 : 2 ∣ (2 * k + 1) + 1 := ⟨k + 1, by ring⟩
  have h2_dvd_mers : 2 ∣ 2 ^ (2 * k + 1) - 1 := dvd_trans h2_dvd_p1 hdvd
  have hpow_even : 2 ∣ 2 ^ (2 * k + 1) := ⟨2 ^ (2 * k), by rw [pow_succ']⟩
  have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ 2 (by decide)
  rcases h2_dvd_mers with ⟨u, hu⟩
  rcases hpow_even with ⟨v, hv⟩
  omega

/-- Unconditional Feit–Thompson non-divisibility across the entire upper quadrant `3 ≤ p < q`. -/
theorem not_feitThompson_dvd_of_three_le_lt {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) :
    ¬ (feitThompsonQuotient p q ∣ feitThompsonQuotient q p) := by
  intro hdvd
  have hlt : feitThompsonQuotient q p < feitThompsonQuotient p q :=
    feitThompsonQuotient_lt_of_three_le_lt hp hpq
  have hpos : 0 < feitThompsonQuotient q p :=
    feitThompsonQuotient_pos (by omega) (by omega)
  have hle : feitThompsonQuotient p q ≤ feitThompsonQuotient q p :=
    Nat.le_of_dvd hpos hdvd
  omega

/-- **Unconditional Diagonal Goormaghtigh Non-Equality**:
For all distinct primes `p ≠ q`, `(p^q - 1) / (p - 1) ≠ (q^p - 1) / (q - 1)`. -/
theorem feitThompsonQuotient_ne_of_prime_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) :
    feitThompsonQuotient p q ≠ feitThompsonQuotient q p := by
  intro heq
  have hdvd : feitThompsonQuotient p q ∣ feitThompsonQuotient q p := by
    rw [heq]
  by_cases hp2 : p = 2
  · subst hp2
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    exact not_feitThompson_dvd_two_left hq3 hdvd
  · by_cases hq2 : q = 2
    · subst hq2
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      exact not_feitThompson_dvd_two_right hp3 (hp.odd_of_ne_two hp2) hdvd
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hq3 : 3 ≤ q := by
        have := hq.two_le
        omega
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact not_feitThompson_dvd_of_three_le_lt hp3 hlt hdvd
      · exact hne rfl
      · have hdvd' : feitThompsonQuotient q p ∣ feitThompsonQuotient p q := by
          rw [heq]
        exact not_feitThompson_dvd_of_three_le_lt hq3 hgt hdvd'

/-- **Exact One-Quadrant Equivalence**:
The full two-sided Feit–Thompson conjecture for all distinct primes `p ≠ q` is unconditionally
equivalent to the ordered odd-prime conjecture for `3 ≤ q < p`. -/
theorem feit_thompson_iff_ordered_odd_primes :
    FeitThompsonConjecture ↔ OrderedOddFeitThompsonConjecture := by
  constructor
  · intro h p q hp hq _ hlt
    exact h p q hp hq (by omega)
  · intro h p q hp hq hne
    by_cases hp2 : p = 2
    · subst hp2
      have hq3 : 3 ≤ q := by
        have := hq.two_le
        omega
      exact not_feitThompson_dvd_two_left hq3
    · by_cases hq2 : q = 2
      · subst hq2
        have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        exact not_feitThompson_dvd_two_right hp3 (hp.odd_of_ne_two hp2)
      · have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hq3 : 3 ≤ q := by
          have := hq.two_le
          omega
        rcases lt_trichotomy p q with hlt | rfl | hgt
        · exact not_feitThompson_dvd_of_three_le_lt hp3 hlt
        · exact absurd rfl hne
        · exact h p q hp hq hq3 hgt

end TruthMines.FeitThompsonDivisibility
