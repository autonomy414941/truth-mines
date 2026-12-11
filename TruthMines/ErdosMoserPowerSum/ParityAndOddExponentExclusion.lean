import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Erdős–Moser Diophantine Power-Sum Conjecture: Small Exponents, All Odd Exponents, `2`-Adic Parity Exclusion, and `m ≡ 3 (mod 8)`

Around 1950 Paul Erdős conjectured in a letter to Leo Moser (*Scripta Math.* **19** (1953), 84–88)
that the Diophantine power-sum equation

$$S_k(m) := \sum_{j=1}^{m-1} j^k = m^k \qquad (m, k \in \mathbb{N},\; m \ge 1,\; k \ge 1)$$

has `(m, k) = (3, 1)` (`1 + 2 = 3`) as its **unique** solution.

This foundational module establishes in pure-kernel Lean 4:

1. **Exact Classifications at `k = 1`, `k = 2`, and Small `m ≤ 3`**:
   - `erdosMoserSolution_k_eq_one_iff`: `ErdosMoserSolution m 1 ↔ m = 3`.
   - `not_erdosMoserSolution_k_eq_two`: `¬ ErdosMoserSolution m 2` for all `m` (via
     `6 S_2(m) = (m - 1) m (2 m - 1)`).
   - `erdosMoserSolution_three_base_iff`: `ErdosMoserSolution 3 k ↔ k = 1`.

2. **Symmetric-Pairing Divisibility & Complete Unconditional Settlement of ALL Odd Exponents**:
   - `dvd_two_mul_powerSum_succ_of_odd`: for every odd exponent `r` and every `m : ℕ`,
     `(m + 1) ∣ 2 * S_r(m + 1)` via reflection `j ↦ m + 1 - j` in `ZMod (m + 1)`.
   - `erdosMoserSolution_odd_exp_iff`: for **every** odd `r`,
     `ErdosMoserSolution m r ↔ (m = 3 ∧ r = 1)` (since `S_r(m) = m^r` gives
     `(m + 1) ∣ 2 S_r(m + 1) = 4 m^r`, and `gcd(m + 1, m^r) = 1` forces `(m + 1) ∣ 4`).

3. **`2`-Adic Valuation Exclusion of ALL Even Bases `m` and `m ≡ 3 (mod 8)` Narrowing**:
   - `two_pow_not_dvd_powerSum_even`: for every `s ≥ 1`, `a ≥ 1`, and odd `v`,
     `2^a ∤ S_{2 s}(2^a v)` (proved by midpoint halving in `ZMod (2^(a + 1))`), ruling out all
     even `m`.
   - `nontrivial_erdosMoserSolution_even_exp_and_mod_eight`: every hypothetical solution
     `(m, k) ≠ (3, 1)` satisfies `Even k`, `4 ≤ k`, `Odd m`, `m % 8 = 3`, and `11 ≤ m`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ErdosMoserPowerSum

/-! ## Section 1: Power Sums `S_k(m)` and Basic Identities -/

/-- The Erdős–Moser power sum `S_k(m) := ∑_{j = 1}^{m - 1} j^k`. -/
def powerSum (k m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 m, j ^ k

/-- `(m, k)` is a positive-integer solution to the Erdős–Moser equation `∑_{j=1}^{m-1} j^k = m^k`. -/
def ErdosMoserSolution (m k : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ k ∧ powerSum k m = m ^ k

/-- **The Erdős–Moser Conjecture (Erdős ~1950; Moser 1953)**:
`∑_{j=1}^{m-1} j^k = m^k` holds in positive integers `(m, k)` if and only if `(m, k) = (3, 1)`. -/
def ErdosMoserConjecture : Prop :=
  ∀ m k : ℕ, ErdosMoserSolution m k ↔ (m = 3 ∧ k = 1)

/-- Restricted non-weakening remainder after settling `k = 1`, `k = 2`, all odd `k`, all even `m`,
and `m % 8 ≠ 3`: no pair `(m, k)` with `Even k`, `4 ≤ k`, and `m % 8 = 3` (`11 ≤ m`) satisfies
`S_k(m) = m^k`. -/
def RestrictedErdosMoserConjecture : Prop :=
  ∀ m k : ℕ, Even k → 4 ≤ k → m % 8 = 3 → 11 ≤ m → powerSum k m ≠ m ^ k

/-- For `k ≥ 1`, `0^k = 0`, so `S_k(m) = ∑_{j = 0}^{m - 1} j^k`. -/
theorem powerSum_eq_sum_range {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    powerSum k m = ∑ j ∈ Finset.range m, j ^ k := by
  dsimp [powerSum]
  cases m with
  | zero => simp
  | succ n =>
    have h0 : (0 : ℕ) ^ k = 0 := zero_pow (by omega)
    have hIco : Finset.Ico 1 (n + 1) = Finset.Ico 0 (n + 1) \ {0} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_singleton]
      omega
    have hrange : Finset.Ico 0 (n + 1) = Finset.range (n + 1) := Nat.Ico_zero_eq_range (n + 1)
    rw [hIco, hrange]
    have hsub : ({0} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro x hx
      rw [Finset.mem_singleton.1 hx]
      exact Finset.mem_range.2 (by omega)
    have hsplit := Finset.sum_sdiff (f := fun j => j ^ k) hsub
    rw [Finset.sum_singleton, h0, add_zero] at hsplit
    exact hsplit

/-- One-step recurrence `S_k(m + 1) = S_k(m) + m^k` for `k ≥ 1` and `m : ℕ`. -/
theorem powerSum_succ {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    powerSum k (m + 1) = powerSum k m + m ^ k := by
  rw [powerSum_eq_sum_range hk (m + 1), powerSum_eq_sum_range hk m, Finset.sum_range_succ]

/-- Shifted-index form `S_k(m + 1) = ∑_{j = 0}^{m - 1} (j + 1)^k` for `k ≥ 1`. -/
theorem powerSum_succ_eq_sum_range_succ {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    powerSum k (m + 1) = ∑ j ∈ Finset.range m, (j + 1) ^ k := by
  rw [powerSum_eq_sum_range hk (m + 1), Finset.sum_range_succ', zero_pow (by omega), add_zero]

@[simp]
theorem powerSum_zero_right (k : ℕ) : powerSum k 0 = 0 := by
  simp [powerSum]

@[simp]
theorem powerSum_one_right (k : ℕ) : powerSum k 1 = 0 := by
  simp [powerSum]

theorem powerSum_two_right (k : ℕ) : powerSum k 2 = 1 := by
  have h : Finset.Ico 1 2 = {1} := by decide
  simp [powerSum, h]

/-! ## Section 2: Small Bases, `k = 1`, and `k = 2` -/

theorem not_erdosMoserSolution_one (k : ℕ) : ¬ ErdosMoserSolution 1 k := by
  rintro ⟨_, _, hEq⟩
  rw [powerSum_one_right, one_pow] at hEq
  omega

theorem not_erdosMoserSolution_two (k : ℕ) : ¬ ErdosMoserSolution 2 k := by
  rintro ⟨_, hk, hEq⟩
  rw [powerSum_two_right] at hEq
  have h2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

/-- Gauss's linear formula `2 * S_1(m) = m * (m - 1)`. -/
theorem two_mul_powerSum_one (m : ℕ) : 2 * powerSum 1 m = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ le_rfl n, Nat.mul_add, ih]
    cases n with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel, pow_one]
      ring

/-- Complete classification at exponent `k = 1`: `ErdosMoserSolution m 1 ↔ m = 3`. -/
theorem erdosMoserSolution_k_eq_one_iff (m : ℕ) :
    ErdosMoserSolution m 1 ↔ m = 3 := by
  constructor
  · rintro ⟨hm, _, hEq⟩
    have h2 := two_mul_powerSum_one m
    rw [hEq, pow_one] at h2
    have hm_ne0 : m ≠ 0 := by omega
    have hcancel : 2 = m - 1 := Nat.mul_left_cancel (by omega : 0 < m) (by linarith)
    omega
  · rintro rfl
    refine ⟨by decide, by decide, ?_⟩
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    simp [powerSum, hIco]

/-- Faulhaber's quadratic formula `6 * S_2(m) = (m - 1) * m * (2 * m - 1)` for `m ≥ 1`. -/
theorem six_mul_powerSum_two {m : ℕ} (hm : 1 ≤ m) :
    6 * powerSum 2 m = (m - 1) * m * (2 * m - 1) := by
  rcases Nat.exists_eq_add_of_le hm with ⟨n, rfl⟩
  induction n with
  | zero => simp
  | succ t ih =>
    have h1 : 1 + (t + 1) = (1 + t) + 1 := by omega
    rw [h1, powerSum_succ (by decide) (1 + t), Nat.mul_add, ih (by omega)]
    have hsub1 : (1 + t) - 1 = t := by omega
    have hsub2 : 2 * (1 + t) - 1 = 2 * t + 1 := by omega
    have hsub3 : ((1 + t) + 1) - 1 = t + 1 := by omega
    have hsub4 : 2 * ((1 + t) + 1) - 1 = 2 * t + 3 := by omega
    rw [hsub1, hsub2, hsub3, hsub4]
    ring

/-- Unconditional settlement of `k = 2`: `S_2(m) ≠ m^2` for all positive integers `m`. -/
theorem not_erdosMoserSolution_k_eq_two (m : ℕ) : ¬ ErdosMoserSolution m 2 := by
  rintro ⟨hm, _, hEq⟩
  have h6 := six_mul_powerSum_two hm
  rw [hEq] at h6
  let n : ℕ := m - 1
  have hmn : m = n + 1 := by omega
  have h2m : 2 * m - 1 = 2 * n + 1 := by omega
  have hsub : m - 1 = n := rfl
  rw [hsub, h2m, hmn] at h6
  have hcancel : 6 * (n + 1) = n * (2 * n + 1) :=
    Nat.mul_left_cancel (by omega : 0 < n + 1) (by
      calc
        (n + 1) * (6 * (n + 1)) = 6 * (n + 1) ^ 2 := by ring
        _ = n * (n + 1) * (2 * n + 1) := h6
        _ = (n + 1) * (n * (2 * n + 1)) := by ring)
  by_cases hn3 : n ≤ 3
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with hn | hn | hn | hn <;> rw [hn] at hcancel <;> omega
  · nlinarith

private theorem one_add_two_pow_lt_three_pow : ∀ k : ℕ, 2 ≤ k → 1 + 2 ^ k < 3 ^ k := by
  intro k hk
  let n : ℕ := k - 2
  have hkn : k = n + 2 := by omega
  rw [hkn]
  induction n with
  | zero => decide
  | succ t ih =>
    have h2 : 2 ^ (t + 1 + 2) = 2 * 2 ^ (t + 2) := by
      rw [show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ]
      ring
    have h3 : 3 ^ (t + 1 + 2) = 3 * 3 ^ (t + 2) := by
      rw [show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ]
      ring
    omega

/-- Complete classification at base `m = 3`: `ErdosMoserSolution 3 k ↔ k = 1`. -/
theorem erdosMoserSolution_three_base_iff (k : ℕ) :
    ErdosMoserSolution 3 k ↔ k = 1 := by
  constructor
  · rintro ⟨_, hk, hEq⟩
    by_contra hne1
    have hk2 : 2 ≤ k := by omega
    have hps : powerSum k 3 = 1 + 2 ^ k := by
      rw [powerSum_succ hk 2, powerSum_two_right]
    rw [hps] at hEq
    have hlt := one_add_two_pow_lt_three_pow k hk2
    omega
  · rintro rfl
    exact (erdosMoserSolution_k_eq_one_iff 3).2 rfl

/-! ## Section 3: Symmetric Pairing and Complete Settlement of ALL Odd Exponents -/

/-- **Symmetric-Pairing Divisibility Lemma (`(m + 1) ∣ 2 * S_r(m + 1)` for Odd `r`)**:
For every odd exponent `r` and every `m : ℕ`, `(m + 1)` divides `2 * S_r(m + 1)`. -/
theorem dvd_two_mul_powerSum_succ_of_odd {r : ℕ} (hr : Odd r) (m : ℕ) :
    (m + 1) ∣ 2 * powerSum r (m + 1) := by
  have hr1 : 1 ≤ r := by
    rcases hr with ⟨u, rfl⟩
    omega
  rw [powerSum_succ_eq_sum_range_succ hr1 m]
  have hrefl := Finset.sum_range_reflect (fun x => (x + 1) ^ r) m
  have h2sum :
      2 * ∑ j ∈ Finset.range m, (j + 1) ^ r =
      ∑ j ∈ Finset.range m, ((j + 1) ^ r + (m - 1 - j + 1) ^ r) := by
    calc
      2 * ∑ j ∈ Finset.range m, (j + 1) ^ r
          = (∑ j ∈ Finset.range m, (j + 1) ^ r) +
              (∑ j ∈ Finset.range m, (j + 1) ^ r) := Nat.two_mul _
      _ = (∑ j ∈ Finset.range m, (j + 1) ^ r) +
              (∑ j ∈ Finset.range m, (m - 1 - j + 1) ^ r) := by rw [hrefl]
      _ = ∑ j ∈ Finset.range m, ((j + 1) ^ r + (m - 1 - j + 1) ^ r) :=
            (Finset.sum_add_distrib).symm
  rw [h2sum, ← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_lt : j < m := Finset.mem_range.1 hj
  have hsub_eq : m - 1 - j + 1 = m - j := by omega
  rw [hsub_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  have hneg : ((m - j : ℕ) : ZMod (m + 1)) = -((j + 1 : ℕ) : ZMod (m + 1)) := by
    have hsum_nat : (j + 1) + (m - j) = m + 1 := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod (m + 1)) hsum_nat
    rw [Nat.cast_add, ZMod.natCast_self] at hc
    exact eq_neg_of_add_eq_zero_right hc
  rw [hneg, hr.neg_pow]
  ring

/-- **Complete Unconditional Settlement of ALL Odd Exponents**:
For **every** odd exponent `r`, `ErdosMoserSolution m r ↔ (m = 3 ∧ r = 1)`. -/
theorem erdosMoserSolution_odd_exp_iff {m r : ℕ} (hr : Odd r) :
    ErdosMoserSolution m r ↔ (m = 3 ∧ r = 1) := by
  constructor
  · intro hsol
    rcases hsol with ⟨hm, hr1, hEq⟩
    have hdvd := dvd_two_mul_powerSum_succ_of_odd hr m
    rw [powerSum_succ hr1 m, hEq] at hdvd
    have h4 : 2 * (m ^ r + m ^ r) = 4 * m ^ r := by ring
    rw [h4] at hdvd
    have hcop_base : Nat.Coprime (m + 1) m := by
      let d := Nat.gcd (m + 1) m
      have hd1 : d ∣ m + 1 := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ m := Nat.gcd_dvd_right _ _
      rcases hd1 with ⟨u, hu⟩
      rcases hd2 with ⟨v, hv⟩
      have hd_one : d ∣ 1 := ⟨u - v, by
        rw [Nat.mul_sub_left_distrib, ← hu, ← hv]
        omega⟩
      exact Nat.eq_one_of_dvd_one hd_one
    have hcop_pow : Nat.Coprime (m + 1) (m ^ r) := hcop_base.pow_right r
    have hdvd4 : (m + 1) ∣ 4 := hcop_pow.dvd_of_dvd_mul_right hdvd
    have hle4 : m + 1 ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · exact absurd ⟨hm, hr1, hEq⟩ (not_erdosMoserSolution_one r)
    · exact absurd ⟨hm, hr1, hEq⟩ (not_erdosMoserSolution_two r)
    · exact ⟨rfl, (erdosMoserSolution_three_base_iff r).1 ⟨hm, hr1, hEq⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact (erdosMoserSolution_k_eq_one_iff 3).2 rfl

/-! ## Section 4: `2`-Adic Exclusion of All Even Bases `m` and `m ≡ 3 (mod 8)` Narrowing -/

/-- Parity invariance of power sums: for every `k ≥ 1` and `m : ℕ`,
`S_k(m) % 2 = S_1(m) % 2`. -/
theorem powerSum_mod_two_eq_powerSum_one {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    powerSum k m % 2 = powerSum 1 m % 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [powerSum_succ hk n, powerSum_succ le_rfl n]
    have hpow_mod : (n ^ k) % 2 = n % 2 := by
      rcases Nat.even_or_odd n with ⟨u, rfl⟩ | hn_odd
      · have hev : Even ((u + u) ^ k) := (Even.add_self u).pow_of_ne_zero (by omega)
        rcases hev with ⟨w, hw⟩
        omega
      · rcases hn_odd.pow (n := k) with ⟨w, hw⟩
        rcases hn_odd with ⟨u, hu⟩
        omega
    rw [Nat.add_mod, ih, hpow_mod, ← Nat.add_mod, pow_one]

/-- **`2`-Adic Halving Exclusion for Even Exponents**:
For every `s ≥ 1`, `a ≥ 1`, and odd `v`, `2^a` does **not** divide `S_{2 s}(2^a v)`. -/
theorem two_pow_not_dvd_powerSum_even {s : ℕ} (hs : 1 ≤ s) {v : ℕ} (hv : Odd v) :
    ∀ a : ℕ, 1 ≤ a → ¬ (2 ^ a ∣ powerSum (2 * s) (2 ^ a * v)) := by
  intro a ha
  rcases Nat.exists_eq_add_of_le ha with ⟨n, rfl⟩
  induction n with
  | zero =>
    simp only [Nat.add_zero, pow_one]
    have hp_mod := powerSum_mod_two_eq_powerSum_one (k := 2 * s) (by omega) (2 * v)
    have hv_pos : 1 ≤ v := by
      rcases hv with ⟨u, rfl⟩
      omega
    have h2ps1 := two_mul_powerSum_one (2 * v)
    have hps1 : powerSum 1 (2 * v) = v * (2 * v - 1) := by
      have hrhs : 2 * v * (2 * v - 1) = 2 * (v * (2 * v - 1)) := by ring
      omega
    have hodd1 : Odd (powerSum 1 (2 * v)) := by
      rw [hps1]
      exact hv.mul ⟨v - 1, by omega⟩
    rcases hodd1 with ⟨w, hw⟩
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    omega
  | succ m ih =>
    intro hdvd
    let a : ℕ := 1 + m
    have ha1 : 1 ≤ a := by omega
    have hexp : 1 + (m + 1) = a + 1 := by omega
    rw [hexp] at hdvd
    let t : ℕ := 2 ^ a * v
    have h2t : 2 ^ (a + 1) * v = t + t := by
      dsimp [t]
      rw [pow_succ]
      ring
    rw [h2t] at hdvd
    have hsplit : powerSum (2 * s) (t + t) =
        (∑ j ∈ Finset.range t, j ^ (2 * s)) + ∑ j ∈ Finset.range t, (t + j) ^ (2 * s) := by
      rw [powerSum_eq_sum_range (by omega) (t + t), Finset.sum_range_add]
    have hz : ((powerSum (2 * s) (t + t) : ℕ) : ZMod (2 ^ (a + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    have hshift :
        (∑ j ∈ Finset.range t, ((t + j : ℕ) : ZMod (2 ^ (a + 1))) ^ (2 * s)) =
        ∑ j ∈ Finset.range t, ((j : ℕ) : ZMod (2 ^ (a + 1))) ^ (2 * s) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : ((t + j : ℕ) : ZMod (2 ^ (a + 1))) ^ 2 = ((j : ℕ) : ZMod (2 ^ (a + 1))) ^ 2 := by
        have hdvd_diff : 2 ^ (a + 1) ∣ t ^ 2 + 2 * t * j := by
          dsimp [t]
          have h2a : 2 * a = (a + 1) + (a - 1) := by omega
          refine ⟨2 ^ (a - 1) * v ^ 2 + v * j, ?_⟩
          have hp2 : (2 ^ a * v) ^ 2 = 2 ^ (2 * a) * v ^ 2 := by ring
          rw [hp2, h2a, pow_add, pow_succ]
          ring
        have hzero : ((t ^ 2 + 2 * t * j : ℕ) : ZMod (2 ^ (a + 1))) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).2 hdvd_diff
        have hexp_sq : (t + j) ^ 2 = (t ^ 2 + 2 * t * j) + j ^ 2 := by ring
        have hc := congrArg (Nat.cast : ℕ → ZMod (2 ^ (a + 1))) hexp_sq
        rw [Nat.cast_add, hzero, zero_add, Nat.cast_pow, Nat.cast_pow] at hc
        exact hc
      rw [pow_mul, pow_mul, hsq]
    have hcast_eq :
        ((powerSum (2 * s) (t + t) : ℕ) : ZMod (2 ^ (a + 1))) =
        ((2 * powerSum (2 * s) t : ℕ) : ZMod (2 ^ (a + 1))) := by
      rw [hsplit, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      simp_rw [Nat.cast_pow]
      rw [hshift, powerSum_eq_sum_range (by omega) t,
        Nat.two_mul (∑ j ∈ Finset.range t, j ^ (2 * s)), Nat.cast_add, Nat.cast_sum]
      simp_rw [Nat.cast_pow]
    rw [hcast_eq] at hz
    have hdvd2 : 2 ^ (a + 1) ∣ 2 * powerSum (2 * s) t :=
      (ZMod.natCast_eq_zero_iff _ _).1 hz
    rcases hdvd2 with ⟨w, hw⟩
    have hdvd_a : 2 ^ a ∣ powerSum (2 * s) t := ⟨w, by
      rw [pow_succ'] at hw
      exact Nat.mul_left_cancel (by decide : 0 < 2) (by linarith)⟩
    exact ih (by omega) hdvd_a

private theorem exists_two_pow_mul_odd :
    ∀ m : ℕ, 1 ≤ m → ∃ a v : ℕ, Odd v ∧ m = 2 ^ a * v := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases Nat.even_or_odd m with ⟨u, rfl⟩ | hodd
    · have hu_pos : 1 ≤ u := by omega
      have hu_lt : u < u + u := by omega
      rcases ih u hu_lt hu_pos with ⟨a, v, hv, rfl⟩
      refine ⟨a + 1, v, hv, ?_⟩
      rw [pow_succ']
      ring
    · exact ⟨0, m, hodd, by simp⟩

/-- **Unconditional Odd-Base Theorem**:
Every solution `(m, k)` to the Erdős–Moser equation `S_k(m) = m^k` has `Odd m`. -/
theorem odd_base_of_erdosMoserSolution {m k : ℕ} (hsol : ErdosMoserSolution m k) :
    Odd m := by
  rcases Nat.even_or_odd k with ⟨s, rfl⟩ | hk_odd
  · rcases hsol with ⟨hm, hk1, hEq⟩
    have hs1 : 1 ≤ s := by omega
    rcases exists_two_pow_mul_odd m hm with ⟨a, v, hv, rfl⟩
    by_contra hnot_odd
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have : a = 0 := by omega
      subst this
      simp only [pow_zero, one_mul] at hnot_odd
      exact hnot_odd hv
    have hdvd_rhs : 2 ^ a ∣ (2 ^ a * v) ^ (s + s) :=
      dvd_pow (dvd_mul_right (2 ^ a) v) (by omega)
    rw [← hEq, show s + s = 2 * s by ring] at hdvd_rhs
    exact two_pow_not_dvd_powerSum_even hs1 hv a ha1 hdvd_rhs
  · rcases (erdosMoserSolution_odd_exp_iff hk_odd).1 hsol with ⟨rfl, _⟩
    exact ⟨1, by ring⟩

private theorem powerSum_even_succ_odd_mod_four {s u : ℕ} (hs : 1 ≤ s) :
    powerSum (2 * s) ((2 * u + 1) + 1) % 4 = (u + 1) % 4 := by
  induction u with
  | zero =>
    have hps : powerSum (2 * s) 2 = 1 := powerSum_two_right (2 * s)
    rw [hps]
  | succ t ih =>
    have hstep : (2 * (t + 1) + 1) + 1 = ((2 * t + 1) + 1) + 1 + 1 := by omega
    rw [hstep, powerSum_succ (by omega), powerSum_succ (by omega)]
    have heven_term : (((2 * t + 1) + 1) ^ (2 * s)) % 4 = 0 := by
      have h2 : (2 * t + 1) + 1 = 2 * (t + 1) := by omega
      rw [h2, pow_mul]
      have hdvd4 : 4 ∣ ((2 * (t + 1)) ^ 2) ^ s :=
        dvd_pow ⟨(t + 1) ^ 2, by ring⟩ (by omega)
      exact Nat.mod_eq_zero_of_dvd hdvd4
    have hodd_term : ((((2 * t + 1) + 1) + 1) ^ (2 * s)) % 4 = 1 := by
      have hodd_val : ((2 * t + 1) + 1) + 1 = 2 * (t + 1) + 1 := by omega
      rw [hodd_val, pow_mul]
      have hsq : ((2 * (t + 1) + 1 : ℕ) : ZMod 4) ^ 2 = 1 := by
        have hnat : (2 * (t + 1) + 1) ^ 2 = 1 + ((t + 1) * (t + 2)) * 4 := by ring
        have hc := congrArg (Nat.cast : ℕ → ZMod 4) hnat
        rw [Nat.cast_pow] at hc
        rw [hc, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_one]
      have hc : ((((2 * (t + 1) + 1) ^ 2) ^ s : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := by
        rw [Nat.cast_pow, Nat.cast_pow, hsq, one_pow, Nat.cast_one]
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by decide : 1 < 4)] at hv
    rw [Nat.add_mod, Nat.add_mod (powerSum (2 * s) ((2 * t + 1) + 1)), ih, heven_term,
      hodd_term]
    omega

/-- **Complete First-Stage Narrowing (`Even k`, `4 ≤ k`, `m ≡ 3 (mod 8)`, `11 ≤ m`)**:
Every solution `(m, k) ≠ (3, 1)` to `S_k(m) = m^k` satisfies `Even k`, `4 ≤ k`, `Odd m`,
`m % 8 = 3`, and `11 ≤ m`. -/
theorem nontrivial_erdosMoserSolution_even_exp_and_mod_eight {m k : ℕ}
    (hsol : ErdosMoserSolution m k) (hne : ¬ (m = 3 ∧ k = 1)) :
    Even k ∧ 4 ≤ k ∧ Odd m ∧ m % 8 = 3 ∧ 11 ≤ m := by
  have hk_even : Even k := by
    rcases Nat.even_or_odd k with hev | hodd
    · exact hev
    · exact absurd ((erdosMoserSolution_odd_exp_iff hodd).1 hsol) hne
  have hm_odd : Odd m := odd_base_of_erdosMoserSolution hsol
  rcases hsol with ⟨hm1, hk1, hEq⟩
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    subst hk2
    exact not_erdosMoserSolution_k_eq_two m ⟨hm1, by decide, hEq⟩
  have hk4 : 4 ≤ k := by
    rcases hk_even with ⟨s, rfl⟩
    omega
  rcases hk_even with ⟨s, hk_s⟩
  have hs2 : 2 ≤ s := by omega
  have hk_2s : k = 2 * s := by omega
  rcases hm_odd with ⟨u, rfl⟩
  have hlhs_mod4 : powerSum (2 * s) ((2 * u + 1) + 1) % 4 = (u + 1) % 4 :=
    powerSum_even_succ_odd_mod_four (by omega)
  have hrhs_mod4 : powerSum (2 * s) ((2 * u + 1) + 1) % 4 = 2 := by
    rw [powerSum_succ (by omega), ← hk_2s, hEq, hk_2s]
    have h2mul : (2 * u + 1) ^ (2 * s) + (2 * u + 1) ^ (2 * s) = 2 * ((2 * u + 1) ^ 2) ^ s := by
      rw [pow_mul]
      ring
    rw [h2mul]
    have hsq1 : (((2 * u + 1 : ℕ) : ZMod 4) ^ 2) = 1 := by
      have hnat : (2 * u + 1) ^ 2 = 1 + (u * (u + 1)) * 4 := by ring
      have hc := congrArg (Nat.cast : ℕ → ZMod 4) hnat
      rw [Nat.cast_pow] at hc
      rw [hc, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_one]
    have hmod_one : (((2 * u + 1) ^ 2) ^ s) % 4 = 1 := by
      have hc : (((((2 * u + 1) ^ 2) ^ s : ℕ)) : ZMod 4) = ((1 : ℕ) : ZMod 4) := by
        rw [Nat.cast_pow, Nat.cast_pow, hsq1, one_pow, Nat.cast_one]
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by decide : 1 < 4)] at hv
    rw [Nat.mul_mod, hmod_one]
  rw [hlhs_mod4] at hrhs_mod4
  have hm8 : (2 * u + 1) % 8 = 3 := by omega
  have hm_ne3 : 2 * u + 1 ≠ 3 := by
    intro h3
    have hk_eq1 : k = 1 := (erdosMoserSolution_three_base_iff k).1
      ⟨by omega, hk1, by simpa [h3] using hEq⟩
    omega
  have hm11 : 11 ≤ 2 * u + 1 := by omega
  exact ⟨⟨s, hk_s⟩, hk4, ⟨u, rfl⟩, hm8, hm11⟩

/-- **Exact Non-Weakening Equivalence (`ErdosMoserConjecture ↔ RestrictedErdosMoserConjecture`)**:
The full Erdős–Moser conjecture is unconditionally equivalent to its restricted remainder
(`Even k`, `4 ≤ k`, `m % 8 = 3`, `11 ≤ m`). -/
theorem erdosMoser_iff_restricted :
    ErdosMoserConjecture ↔ RestrictedErdosMoserConjecture := by
  constructor
  · intro hfull m k _ hk4 _ hm11 hEq
    have h31 : m = 3 ∧ k = 1 := (hfull m k).1 ⟨by omega, by omega, hEq⟩
    omega
  · intro hrest m k
    constructor
    · intro hsol
      by_contra hne
      rcases nontrivial_erdosMoserSolution_even_exp_and_mod_eight hsol hne with
        ⟨hk_ev, hk4, _, hm8, hm11⟩
      exact hrest m k hk_ev hk4 hm8 hm11 hsol.2.2
    · rintro ⟨rfl, rfl⟩
      exact (erdosMoserSolution_k_eq_one_iff 3).2 rfl

end TruthMines.ErdosMoserPowerSum
