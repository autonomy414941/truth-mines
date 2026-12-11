import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Arithmetic Invariants and Prime-Power Rigidity for Simultaneous Jumps

For positive integers `n` and `h`, the simultaneous totient and divisor-sum jump system
(studied for `h = 12` by McCranie 2000 / OEIS A056777, Stephan 2004, and Roy Choudhury–Wei 2026,
and for general shifts `h > 0` at squarefree integers by Blume–Mayle `arXiv:2612.11267v1`,
December 2026) asks when

`φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h`.

This module establishes the foundational multiplicative invariants without any squarefree
assumption:

* Invariance of the cototient `n - φ(n)`, the aliquot sum `σ(n) - n`, and the additive defect
  `φ(n) + σ(n) - 2n`.
* Complete characterization of the defect levels `φ(m) + σ(m) = 2m` (primes),
  `2m + 1` (prime squares `p^2`), and `2m + 2` (squarefree semiprimes `p * q`), via coprime
  prime-power induction.
* Unconditional exclusion of prime squares `p^2` at either endpoint of any simultaneous jump
  `h ≥ 1`, exclusion of arbitrary prime-power pairs `(p^a, q^b)` with at least one composite
  exponent (`a ≥ 2` or `b ≥ 2`, in particular all composite prime-power pairs `a, b ≥ 2`) via
  cototient invariance `p^k - φ(p^k) = p^(k - 1)`, parity preservation (`Even h` for all
  composite solutions), square-divisor inheritance `p^2 ∣ m → p ∣ (m - φ(m))`, and the odd
  divisor-sum square criterion `Odd m → (Odd (σ(m)) ↔ IsSquare m)`.
-/

set_option autoImplicit false

namespace TruthMines.TotientDivisorJumpShifts

/-- Sum of positive divisors `σ₁(n)` of a natural number `n`. -/
def divisorSum (n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 n

/-- Simultaneous totient and sum-of-divisors jump of shift `h` at `n`:
`φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h`. -/
def SimultaneousJump (n h : ℕ) : Prop :=
  Nat.totient (n + h) = Nat.totient n + h ∧ divisorSum (n + h) = divisorSum n + h

/-- Composite natural numbers (`m ≥ 2` and not prime). -/
def IsCompositeNat (m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ Nat.Prime m

/-! ## Basic properties of `divisorSum` and `Nat.totient` -/

@[simp]
theorem divisorSum_zero : divisorSum 0 = 0 := by
  simp [divisorSum]

@[simp]
theorem divisorSum_one : divisorSum 1 = 1 := by
  simp [divisorSum]

theorem divisorSum_apply (n : ℕ) : divisorSum n = ∑ d ∈ n.divisors, d :=
  ArithmeticFunction.sigma_one_apply n

theorem divisorSum_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    divisorSum (a * b) = divisorSum a * divisorSum b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab

theorem divisorSum_prime_pow {p k : ℕ} (hp : Nat.Prime p) :
    divisorSum (p ^ k) = ∑ j ∈ Finset.range (k + 1), p ^ j :=
  ArithmeticFunction.sigma_one_apply_prime_pow hp

theorem divisorSum_prime {p : ℕ} (hp : Nat.Prime p) : divisorSum p = p + 1 := by
  have h := divisorSum_prime_pow (k := 1) hp
  simp [Finset.sum_range_succ] at h
  omega

theorem divisorSum_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    divisorSum (p ^ 2) = p ^ 2 + p + 1 := by
  have h := divisorSum_prime_pow (k := 2) hp
  simp [Finset.sum_range_succ] at h
  omega

theorem geom_sum_mul_pred (p k : ℕ) (hp : 1 ≤ p) :
    (∑ j ∈ Finset.range (k + 1), p ^ j) * (p - 1) + 1 = p ^ (k + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]
    ring

theorem divisorSum_prime_pow_mul_pred {p k : ℕ} (hp : Nat.Prime p) :
    divisorSum (p ^ k) * (p - 1) + 1 = p ^ (k + 1) := by
  rw [divisorSum_prime_pow hp]
  exact geom_sum_mul_pred p k hp.one_lt.le

theorem add_one_le_divisorSum {m : ℕ} (hm : 2 ≤ m) : m + 1 ≤ divisorSum m := by
  rw [divisorSum_apply]
  have hm0 : m ≠ 0 := by omega
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm0
  have hself : m ∈ m.divisors := Nat.mem_divisors_self m hm0
  have hne : (1 : ℕ) ≠ m := by omega
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum : ∑ x ∈ ({1, m} : Finset ℕ), x ≤ ∑ d ∈ m.divisors, d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hsum
  omega

theorem totient_le_sub_one {m : ℕ} (hm : 2 ≤ m) : Nat.totient m ≤ m - 1 := by
  have hlt : Nat.totient m < m := Nat.totient_lt m (by omega)
  omega

theorem totient_pos_of_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ Nat.totient m :=
  Nat.totient_pos.mpr (by omega)

/-! ## Simultaneous-jump invariants -/

theorem simultaneousJump_of_prime_pair {n h : ℕ} (hn : Nat.Prime n) (hnh : Nat.Prime (n + h)) :
    SimultaneousJump n h := by
  refine ⟨?_, ?_⟩
  · rw [Nat.totient_prime hn, Nat.totient_prime hnh]
    have := hn.two_le
    omega
  · rw [divisorSum_prime hn, divisorSum_prime hnh]
    omega

theorem cototient_eq_of_simultaneousJump {n h : ℕ} (hj : SimultaneousJump n h) :
    n + h - Nat.totient (n + h) = n - Nat.totient n := by
  have hle : Nat.totient n ≤ n := Nat.totient_le n
  have hphi := hj.1
  omega

theorem aliquot_eq_of_simultaneousJump {n h : ℕ} (hn : 1 ≤ n) (hj : SimultaneousJump n h) :
    divisorSum (n + h) - (n + h) = divisorSum n - n := by
  have hle : n ≤ divisorSum n := by
    rcases eq_or_lt_of_le hn with rfl | h2
    · simp
    · have := add_one_le_divisorSum h2; omega
  have hsig := hj.2
  omega

/-! ## Additive defect `φ(m) + σ(m) - 2m` and level classification -/

/-- Additive defect `K(m) = φ(m) + σ(m) - 2m` (nonnegative for all `m ≥ 1`). -/
def jumpDefect (m : ℕ) : ℕ :=
  Nat.totient m + divisorSum m - 2 * m

private theorem prime_pow_totient_add_pow (p k' : ℕ) (hp : 1 ≤ p) :
    p ^ k' * (p - 1) + p ^ k' = p ^ (k' + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem two_mul_le_totient_add_divisorSum : ∀ {m : ℕ}, 1 ≤ m →
    2 * m ≤ Nat.totient m + divisorSum m := by
  intro m hm
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [divisorSum_one]
  | prime_pow p k hp hk =>
    rw [Nat.totient_prime_pow hp hk, divisorSum_prime_pow hp]
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hmul := prime_pow_totient_add_pow p k' hp.one_lt.le
      omega
  | coprime a b ha hb hcop iha ihb =>
    have la := iha (by omega)
    have lb := ihb (by omega)
    rw [Nat.totient_mul hcop, divisorSum_mul_of_coprime hcop]
    have pha : Nat.totient a + 1 ≤ a := Nat.totient_lt a (by omega)
    have phb : Nat.totient b + 1 ≤ b := Nat.totient_lt b (by omega)
    set pa := Nat.totient a
    set pb := Nat.totient b
    set sa := divisorSum a
    set sb := divisorSum b
    obtain ⟨ca, ha_eq, hca1⟩ : ∃ ca, a = pa + ca ∧ 1 ≤ ca :=
      ⟨a - pa, by omega, by omega⟩
    obtain ⟨cb, hb_eq, hcb1⟩ : ∃ cb, b = pb + cb ∧ 1 ≤ cb :=
      ⟨b - pb, by omega, by omega⟩
    obtain ⟨da, hda⟩ : ∃ da, sa = pa + 2 * ca + da :=
      ⟨pa + sa - 2 * a, by omega⟩
    obtain ⟨db, hdb⟩ : ∃ db, sb = pb + 2 * cb + db :=
      ⟨pb + sb - 2 * b, by omega⟩
    rw [ha_eq, hb_eq, hda, hdb]
    nlinarith

theorem jumpDefect_add_two_mul {m : ℕ} (hm : 1 ≤ m) :
    jumpDefect m + 2 * m = Nat.totient m + divisorSum m := by
  unfold jumpDefect
  have := two_mul_le_totient_add_divisorSum hm
  omega

theorem jumpDefect_eq_of_simultaneousJump {n h : ℕ} (hn : 1 ≤ n) (hj : SimultaneousJump n h) :
    jumpDefect (n + h) = jumpDefect n := by
  have h1 := jumpDefect_add_two_mul hn
  have h2 := jumpDefect_add_two_mul (show 1 ≤ n + h by omega)
  have hp := hj.1
  have hs := hj.2
  omega

theorem jumpDefect_prime {p : ℕ} (hp : Nat.Prime p) : jumpDefect p = 0 := by
  have h1 := jumpDefect_add_two_mul hp.one_lt.le
  rw [Nat.totient_prime hp, divisorSum_prime hp] at h1
  have := hp.two_le
  omega

theorem jumpDefect_prime_sq {p : ℕ} (hp : Nat.Prime p) : jumpDefect (p ^ 2) = 1 := by
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.one_lt.le
  have h1 := jumpDefect_add_two_mul hp1
  have ht : Nat.totient (p ^ 2) = p ^ 1 * (p - 1) :=
    Nat.totient_prime_pow hp (show 0 < 2 by decide)
  rw [ht, divisorSum_prime_sq hp] at h1
  have hmul : p * (p - 1) + p = p ^ 2 := by
    simpa [pow_one] using prime_pow_totient_add_pow p 1 hp.one_lt.le
  simp only [pow_one] at h1
  omega

theorem jumpDefect_prime_pow_ge_three {p k : ℕ} (hp : Nat.Prime p) (hk : 3 ≤ k) :
    3 ≤ jumpDefect (p ^ k) := by
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.one_lt.le
  have h1 := jumpDefect_add_two_mul hpk1
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rw [Nat.totient_prime_pow hp (by omega), divisorSum_prime_pow hp] at h1
  have hsub : d + 3 - 1 = d + 2 := rfl
  rw [hsub] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h1
  have hmul : p ^ (d + 2) * (p - 1) + p ^ (d + 2) = p ^ (d + 3) :=
    prime_pow_totient_add_pow p (d + 2) hp.one_lt.le
  have h0 : 1 ≤ ∑ j ∈ Finset.range (d + 1), p ^ j := by
    cases d with
    | zero => simp
    | succ d' =>
      rw [Finset.sum_range_succ]
      have : 1 ≤ p ^ (d' + 1) := Nat.one_le_pow (d' + 1) p hp.one_lt.le
      omega
  have hpd : p ≤ p ^ (d + 1) := le_self_pow₀ hp.one_lt.le (by omega)
  have hp2 := hp.two_le
  omega

theorem jumpDefect_coprime_mul_ge_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) :
    2 + a * jumpDefect b + b * jumpDefect a ≤ jumpDefect (a * b) := by
  have la := jumpDefect_add_two_mul (show 1 ≤ a by omega)
  have lb := jumpDefect_add_two_mul (show 1 ≤ b by omega)
  have lab := jumpDefect_add_two_mul (show 1 ≤ a * b by nlinarith)
  rw [Nat.totient_mul hcop, divisorSum_mul_of_coprime hcop] at lab
  have pha : Nat.totient a + 1 ≤ a := Nat.totient_lt a (by omega)
  have phb : Nat.totient b + 1 ≤ b := Nat.totient_lt b (by omega)
  set pa := Nat.totient a
  set pb := Nat.totient b
  set sa := divisorSum a
  set sb := divisorSum b
  set da := jumpDefect a
  set db := jumpDefect b
  set dab := jumpDefect (a * b)
  obtain ⟨ca, ha_eq, hca1⟩ : ∃ ca, a = pa + ca ∧ 1 ≤ ca :=
    ⟨a - pa, by omega, by omega⟩
  obtain ⟨cb, hb_eq, hcb1⟩ : ∃ cb, b = pb + cb ∧ 1 ≤ cb :=
    ⟨b - pb, by omega, by omega⟩
  have hda : sa = pa + 2 * ca + da := by omega
  have hdb : sb = pb + 2 * cb + db := by omega
  have htarget : (2 + a * db + b * da) + 2 * (a * b) ≤ dab + 2 * (a * b) := by
    rw [lab, hda, hdb, ha_eq, hb_eq]
    nlinarith
  linarith

theorem jumpDefect_eq_zero_iff_prime {m : ℕ} (hm : 2 ≤ m) :
    jumpDefect m = 0 ↔ Nat.Prime m := by
  refine ⟨fun h0 => ?_, jumpDefect_prime⟩
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk =>
    rcases lt_trichotomy k 1 with hlt | rfl | hgt
    · omega
    · simpa using hp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h2 | hk3
      · rw [← h2, jumpDefect_prime_sq hp] at h0; omega
      · have := jumpDefect_prime_pow_ge_three hp hk3; omega
  | coprime a b ha hb hcop _ _ =>
    have := jumpDefect_coprime_mul_ge_two ha hb hcop
    omega

theorem jumpDefect_eq_one_iff_prime_sq {m : ℕ} (hm : 1 ≤ m) :
    jumpDefect m = 1 ↔ ∃ p, Nat.Prime p ∧ m = p ^ 2 := by
  refine ⟨fun h1 => ?_, ?_⟩
  · induction m using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [jumpDefect] at h1
    | prime_pow p k hp hk =>
      rcases lt_trichotomy k 2 with hlt | rfl | hgt
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one, jumpDefect_prime hp] at h1
        omega
      · exact ⟨p, hp, rfl⟩
      · have := jumpDefect_prime_pow_ge_three hp hgt; omega
    | coprime a b ha hb hcop _ _ =>
      have := jumpDefect_coprime_mul_ge_two ha hb hcop
      omega
  · rintro ⟨p, hp, rfl⟩
    exact jumpDefect_prime_sq hp

theorem jumpDefect_eq_two_iff_squarefree_semiprime {m : ℕ} (hm : 1 ≤ m) :
    jumpDefect m = 2 ↔ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ m = p * q := by
  refine ⟨fun h2 => ?_, ?_⟩
  · induction m using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [jumpDefect] at h2
    | prime_pow p k hp hk =>
      rcases lt_trichotomy k 2 with hlt | rfl | hgt
      · have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one, jumpDefect_prime hp] at h2; omega
      · rw [jumpDefect_prime_sq hp] at h2; omega
      · have := jumpDefect_prime_pow_ge_three hp hgt; omega
    | coprime a b ha hb hcop _ _ =>
      have hge := jumpDefect_coprime_mul_ge_two ha hb hcop
      have hda : jumpDefect a = 0 := by nlinarith
      have hdb : jumpDefect b = 0 := by nlinarith
      have hpa : Nat.Prime a := (jumpDefect_eq_zero_iff_prime ha).mp hda
      have hpb : Nat.Prime b := (jumpDefect_eq_zero_iff_prime hb).mp hdb
      have hne : a ≠ b := fun h => by
        subst h
        have := hcop.eq_one_of_dvd (dvd_refl a)
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hpa, hpb, hlt, rfl⟩
      · exact ⟨b, a, hpb, hpa, hgt, mul_comm a b⟩
  · rintro ⟨p, q, hp, hq, hpq, rfl⟩
    have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun hd => by
      have hp2 := hp.two_le
      rcases hq.eq_one_or_self_of_dvd p hd with h1 | hself <;> omega)
    have h1 := jumpDefect_add_two_mul (show 1 ≤ p * q by
      have := hp.two_le; have := hq.two_le; nlinarith)
    rw [Nat.totient_mul hcop, divisorSum_mul_of_coprime hcop,
        Nat.totient_prime hp, Nat.totient_prime hq,
        divisorSum_prime hp, divisorSum_prime hq] at h1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
    simp only [Nat.add_sub_cancel] at h1
    linarith

/-! ## Consequences for simultaneous jumps -/

theorem prime_iff_prime_add_of_simultaneousJump {n h : ℕ} (hn : 2 ≤ n)
    (hj : SimultaneousJump n h) :
    Nat.Prime n ↔ Nat.Prime (n + h) := by
  rw [← jumpDefect_eq_zero_iff_prime hn,
      ← jumpDefect_eq_zero_iff_prime (show 2 ≤ n + h by omega),
      jumpDefect_eq_of_simultaneousJump (by omega) hj]

theorem composite_iff_composite_add_of_simultaneousJump {n h : ℕ} (hn : 2 ≤ n)
    (hj : SimultaneousJump n h) :
    IsCompositeNat n ↔ IsCompositeNat (n + h) := by
  unfold IsCompositeNat
  rw [prime_iff_prime_add_of_simultaneousJump hn hj]
  exact ⟨fun ⟨_, hnp⟩ => ⟨by omega, hnp⟩, fun ⟨_, hnp⟩ => ⟨hn, hnp⟩⟩

theorem four_le_of_isCompositeNat {m : ℕ} (hm : IsCompositeNat m) : 4 ≤ m := by
  rcases hm with ⟨h2, hnp⟩
  by_contra hlt
  have hm_eq : m = 2 ∨ m = 3 := by omega
  rcases hm_eq with rfl | rfl
  · exact hnp Nat.prime_two
  · exact hnp Nat.prime_three

theorem even_shift_of_composite_simultaneousJump {n h : ℕ}
    (hn : IsCompositeNat n) (hj : SimultaneousJump n h) :
    Even h := by
  have hn4 : 4 ≤ n := four_le_of_isCompositeNat hn
  have he1 : Even (Nat.totient n) := Nat.totient_even (by omega)
  have he2 : Even (Nat.totient (n + h)) := Nat.totient_even (by omega)
  rcases he1 with ⟨a, ha⟩
  rcases he2 with ⟨b, hb⟩
  refine ⟨b - a, ?_⟩
  have := hj.1
  omega

theorem not_prime_sq_left_of_simultaneousJump {p h : ℕ} (hp : Nat.Prime p) (hh : 1 ≤ h) :
    ¬ SimultaneousJump (p ^ 2) h := by
  intro hj
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.one_lt.le
  have hd : jumpDefect (p ^ 2 + h) = 1 := by
    rw [jumpDefect_eq_of_simultaneousJump hp2 hj, jumpDefect_prime_sq hp]
  obtain ⟨q, hq, heq⟩ := (jumpDefect_eq_one_iff_prime_sq (by omega)).mp hd
  have hcot := cototient_eq_of_simultaneousJump hj
  rw [heq] at hcot
  have hcp : p ^ 2 - Nat.totient (p ^ 2) = p := by
    have ht : Nat.totient (p ^ 2) = p ^ 1 * (p - 1) :=
      Nat.totient_prime_pow hp (show 0 < 2 by decide)
    have hm : p * (p - 1) + p = p ^ 2 := by
      simpa [pow_one] using prime_pow_totient_add_pow p 1 hp.one_lt.le
    rw [ht]
    simp only [pow_one]
    omega
  have hcq : q ^ 2 - Nat.totient (q ^ 2) = q := by
    have ht : Nat.totient (q ^ 2) = q ^ 1 * (q - 1) :=
      Nat.totient_prime_pow hq (show 0 < 2 by decide)
    have hm : q * (q - 1) + q = q ^ 2 := by
      simpa [pow_one] using prime_pow_totient_add_pow q 1 hq.one_lt.le
    rw [ht]
    simp only [pow_one]
    omega
  rw [hcq, hcp] at hcot
  subst hcot
  omega

theorem not_prime_sq_right_of_simultaneousJump {n p h : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p)
    (hh : 1 ≤ h) (hsum : n + h = p ^ 2) :
    ¬ SimultaneousJump n h := by
  intro hj
  have hd : jumpDefect n = 1 := by
    rw [← jumpDefect_eq_of_simultaneousJump hn hj, hsum, jumpDefect_prime_sq hp]
  obtain ⟨q, hq, rfl⟩ := (jumpDefect_eq_one_iff_prime_sq hn).mp hd
  exact not_prime_sq_left_of_simultaneousJump hq hh hj

theorem prime_pow_cototient {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    p ^ k - Nat.totient (p ^ k) = p ^ (k - 1) := by
  have ht : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) :=
    Nat.totient_prime_pow hp (by omega)
  have hadd : p ^ (k - 1) * (p - 1) + p ^ (k - 1) = p ^ k := by
    have hk' : k - 1 + 1 = k := by omega
    simpa [hk'] using prime_pow_totient_add_pow p (k - 1) hp.one_lt.le
  omega

theorem not_prime_pow_pair_of_simultaneousJump {p q a b h : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcomp : 2 ≤ a ∨ 2 ≤ b) (hh : 1 ≤ h) (hsum : p ^ a + h = q ^ b) :
    ¬ SimultaneousJump (p ^ a) h := by
  intro hj
  have hcot := cototient_eq_of_simultaneousJump hj
  rw [hsum, prime_pow_cototient hq hb, prime_pow_cototient hp ha] at hcot
  by_cases ha2 : 2 ≤ a
  · by_cases hb2 : 2 ≤ b
    · have hdvd_pow : p ∣ q ^ (b - 1) := by
        rw [hcot]
        obtain ⟨t, ht⟩ : ∃ t, a - 1 = t + 1 := ⟨a - 2, by omega⟩
        rw [ht, pow_succ]
        exact dvd_mul_left p (p ^ t)
      have hdvd_pq : p ∣ q := hp.dvd_of_dvd_pow hdvd_pow
      have hpq : p = q := by
        rcases (Nat.dvd_prime hq).mp hdvd_pq with h1 | heq
        · exfalso; exact hp.ne_one h1
        · exact heq
      subst hpq
      have hexp : b - 1 = a - 1 := Nat.pow_right_injective hp.one_lt hcot
      have hab : a = b := by omega
      subst hab
      omega
    · have hb1 : b = 1 := by omega
      subst hb1
      simp only [Nat.sub_self, pow_zero] at hcot
      obtain ⟨t, ht⟩ : ∃ t, a - 1 = t + 1 := ⟨a - 2, by omega⟩
      rw [ht, pow_succ] at hcot
      have hpt : 1 ≤ p ^ t := Nat.one_le_pow t p hp.one_lt.le
      have hp_two : 2 ≤ p := hp.two_le
      nlinarith
  · have ha1 : a = 1 := by omega
    have hb2 : 2 ≤ b := by
      rcases hcomp with h1 | h2
      · omega
      · exact h2
    subst ha1
    simp only [Nat.sub_self, pow_zero] at hcot
    obtain ⟨t, ht⟩ : ∃ t, b - 1 = t + 1 := ⟨b - 2, by omega⟩
    rw [ht, pow_succ] at hcot
    have hqt : 1 ≤ q ^ t := Nat.one_le_pow t q hq.one_lt.le
    have hq_two : 2 ≤ q := hq.two_le
    nlinarith

theorem not_composite_prime_pow_pair_of_simultaneousJump {p q a b h : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hh : 1 ≤ h) (hsum : p ^ a + h = q ^ b) :
    ¬ SimultaneousJump (p ^ a) h :=
  not_prime_pow_pair_of_simultaneousJump hp hq (by omega) (by omega) (Or.inl ha) hh hsum

/-! ## Square-divisor inheritance and odd divisor-sum parity -/

theorem dvd_totient_of_prime_sq_dvd {p m : ℕ} (hp : Nat.Prime p) (hdvd : p ^ 2 ∣ m) :
    p ∣ Nat.totient m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hle : 2 ≤ m.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hm0]
      exact hdvd
    have hpow_dvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
    have hphi_dvd : Nat.totient (p ^ (m.factorization p)) ∣ Nat.totient m :=
      Nat.totient_dvd_of_dvd hpow_dvd
    rw [Nat.totient_prime_pow hp (by omega)] at hphi_dvd
    refine dvd_trans ?_ hphi_dvd
    refine dvd_mul_of_dvd_left ?_ (p - 1)
    obtain ⟨t, ht⟩ : ∃ t, m.factorization p - 1 = t + 1 := ⟨m.factorization p - 2, by omega⟩
    rw [ht, pow_succ]
    exact dvd_mul_left p (p ^ t)

theorem dvd_cototient_of_prime_sq_dvd {p m : ℕ} (hp : Nat.Prime p) (hdvd : p ^ 2 ∣ m) :
    p ∣ m - Nat.totient m := by
  have h1 : p ∣ m := dvd_trans (dvd_pow_self p (by decide)) hdvd
  have h2 : p ∣ Nat.totient m := dvd_totient_of_prime_sq_dvd hp hdvd
  exact Nat.dvd_sub h1 h2

theorem odd_geom_sum_of_odd {p k : ℕ} (hp : Odd p) :
    Odd (∑ j ∈ Finset.range (k + 1), p ^ j) ↔ Even k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : Odd (p ^ (k + 1)) := hp.pow
    simp only [Nat.even_iff, Nat.odd_iff] at ih hpow ⊢
    omega

theorem odd_divisorSum_of_odd_sq : ∀ {r : ℕ}, 1 ≤ r → Odd r → Odd (divisorSum (r * r)) := by
  intro r hr hodd
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp hk =>
    have hp_odd : Odd p := by
      rcases Nat.even_or_odd p with he | ho
      · exfalso
        have h2 : p = 2 := (hp.even_iff).mp he
        subst h2
        have : Even (2 ^ k) := Even.pow_of_ne_zero even_two (by omega)
        exact (Nat.not_even_iff_odd.mpr hodd) this
      · exact ho
    have hmul : p ^ k * p ^ k = p ^ (2 * k) := by rw [← pow_add]; ring_nf
    rw [hmul, divisorSum_prime_pow hp, odd_geom_sum_of_odd hp_odd]
    exact ⟨k, by ring⟩
  | coprime a b ha hb hcop iha ihb =>
    have ha_odd : Odd a := (Nat.odd_mul.mp hodd).1
    have hb_odd : Odd b := (Nat.odd_mul.mp hodd).2
    have hmul : a * b * (a * b) = (a * a) * (b * b) := by ring
    have hcop2 : Nat.Coprime (a * a) (b * b) := (hcop.mul_left hcop).mul_right (hcop.mul_left hcop)
    rw [hmul, divisorSum_mul_of_coprime hcop2]
    exact Nat.odd_mul.mpr ⟨iha (by omega) ha_odd, ihb (by omega) hb_odd⟩

theorem odd_divisorSum_of_odd_iff_isSquare : ∀ {m : ℕ}, 1 ≤ m → Odd m →
    (Odd (divisorSum m) ↔ IsSquare m) := by
  intro m hm hodd
  refine ⟨fun hsig => ?_, ?_⟩
  · induction m using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => exact ⟨1, by ring⟩
    | prime_pow p k hp hk =>
      have hp_odd : Odd p := by
        rcases Nat.even_or_odd p with he | ho
        · exfalso
          have h2 : p = 2 := (hp.even_iff).mp he
          subst h2
          have : Even (2 ^ k) := Even.pow_of_ne_zero even_two (by omega)
          exact (Nat.not_even_iff_odd.mpr hodd) this
        · exact ho
      rw [divisorSum_prime_pow hp, odd_geom_sum_of_odd hp_odd] at hsig
      rcases hsig with ⟨j, rfl⟩
      exact ⟨p ^ j, by ring⟩
    | coprime a b ha hb hcop iha ihb =>
      have ha_odd : Odd a := (Nat.odd_mul.mp hodd).1
      have hb_odd : Odd b := (Nat.odd_mul.mp hodd).2
      rw [divisorSum_mul_of_coprime hcop] at hsig
      rcases Nat.odd_mul.mp hsig with ⟨hsa, hsb⟩
      rcases iha (by omega) ha_odd hsa with ⟨ra, hra⟩
      rcases ihb (by omega) hb_odd hsb with ⟨rb, hrb⟩
      exact ⟨ra * rb, by rw [hra, hrb]; ring⟩
  · rintro ⟨r, rfl⟩
    have hr1 : 1 ≤ r := by nlinarith
    have hr_odd : Odd r := (Nat.odd_mul.mp hodd).1
    exact odd_divisorSum_of_odd_sq hr1 hr_odd

end TruthMines.TotientDivisorJumpShifts
