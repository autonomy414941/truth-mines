module

public import TruthMines.Results.GiugaPrimalityConjecture.GiugaCriterionAndOddness
public import Mathlib.Tactic.NormNum.Prime

/-!
# Reciprocal-Sum Inequality and Witness Separation

This module establishes:
1. **Reciprocal-Sum Inequality (`isWeakGiuga_sum_dvd_and_lt`)**: for every composite squarefree
   weak Giuga number `n`, `n ∣ (∑ p ∈ n.primeFactors, n / p) - 1` and
   `n < ∑ p ∈ n.primeFactors, n / p` (i.e., `∑_{p ∣ n} 1/p > 1`).
2. **Weak-Giuga / Carmichael Separation (`weakGiuga_witnesses`, `carmichael_witnesses`)**:
   explicit pure-kernel certifications that `30, 858, 1722` are weak Giuga numbers failing the
   Carmichael condition, while `561, 1105, 1729` are Carmichael numbers failing the weak Giuga
   condition.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GiugaPrimalityConjecture

/-- Every composite squarefree weak Giuga number `n` satisfies
`n ∣ (∑ p ∈ n.primeFactors, n / p) - 1` and `n < ∑ p ∈ n.primeFactors, n / p`. -/
theorem isWeakGiuga_sum_dvd_and_lt {n : ℕ} (hw : IsWeakGiuga n) (hsq : Squarefree n) :
    n ∣ ((∑ p ∈ n.primeFactors, n / p) - 1) ∧ n < ∑ p ∈ n.primeFactors, n / p := by
  rcases hw with ⟨hcomp, hn2, hdiv⟩
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hcard_ge2 : 2 ≤ n.primeFactors.card := by
    by_contra hlt
    have hle1 : n.primeFactors.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.prod_empty] at hprod
      omega
    · rw [Finset.card_eq_one] at h1
      rcases h1 with ⟨p, hp⟩
      have hp_mem : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      rw [hp, Finset.prod_singleton] at hprod
      subst hprod
      exact hcomp hp_prime
  have hsum_ge2 : 2 ≤ ∑ p ∈ n.primeFactors, n / p := by
    have hterm : ∀ p ∈ n.primeFactors, 1 ≤ n / p := by
      intro p hp
      exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
    calc 2 ≤ n.primeFactors.card := hcard_ge2
      _ = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, n / p := Finset.sum_le_sum hterm
  have hdvd_sum : n ∣ ((∑ p ∈ n.primeFactors, n / p) - 1) := by
    conv_lhs => rw [← hprod]
    refine prod_primes_dvd_of_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p hp => ?_)
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hnp_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp_prime.pos
    have hsplit : ∑ q ∈ n.primeFactors, n / q =
        (∑ q ∈ n.primeFactors.erase p, n / q) + n / p := by
      rw [add_comm]
      exact (Finset.add_sum_erase n.primeFactors (fun q => n / q) hp).symm
    rw [hsplit, Nat.add_sub_assoc hnp_pos]
    refine dvd_add ?_ (hdiv p hp)
    apply Finset.dvd_sum
    intro q hq
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hqn := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hmul_eq : q * (n / q) = n := Nat.mul_div_cancel' hqn
    have hp_dvd_mul : p ∣ q * (n / q) := by rw [hmul_eq]; exact hpn
    exact (hp_prime.dvd_mul.mp hp_dvd_mul).resolve_left
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hd).symm)
  have hlt : n < ∑ p ∈ n.primeFactors, n / p := by
    have hpos : 0 < (∑ p ∈ n.primeFactors, n / p) - 1 := by omega
    have hle : n ≤ (∑ p ∈ n.primeFactors, n / p) - 1 := Nat.le_of_dvd hpos hdvd_sum
    omega
  exact ⟨hdvd_sum, hlt⟩

/-- Helper to classify prime divisors of an explicit product of primes. -/
private theorem mem_primeFactors_of_dvd_mul {p a b : ℕ} (hp : p.Prime) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b :=
  hp.dvd_mul.mp h

/-- Product of three distinct primes is squarefree. -/
private theorem squarefree_mul_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Squarefree (p * (q * r)) := by
  have hqr_sq : Squarefree (q * r) :=
    Nat.squarefree_mul_iff.mpr ⟨((Nat.coprime_primes hq hr).mpr hqr), hq.squarefree, hr.squarefree⟩
  have hp_qr : Nat.Coprime p (q * r) :=
    ((Nat.coprime_primes hp hq).mpr hpq).mul_right ((Nat.coprime_primes hp hr).mpr hpr)
  exact Nat.squarefree_mul_iff.mpr ⟨hp_qr, hp.squarefree, hqr_sq⟩

/-- **Weak-Giuga Witnesses Failing Carmichael**: `30`, `858`, and `1722` are weak Giuga numbers
that are not Carmichael numbers (and hence not Giuga counterexamples). -/
theorem weakGiuga_witnesses :
    (IsWeakGiuga 30 ∧ ¬ IsCarmichael 30) ∧
    (IsWeakGiuga 858 ∧ ¬ IsCarmichael 858) ∧
    (IsWeakGiuga 1722 ∧ ¬ IsCarmichael 1722) := by
  refine ⟨⟨⟨by norm_num, by omega, ?_⟩, ?_⟩, ⟨⟨by norm_num, by omega, ?_⟩, ?_⟩,
    ⟨⟨by norm_num, by omega, ?_⟩, ?_⟩⟩
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac : (30 : ℕ) = 2 * (3 * 5) := by norm_num
    rw [hfac] at hdvd
    rcases mem_primeFactors_of_dvd_mul hp_prime hdvd with h2 | hrest
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h2; subst this; norm_num
    · rcases mem_primeFactors_of_dvd_mul hp_prime hrest with h3 | h5
      · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h3; subst this; norm_num
      · have : p = 5 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h5; subst this; norm_num
  · intro ⟨_, _, _, hc⟩
    have h5 : 5 ∈ (30 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by omega⟩
    have := hc 5 h5
    omega
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac : (858 : ℕ) = 2 * (3 * (11 * 13)) := by norm_num
    rw [hfac] at hdvd
    rcases mem_primeFactors_of_dvd_mul hp_prime hdvd with h2 | hrest
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h2; subst this; norm_num
    · rcases mem_primeFactors_of_dvd_mul hp_prime hrest with h3 | hrest2
      · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h3; subst this; norm_num
      · rcases mem_primeFactors_of_dvd_mul hp_prime hrest2 with h11 | h13
        · have : p = 11 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h11; subst this; norm_num
        · have : p = 13 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h13; subst this; norm_num
  · intro ⟨_, _, _, hc⟩
    have h11 : 11 ∈ (858 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by omega⟩
    have := hc 11 h11
    omega
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac : (1722 : ℕ) = 2 * (3 * (7 * 41)) := by norm_num
    rw [hfac] at hdvd
    rcases mem_primeFactors_of_dvd_mul hp_prime hdvd with h2 | hrest
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h2; subst this; norm_num
    · rcases mem_primeFactors_of_dvd_mul hp_prime hrest with h3 | hrest2
      · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h3; subst this; norm_num
      · rcases mem_primeFactors_of_dvd_mul hp_prime hrest2 with h7 | h41
        · have : p = 7 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h7; subst this; norm_num
        · have : p = 41 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h41; subst this; norm_num
  · intro ⟨_, _, _, hc⟩
    have h7 : 7 ∈ (1722 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by omega⟩
    have := hc 7 h7
    omega

/-- **Carmichael Witnesses Failing Weak-Giuga**: `561`, `1105`, and `1729` are Carmichael numbers
that are not weak Giuga numbers (and hence not Giuga counterexamples). -/
theorem carmichael_witnesses :
    (IsCarmichael 561 ∧ ¬ IsWeakGiuga 561) ∧
    (IsCarmichael 1105 ∧ ¬ IsWeakGiuga 1105) ∧
    (IsCarmichael 1729 ∧ ¬ IsWeakGiuga 1729) := by
  have hsq561 : Squarefree (561 : ℕ) := by
    change Squarefree (3 * (11 * 17))
    exact squarefree_mul_three_primes (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega)
  have hsq1105 : Squarefree (1105 : ℕ) := by
    change Squarefree (5 * (13 * 17))
    exact squarefree_mul_three_primes (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega)
  have hsq1729 : Squarefree (1729 : ℕ) := by
    change Squarefree (7 * (13 * 19))
    exact squarefree_mul_three_primes (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega)
  refine ⟨⟨⟨by norm_num, by omega, hsq561, ?_⟩, ?_⟩,
    ⟨⟨by norm_num, by omega, hsq1105, ?_⟩, ?_⟩,
    ⟨⟨by norm_num, by omega, hsq1729, ?_⟩, ?_⟩⟩
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac : (561 : ℕ) = 3 * (11 * 17) := by norm_num
    rw [hfac] at hdvd
    rcases mem_primeFactors_of_dvd_mul hp_prime hdvd with h3 | hrest
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h3; subst this; norm_num
    · rcases mem_primeFactors_of_dvd_mul hp_prime hrest with h11 | h17
      · have : p = 11 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h11; subst this; norm_num
      · have : p = 17 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h17; subst this; norm_num
  · intro ⟨_, _, hw⟩
    have h11 : 11 ∈ (561 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by omega⟩
    have := hw 11 h11
    omega
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac : (1105 : ℕ) = 5 * (13 * 17) := by norm_num
    rw [hfac] at hdvd
    rcases mem_primeFactors_of_dvd_mul hp_prime hdvd with h5 | hrest
    · have : p = 5 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h5; subst this; norm_num
    · rcases mem_primeFactors_of_dvd_mul hp_prime hrest with h13 | h17
      · have : p = 13 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h13; subst this; norm_num
      · have : p = 17 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h17; subst this; norm_num
  · intro ⟨_, _, hw⟩
    have h13 : 13 ∈ (1105 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by omega⟩
    have := hw 13 h13
    omega
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac : (1729 : ℕ) = 7 * (13 * 19) := by norm_num
    rw [hfac] at hdvd
    rcases mem_primeFactors_of_dvd_mul hp_prime hdvd with h7 | hrest
    · have : p = 7 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h7; subst this; norm_num
    · rcases mem_primeFactors_of_dvd_mul hp_prime hrest with h13 | h19
      · have : p = 13 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h13; subst this; norm_num
      · have : p = 19 := (Nat.prime_dvd_prime_iff_eq hp_prime (by norm_num)).mp h19; subst this; norm_num
  · intro ⟨_, _, hw⟩
    have h13 : 13 ∈ (1729 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by omega⟩
    have := hw 13 h13
    omega

end TruthMines.Results.GiugaPrimalityConjecture
