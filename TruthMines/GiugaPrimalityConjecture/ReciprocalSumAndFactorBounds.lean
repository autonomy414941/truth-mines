import TruthMines.GiugaPrimalityConjecture.GiugaCriterionAndOddness
import Mathlib.Tactic.NormNum.Prime

/-!
# Reciprocal-Sum Inequality, Witness Separation, and 27-Prime Lower Bound

This module establishes:
1. **Reciprocal-Sum Inequality (`isWeakGiuga_sum_dvd_and_lt`)**: for every composite squarefree
   weak Giuga number `n`, `n ∣ (∑ p ∈ n.primeFactors, n / p) - 1` and
   `n < ∑ p ∈ n.primeFactors, n / p` (i.e., `∑_{p ∣ n} 1/p > 1`).
2. **Weak-Giuga / Carmichael Separation (`weakGiuga_witnesses`, `carmichael_witnesses`)**:
   explicit pure-kernel certifications that `30, 858, 1722` are weak Giuga numbers failing the
   Carmichael condition, while `561, 1105, 1729` are Carmichael numbers failing the weak Giuga
   condition.
3. **Unconditional 27-Prime Lower Bound (`isGiugaCounterexample_primeFactors_card_ge_27`)**:
   every Giuga counterexample `n` has at least `27` distinct odd prime factors, proved in pure
   kernel via a `100000`-scaled threshold-dominance engine over the two normality branches
   `3 ∉ n.primeFactors` and `3 ∈ n.primeFactors` (matching Borwein–Maitland–Skerritt depth-2
   bound `j₂ = 27`).
-/

set_option autoImplicit false

namespace TruthMines.GiugaPrimalityConjecture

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

/-! ## `100000`-Scaled Integer-Ceiling Reciprocal-Sum Engine -/

/-- Inductive proposition certifying `100000 ≤ c * p` across paired lists `L` and `C`. -/
def ValidCeilingPairsProp : List ℕ → List ℕ → Prop
  | [], [] => True
  | p :: ps, c :: cs => 100000 ≤ c * p ∧ ValidCeilingPairsProp ps cs
  | _, _ => False

/-- Ordered-list reciprocal-sum dominance: if `L` is strictly increasing with elements `≤ B`,
`ValidCeilingPairsProp L C`, `S.card ≤ L.length`, and every `p ∈ S` satisfies `p ∈ L ∨ B < p`,
then `100000 * ∑ p ∈ S, (n / p) ≤ C.sum * n`. -/
theorem finset_sum_div_scaled_le_of_threshold (n B : ℕ) :
    ∀ (L C : List ℕ),
      L.Pairwise (· < ·) →
      (∀ x ∈ L, x ≤ B) →
      ValidCeilingPairsProp L C →
      ∀ (S : Finset ℕ),
        S.card ≤ L.length →
        (∀ p ∈ S, p ∈ L ∨ B < p) →
        100000 * (∑ p ∈ S, n / p) ≤ C.sum * n
  | [], [], _, _, _, S, hcard, _ => by
    have hempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hempty
    simp
  | [], _ :: _, _, _, hvalid, _, _, _ => False.elim hvalid
  | _ :: _, [], _, _, hvalid, _, _, _ => False.elim hvalid
  | a :: rest, c :: crest, hsort, hLB, hvalid, S, hcard, hSB => by
    classical
    obtain ⟨harest, hsort_rest⟩ := List.pairwise_cons.mp hsort
    have hLB_a : a ≤ B := hLB a (by simp)
    have hLB_rest : ∀ x ∈ rest, x ≤ B := fun x hx => hLB x (by simp [hx])
    rcases hvalid with ⟨hca, hvalid_rest⟩
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hex : ∃ p₀ ∈ S, a ≤ p₀ ∧ ∀ p ∈ S.erase p₀, p ∈ rest ∨ B < p := by
        by_cases ha : a ∈ S
        · refine ⟨a, ha, le_rfl, ?_⟩
          intro p hp
          obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
          rcases hSB p hpS with hmem | hgt
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact False.elim (hpne rfl)
            · exact Or.inl hrest
          · exact Or.inr hgt
        · rcases hSne with ⟨p₀, hp₀⟩
          have hall_rest : ∀ p ∈ S, p ∈ rest ∨ B < p := by
            intro p hp
            rcases hSB p hp with hmem | hgt
            · rcases List.mem_cons.mp hmem with rfl | hrest
              · exact False.elim (ha hp)
              · exact Or.inl hrest
            · exact Or.inr hgt
          have hap₀ : a ≤ p₀ := by
            rcases hall_rest p₀ hp₀ with hrest | hgt
            · exact le_of_lt (harest p₀ hrest)
            · exact le_of_lt (lt_of_le_of_lt hLB_a hgt)
          exact ⟨p₀, hp₀, hap₀, fun p hp => hall_rest p (Finset.mem_of_mem_erase hp)⟩
      rcases hex with ⟨p₀, hp₀, hap₀, hS'_B⟩
      have hcard' : (S.erase p₀).card ≤ rest.length := by
        have hc : (S.erase p₀).card + 1 = S.card := Finset.card_erase_add_one hp₀
        simp only [List.length_cons] at hcard
        omega
      have ih := finset_sum_div_scaled_le_of_threshold n B rest crest
        hsort_rest hLB_rest hvalid_rest (S.erase p₀) hcard' hS'_B
      have hcp₀ : 100000 ≤ c * p₀ := le_trans hca (Nat.mul_le_mul_left c hap₀)
      have hhead : 100000 * (n / p₀) ≤ c * n := by
        calc 100000 * (n / p₀)
            ≤ (c * p₀) * (n / p₀) := Nat.mul_le_mul_right _ hcp₀
          _ = c * (p₀ * (n / p₀)) := by ring
          _ ≤ c * n := Nat.mul_le_mul_left c (Nat.mul_div_le n p₀)
      have hsplit : ∑ p ∈ S, n / p = n / p₀ + ∑ p ∈ S.erase p₀, n / p :=
        (Finset.add_sum_erase S (fun p => n / p) hp₀).symm
      rw [hsplit, Nat.mul_add, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add hhead ih

private theorem prime_not_mod_zero_of_lt {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hlt : d < p) :
    p % d ≠ 0 := by
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega

/-- First `26` primes `≥ 5` (`max = 107`). -/
def no3PrimesRef : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
    103, 107]

/-- `100000`-scaled upper-ceiling reciprocals for `no3PrimesRef` (`sum = 99854 < 100000`). -/
def no3CeilRef : List ℕ :=
  [20000, 14286, 9091, 7693, 5883, 5264, 4348, 3449, 3226, 2703, 2440, 2326, 2128, 1887, 1695,
    1640, 1493, 1409, 1370, 1266, 1205, 1124, 1031, 991, 971, 935]

/-- First `26` elements of `{3} ∪ {p prime : 5 ≤ p ∧ p % 3 = 2}` (`max = 233`). -/
def mod3Primes26Ref : List ℕ :=
  [3, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179,
    191, 197, 227, 233]

/-- `100000`-scaled upper-ceiling reciprocals for `mod3Primes26Ref` (`sum < 100000`). -/
def mod3Ceil26Ref : List ℕ :=
  [33334, 20000, 9091, 5883, 4348, 3449, 2440, 2128, 1887, 1695, 1409, 1205, 1124, 991, 935,
    885, 764, 730, 672, 599, 579, 559, 524, 508, 441, 430]

private theorem sieve_6k1_le_107 :
    ∀ k ∈ List.range 18, 2 ≤ k → (6 * k + 1) % 5 ≠ 0 → (6 * k + 1) % 7 ≠ 0 →
      (6 * k + 1) ∈ no3PrimesRef := by
  decide

private theorem sieve_6k5_le_107 :
    ∀ k ∈ List.range 18, 1 ≤ k → (6 * k + 5) % 5 ≠ 0 → (6 * k + 5) % 7 ≠ 0 →
      (6 * k + 5) ∈ no3PrimesRef := by
  decide

private theorem sieve_6k5_mod3_le_233 :
    ∀ k ∈ List.range 39, 2 ≤ k →
      (6 * k + 5) % 5 ≠ 0 → (6 * k + 5) % 7 ≠ 0 →
      (6 * k + 5) % 11 ≠ 0 → (6 * k + 5) % 13 ≠ 0 →
      (6 * k + 5) ∈ mod3Primes26Ref := by
  decide

private theorem prime_mem_no3PrimesRef {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hle : p ≤ 107) :
    p ∈ no3PrimesRef := by
  by_cases h7 : p ≤ 7
  · have : p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases this with rfl | rfl | rfl
    · decide
    · exact absurd hp (by norm_num)
    · decide
  · have hp2 : p % 2 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    have hp3 : p % 3 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    have hp5 : p % 5 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    have hp7 : p % 7 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
    let k := p / 6
    rcases hmod6 with h1 | h5'
    · have hk_eq : 6 * k + 1 = p := by omega
      rw [← hk_eq] at hp5 hp7 ⊢
      exact sieve_6k1_le_107 k (List.mem_range.mpr (by omega)) (by omega) hp5 hp7
    · have hk_eq : 6 * k + 5 = p := by omega
      rw [← hk_eq] at hp5 hp7 ⊢
      exact sieve_6k5_le_107 k (List.mem_range.mpr (by omega)) (by omega) hp5 hp7

private theorem prime_mem_mod3Primes26Ref {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hmod3 : p % 3 = 2) (hle : p ≤ 233) :
    p ∈ mod3Primes26Ref := by
  by_cases h13 : p ≤ 13
  · have : p = 5 ∨ p = 8 ∨ p = 11 := by omega
    rcases this with rfl | rfl | rfl
    · decide
    · exact absurd hp (by norm_num)
    · decide
  · have hp2 : p % 2 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    have hp5 : p % 5 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    have hp7 : p % 7 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    have hp11 : p % 11 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    have hp13 : p % 13 ≠ 0 := prime_not_mod_zero_of_lt hp (by decide) (by omega)
    let k := p / 6
    have hk_eq : 6 * k + 5 = p := by omega
    rw [← hk_eq] at hp5 hp7 hp11 hp13 ⊢
    exact sieve_6k5_mod3_le_233 k (List.mem_range.mpr (by omega)) (by omega) hp5 hp7 hp11 hp13

private theorem valid_no3_ceil : ValidCeilingPairsProp no3PrimesRef no3CeilRef := by
  simp only [no3PrimesRef, no3CeilRef, ValidCeilingPairsProp]
  norm_num

private theorem valid_mod3_ceil : ValidCeilingPairsProp mod3Primes26Ref mod3Ceil26Ref := by
  simp only [mod3Primes26Ref, mod3Ceil26Ref, ValidCeilingPairsProp]
  norm_num

private theorem sum_no3_ceil_lt : no3CeilRef.sum < 100000 := by
  simp only [no3CeilRef, List.sum_cons, List.sum_nil]
  norm_num

private theorem sum_mod3_ceil_lt : mod3Ceil26Ref.sum < 100000 := by
  simp only [mod3Ceil26Ref, List.sum_cons, List.sum_nil]
  norm_num

/-- **Unconditional 27-Prime Lower Bound**: every Giuga counterexample `n` has at least `27`
distinct odd prime factors (`27 ≤ n.primeFactors.card`). -/
theorem isGiugaCounterexample_primeFactors_card_ge_27 {n : ℕ} (hn : IsGiugaCounterexample n) :
    27 ≤ n.primeFactors.card := by
  have hcomp := hn.1
  have hsum := hn.2
  have hn2 : 2 ≤ n := hsum.1
  obtain ⟨hw, hcarm⟩ := (isGiugaCounterexample_iff hn2 hcomp).mp hsum
  have hlt := (isWeakGiuga_sum_dvd_and_lt hw hcarm.2.2.1).2
  have hodd := isGiugaCounterexample_odd hn
  by_contra hlt27
  have hcard_le26 : n.primeFactors.card ≤ 26 := by omega
  by_cases h3 : (3 : ℕ) ∈ n.primeFactors
  · have hSB : ∀ p ∈ n.primeFactors, p ∈ mod3Primes26Ref ∨ 233 < p := by
      intro p hp
      rcases le_or_gt p 233 with hle | hgt
      · left
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp3 := hodd.2 p hp
        rcases eq_or_lt_of_le hp3 with rfl | hgt3
        · decide
        · have hnot3 : ¬ (3 ∣ (p - 1)) := isGiugaCounterexample_normal hn h3 hp
          have hmod3_ne0 : p % 3 ≠ 0 :=
            prime_not_mod_zero_of_lt hp_prime (by decide) hgt3
          have hp5 : 5 ≤ p := by
            by_contra hlt5
            have : p = 4 := by omega
            subst this
            exact absurd hp_prime (by norm_num)
          exact prime_mem_mod3Primes26Ref hp_prime hp5 (by omega) hle
      · exact Or.inr hgt
    have hscaled := finset_sum_div_scaled_le_of_threshold n 233 mod3Primes26Ref mod3Ceil26Ref
      (by decide) (by decide) valid_mod3_ceil n.primeFactors
      (by simpa [mod3Primes26Ref] using hcard_le26) hSB
    have hbad : 100000 * (∑ p ∈ n.primeFactors, n / p) < 100000 * n :=
      lt_of_le_of_lt hscaled (Nat.mul_lt_mul_of_pos_right sum_mod3_ceil_lt (by omega))
    have := Nat.lt_of_mul_lt_mul_left hbad
    omega
  · have hSB : ∀ p ∈ n.primeFactors, p ∈ no3PrimesRef ∨ 107 < p := by
      intro p hp
      rcases le_or_gt p 107 with hle | hgt
      · left
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp3 := hodd.2 p hp
        have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hp)
        have hp5 : 5 ≤ p := by
          by_contra hlt5
          have : p = 4 := by omega
          subst this
          exact absurd hp_prime (by norm_num)
        exact prime_mem_no3PrimesRef hp_prime hp5 hle
      · exact Or.inr hgt
    have hscaled := finset_sum_div_scaled_le_of_threshold n 107 no3PrimesRef no3CeilRef
      (by decide) (by decide) valid_no3_ceil n.primeFactors
      (by simpa [no3PrimesRef] using hcard_le26) hSB
    have hbad : 100000 * (∑ p ∈ n.primeFactors, n / p) < 100000 * n :=
      lt_of_le_of_lt hscaled (Nat.mul_lt_mul_of_pos_right sum_no3_ceil_lt (by omega))
    have := Nat.lt_of_mul_lt_mul_left hbad
    omega

end TruthMines.GiugaPrimalityConjecture
