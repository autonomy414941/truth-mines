module

public import TruthMines.Results.GiugaPrimalityConjecture.Core
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Giuga's 1950 Characterization, Oddness, and Carmichael–Giuga Normality

This module proves **Giuga's 1950 Fundamental Equivalence** (`isGiugaCounterexample_iff`):
a composite integer `n ≥ 2` satisfies `1 + ∑_{i=1}^{n-1} i^{n-1} ≡ 0 (mod n)` if and only if
it is simultaneously a **weak Giuga number** (`∀ p ∈ n.primeFactors, p ∣ (n / p - 1)`) and a
**Carmichael number** (`Squarefree n ∧ ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)`).

From this equivalence we derive two structural laws for every Giuga counterexample `n`:
* **Unconditional Oddness (`isGiugaCounterexample_odd`)**: `n % 2 = 1` (so every prime factor
  `p ∈ n.primeFactors` satisfies `3 ≤ p`).
* **Carmichael–Giuga Normality (`isGiugaCounterexample_normal`)**: for any two prime factors
  `p, q ∈ n.primeFactors`, `¬ (p ∣ q - 1)` (i.e. `q ≢ 1 (mod p)`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.GiugaPrimalityConjecture

/-- Modular block-sum reduction: for `n = p * m`,
`∑ i ∈ Finset.range (p * m), (i : ZMod p) ^ e = (m : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ e`. -/
theorem sum_range_mul_pow_zmod (p m e : ℕ) :
    (∑ i ∈ Finset.range (p * m), (i : ZMod p) ^ e) =
      (m : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ e := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hshift : (∑ r ∈ Finset.range p, ((p * k + r : ℕ) : ZMod p) ^ e) =
        ∑ r ∈ Finset.range p, (r : ZMod p) ^ e := by
      apply Finset.sum_congr rfl
      intro r _
      push_cast
      simp
    rw [hshift]
    push_cast
    ring

/-- Power sum over `Finset.range p` in `ZMod p`: equals `-1` when `(p - 1) ∣ e` and `0`
otherwise (for `p.Prime` and `1 ≤ e`). -/
theorem sum_range_prime_pow_zmod {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (∑ r ∈ Finset.range p, (r : ZMod p) ^ e) =
      if (p - 1) ∣ e then (-1 : ZMod p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hsplit : Finset.range p = insert 0 ((Finset.range p).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr hp.pos)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
    have h0 : ((0 : ℕ) : ZMod p) ^ ((p - 1) * k) = 0 := by
      rw [Nat.cast_zero, zero_pow (by omega)]
    rw [h0, zero_add]
    have hones : ∀ r ∈ (Finset.range p).erase 0, (r : ZMod p) ^ ((p - 1) * k) = 1 := by
      intro r hr
      have hne0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hlt : r < p := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
      have hcast_ne : (r : ZMod p) ≠ 0 := by
        intro hzero
        rw [ZMod.natCast_eq_zero_iff] at hzero
        exact hne0 (Nat.eq_zero_of_dvd_of_lt hzero hlt)
      rw [pow_mul, ZMod.pow_card_sub_one_eq_one hcast_ne, one_pow]
    rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_range.mpr hp.pos), Finset.card_range, nsmul_eq_mul, mul_one]
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
        norm_cast
        rw [Nat.sub_add_cancel hp.one_lt.le, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left this
    exact hp1
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hpow_ne : g ^ e ≠ 1 := by
      intro h1
      rw [← orderOf_dvd_iff_pow_eq_one, hord] at h1
      exact hdvd h1
    have hcast_ne : (g : ZMod p) ^ e ≠ 1 := by
      intro h1
      apply hpow_ne
      ext
      simpa using h1
    have huniv : (∑ r ∈ Finset.range p, (r : ZMod p) ^ e) = ∑ r : ZMod p, r ^ e := by
      have : NeZero p := ⟨hp.ne_zero⟩
      refine Finset.sum_bij (fun a _ => (a : ZMod p)) (fun _ _ => Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ h => ?_) (fun b _ => ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b),
          ZMod.natCast_zmod_val b⟩) (fun _ _ => rfl)
      have h1 : ((a₁ : ZMod p)).val = a₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁)
      have h2 : ((a₂ : ZMod p)).val = a₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)
      rw [← h1, ← h2, h]
    rw [huniv]
    have hequiv : (∑ r : ZMod p, ((g : ZMod p) * r) ^ e) = ∑ r : ZMod p, r ^ e :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g)) _ _ (fun _ => rfl)
    have hmul : (g : ZMod p) ^ e * (∑ r : ZMod p, r ^ e) = ∑ r : ZMod p, r ^ e := by
      rw [Finset.mul_sum]
      calc ∑ r : ZMod p, (g : ZMod p) ^ e * r ^ e
          = ∑ r : ZMod p, ((g : ZMod p) * r) ^ e := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [mul_pow]
        _ = ∑ r : ZMod p, r ^ e := hequiv
    have hzero : ((g : ZMod p) ^ e - 1) * (∑ r : ZMod p, r ^ e) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcast_ne)

/-- Prime-modulus characterization of `p ∣ 1 + ∑_{i < n} i^{n-1}`: holds iff both `(p - 1) ∣ (n - 1)`
and `p ∣ (n / p - 1)`. -/
theorem prime_dvd_giugaSum_iff {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ∣ n) :
    p ∣ (1 + ∑ i ∈ Finset.range n, i ^ (n - 1)) ↔ (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hpn with ⟨m, rfl⟩
  have hm_eq : p * m / p = m := Nat.mul_div_right m hp.pos
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [sum_range_mul_pow_zmod p m (p * m - 1), sum_range_prime_pow_zmod hp (by omega)]
  split_ifs with hdvd
  · rw [mul_neg_one, ← sub_eq_add_neg, sub_eq_zero, eq_comm,
      show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from (Nat.cast_one).symm, hm_eq]
    have hiff : ((m : ZMod p) = ((1 : ℕ) : ZMod p)) ↔ p ∣ (m - 1) := by
      rw [← sub_eq_zero, ← ZMod.natCast_eq_zero_iff]
      push_cast [hm_pos]
      rfl
    rw [hiff]
    exact ⟨fun h => ⟨hdvd, h⟩, fun h => h.2⟩
  · simp only [mul_zero, add_zero, one_ne_zero, false_iff, not_and]
    intro hbad
    exact (hdvd hbad).elim

/-- If every prime in `S : Finset ℕ` divides `M`, then `∏ p ∈ S, p` divides `M`. -/
theorem prod_primes_dvd_of_dvd {S : Finset ℕ} {M : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ M) :
    (∏ p ∈ S, p) ∣ M := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hp ih =>
    rw [Finset.prod_cons]
    have hp_prime : p.Prime := hprime p (Finset.mem_cons_self p T)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq_prime : q.Prime := hprime q (Finset.mem_cons_of_mem hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun h => hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_cons_self p T))
      (ih (fun q hq => hprime q (Finset.mem_cons_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_cons_of_mem hq)))

/-- **Giuga's 1950 Fundamental Characterization**: a composite integer `n ≥ 2` satisfies
`IsGiugaSum n` iff it is both a weak Giuga number (`IsWeakGiuga n`) and a Carmichael number
(`IsCarmichael n`). -/
theorem isGiugaCounterexample_iff {n : ℕ} (hn : 2 ≤ n) (hcomp : ¬ n.Prime) :
    IsGiugaSum n ↔ IsWeakGiuga n ∧ IsCarmichael n := by
  constructor
  · rintro ⟨_, hdvd⟩
    have hcond : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1) := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      exact (prime_dvd_giugaSum_iff hn hp_prime hpn).mp (dvd_trans hpn hdvd)
    have hsq : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans
        (dvd_mul_left p p) hpp, by omega⟩
      have hp_dvd_m : p ∣ (n / p - 1) := (hcond p hmem).2
      have hp_dvd_np : p ∣ n / p := by
        rcases hpp with ⟨k, rfl⟩
        rw [mul_assoc, Nat.mul_div_right _ hp.pos]
        exact dvd_mul_right p k
      have hnp_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) (dvd_trans
        (dvd_mul_left p p) hpp)) hp.pos
      have h1 : p ∣ 1 := by
        have := Nat.dvd_sub hp_dvd_np hp_dvd_m
        rwa [Nat.sub_sub_self hnp_pos] at this
      exact hp.not_dvd_one h1
    exact ⟨⟨hcomp, hn, fun p hp => (hcond p hp).2⟩,
      ⟨hcomp, hn, hsq, fun p hp => (hcond p hp).1⟩⟩
  · rintro ⟨⟨_, _, hweak⟩, ⟨_, _, hsq, hcarm⟩⟩
    refine ⟨hn, ?_⟩
    have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    conv_lhs => rw [← hprod]
    refine prod_primes_dvd_of_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p hp => ?_)
    exact (prime_dvd_giugaSum_iff hn (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)).mpr ⟨hcarm p hp, hweak p hp⟩

/-- Every Giuga counterexample `n` is **odd** (`n % 2 = 1`), and every prime factor `p ∣ n`
satisfies `3 ≤ p`. -/
theorem isGiugaCounterexample_odd {n : ℕ} (hn : IsGiugaCounterexample n) :
    n % 2 = 1 ∧ ∀ p ∈ n.primeFactors, 3 ≤ p := by
  rcases hn with ⟨hcomp, hsum⟩
  have h2 : 2 ≤ n := hsum.1
  obtain ⟨_, hcarm⟩ := (isGiugaCounterexample_iff h2 hcomp).mp hsum
  have hsq : Squarefree n := hcarm.2.2.1
  have hodd_prime : ∃ p ∈ n.primeFactors, 3 ≤ p := by
    by_contra hnone
    push Not at hnone
    have hsub : n.primeFactors ⊆ {2} := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ 2 := by
        have := hnone p hp
        omega
      have : p = 2 := le_antisymm hp_le hp_prime.two_le
      simp [this]
    have hprod : n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    have hle : n ≤ 2 := by
      rw [hprod]
      calc ∏ p ∈ n.primeFactors, p
          ≤ ∏ p ∈ ({2} : Finset ℕ), p := by
            apply Finset.prod_le_prod_of_subset_of_one_le hsub
            intro p hp _
            rw [Finset.mem_singleton.mp hp]
            norm_num
        _ = 2 := by simp
    have : n = 2 := by omega
    subst this
    exact hcomp Nat.prime_two
  rcases hodd_prime with ⟨p, hp_mem, hp3⟩
  have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  have h2_dvd_pm1 : 2 ∣ (p - 1) := by omega
  have h2_dvd_nm1 : 2 ∣ (n - 1) := dvd_trans h2_dvd_pm1 (hcarm.2.2.2 p hp_mem)
  have hn_odd : n % 2 = 1 := by omega
  refine ⟨hn_odd, fun q hq => ?_⟩
  have hq_prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd := Nat.dvd_of_mem_primeFactors hq
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    subst hq2
    omega
  have := hq_prime.two_le
  omega

/-- **Carmichael–Giuga Normality Law**: for any Giuga counterexample `n` and any two prime
factors `p, q ∈ n.primeFactors`, `¬ (p ∣ q - 1)`. -/
theorem isGiugaCounterexample_normal {n : ℕ} (hn : IsGiugaCounterexample n)
    {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) :
    ¬ (p ∣ (q - 1)) := by
  intro hdvd
  rcases hn with ⟨hcomp, hsum⟩
  obtain ⟨_, hcarm⟩ := (isGiugaCounterexample_iff hsum.1 hcomp).mp hsum
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hq_dvd_nm1 : (q - 1) ∣ (n - 1) := hcarm.2.2.2 q hq
  have hp_dvd_nm1 : p ∣ (n - 1) := dvd_trans hdvd hq_dvd_nm1
  have hp_dvd_1 : p ∣ 1 := by
    have h1 : 1 ≤ n := by have := hsum.1; omega
    have := Nat.dvd_sub hp_dvd_n hp_dvd_nm1
    rwa [Nat.sub_sub_self h1] at this
  exact hp_prime.not_dvd_one hp_dvd_1

end TruthMines.Results.GiugaPrimalityConjecture
