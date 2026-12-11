import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Exact Valuation Classification of Wieferich Numbers, OEIS A077816 Finiteness Equivalence, and Complete Resolution of MathOverflow Problem 435208

For an integer base `a ≥ 2`, an integer `n ≥ 1` coprime to `a` is a **Wieferich number** in base `a`
(OEIS A077816 for `a = 2`) if `n^2 ∣ (a ^ φ(n) - 1)`, and a **non-Wieferich number** otherwise;
when `n = p` is an odd prime, this recovers **Wieferich primes** (`p^2 ∣ (a ^ (p - 1) - 1)`).

This module proves in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`):
1. **Odd-Prime Lifting-the-Exponent (`padicValNat_pow_sub_one_odd`)**: for every odd prime `p`,
   `b ≥ 2` with `p ∣ (b - 1)`, and `m ≥ 1`,
   `padicValNat p (b ^ m - 1) = padicValNat p (b - 1) + padicValNat p m`.
2. **Exact Local-Global Criterion for All Odd Wieferich Numbers (`isWieferichNumber_odd_iff`)**:
   for every `a ≥ 2` and odd `n ≥ 1` coprime to `a`,
   `IsWieferichNumber a n ↔ ∀ p ∈ n.primeFactors,
     padicValNat p n + 1 ≤ padicValNat p (a ^ (p - 1) - 1) +
       ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1)`.
   When `Even a` (in particular `a = 2`), `Nat.Coprime a n` automatically forces `Odd n`, so this
   characterizes **all** Wieferich numbers in every even base (`isWieferichNumber_even_base_iff`).
3. **Largest-Prime-Factor Rigidity and OEIS A077816 Finiteness Equivalence
   (`maxPrimeFactor_isWieferichPrime`, `finite_odd_wieferichNumbers_iff_finite_wieferichPrimes`,
   `finite_wieferichNumbers_base_two_iff`)**:
   the largest prime factor of every odd Wieferich number `n > 1` in base `a ≥ 2` is necessarily an
   odd Wieferich prime in base `a`. Consequently, the set of odd Wieferich numbers in base `a` is
   finite **if and only if** the set of odd Wieferich primes in base `a` is finite (settling the
   OEIS A077816 finiteness claim for `a = 2` and all bases `a ≥ 2`).
4. **Complete Tripartite Resolution of Open MathOverflow Question `mo-435208`**:
   - **Unconditional Disproof of Q3 (`exists_odd_nonWieferichNumber_minFac_ge`)**: for **every**
     base `a ≥ 2` and **every** bound `B` (with zero hypothesis on Wieferich primes, even if every
     prime were Wieferich), `n = q ^ padicValNat q (a ^ (q - 1) - 1)` for any odd prime
     `q ≥ max B (a + 3)` is an odd non-Wieferich number with `n.minFac = q ≥ B`.
   - **Sharp Positive Q3 Dichotomy for Squarefree Non-Wieferich Numbers
     (`squarefree_odd_nonWieferichNumber_minFac_le`)**: if every odd non-Wieferich prime in base
     `a ≥ 2` is `≤ M`, then every squarefree odd non-Wieferich number `n` in base `a` satisfies
     `n.minFac ≤ M` (and carries a prime factor `p ∈ S_NW(a)` with no `q ∣ n` satisfying
     `q ≡ 1 (mod p)`).
   - **Elementary Primorial Q1 Infinitude
     (`infinite_squarefree_odd_nonWieferichNumbers_of_nonWieferichPrime`,
     `infinite_squarefree_nonWieferichNumbers_base_two`)**: whenever at least one odd non-Wieferich
     prime exists in base `a ≥ 2` (unconditionally true for `a = 2` at `p = 3`), factoring
     `2 * p * a * k! - 1` modulo `p` yields infinitely many squarefree odd non-Wieferich numbers
     `n = p * q` with arbitrarily large prime factor `q`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.WieferichNumbersAndAbcBounds

/-! ## Core definitions -/

/-- An odd prime `p` coprime to `a` is a **Wieferich prime** in base `a` if
`p^2 ∣ (a ^ (p - 1) - 1)`. -/
def IsWieferichPrime (a p : ℕ) : Prop :=
  Nat.Prime p ∧ Odd p ∧ Nat.Coprime a p ∧ p ^ 2 ∣ a ^ (p - 1) - 1

/-- An odd prime `p` coprime to `a` is a **non-Wieferich prime** in base `a` if
`¬ p^2 ∣ (a ^ (p - 1) - 1)`. -/
def IsNonWieferichPrime (a p : ℕ) : Prop :=
  Nat.Prime p ∧ Odd p ∧ Nat.Coprime a p ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1

/-- A positive integer `n` coprime to `a` is a **Wieferich number** in base `a`
(OEIS A077816 for `a = 2`) if `n^2 ∣ (a ^ φ(n) - 1)`. -/
def IsWieferichNumber (a n : ℕ) : Prop :=
  1 ≤ n ∧ Nat.Coprime a n ∧ n ^ 2 ∣ a ^ Nat.totient n - 1

/-- A positive integer `n` coprime to `a` is a **non-Wieferich number** in base `a`
if `¬ n^2 ∣ (a ^ φ(n) - 1)`. -/
def IsNonWieferichNumber (a n : ℕ) : Prop :=
  1 ≤ n ∧ Nat.Coprime a n ∧ ¬ n ^ 2 ∣ a ^ Nat.totient n - 1

theorem isWieferichNumber_one (a : ℕ) : IsWieferichNumber a 1 := by
  refine ⟨le_rfl, Nat.coprime_one_right a, ?_⟩
  simp

theorem isWieferichNumber_prime_iff {a p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    IsWieferichNumber a p ↔ IsWieferichPrime a p := by
  simp only [IsWieferichNumber, IsWieferichPrime, Nat.totient_prime hp]
  exact ⟨fun ⟨_, hcop, hdvd⟩ => ⟨hp, hodd, hcop, hdvd⟩,
    fun ⟨_, _, hcop, hdvd⟩ => ⟨hp.one_le, hcop, hdvd⟩⟩

theorem odd_of_even_coprime {a n : ℕ} (ha : Even a) (hcop : Nat.Coprime a n) : Odd n := by
  rw [Nat.odd_iff]
  by_contra hne
  have h2n : 2 ∣ n := by omega
  rcases ha with ⟨k, rfl⟩
  have h2a : 2 ∣ k + k := ⟨k, by ring⟩
  have h21 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h2a h2n
  omega

theorem odd_of_dvd_odd {m d : ℕ} (hm : Odd m) (hd : d ∣ m) : Odd d := by
  rcases hd with ⟨k, rfl⟩
  exact (Nat.odd_mul.mp hm).1

theorem prime_ge_three_of_odd {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) : 3 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  rcases hodd with ⟨k, hk⟩
  omega

/-! ## Pure-kernel odd-prime Lifting-the-Exponent (LTE) -/

theorem geom_sum_mul_sub_one (b u : ℕ) (hb : 1 ≤ b) :
    (∑ i ∈ Finset.range u, b ^ i) * (b - 1) = b ^ u - 1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    have hbu : 1 ≤ b ^ u := Nat.one_le_pow u b hb
    have hbu1 : 1 ≤ b ^ u * b := Nat.mul_pos hbu hb
    zify [hb, hbu, hbu1]
    ring

private lemma pow_mod_eq_one_of_dvd_sub_one {p b : ℕ} (hb : 1 ≤ b) (hpb : p ∣ b - 1) :
    ∀ i : ℕ, b ^ i % p = 1 % p := by
  rcases hpb with ⟨k, hk⟩
  have hb_eq : b = 1 + p * k := by omega
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, hb_eq, Nat.add_mul_mod_self_left, Nat.mul_mod_mod]
    simp

private lemma sum_pow_mod_eq_of_dvd_sub_one {p b : ℕ} (hb : 1 ≤ b) (hpb : p ∣ b - 1) (u : ℕ) :
    (∑ i ∈ Finset.range u, b ^ i) % p = u % p := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_mod_eq_one_of_dvd_sub_one hb hpb u,
      ← Nat.add_mod]

/-- **Step 1 of LTE**: prime-to-`p` exponents preserve `p`-adic valuation of `b - 1`. -/
theorem padicValNat_pow_sub_one_of_not_dvd {p b u : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b)
    (hpb : p ∣ b - 1) (hu : 1 ≤ u) (hpu : ¬ p ∣ u) :
    padicValNat p (b ^ u - 1) = padicValNat p (b - 1) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [← geom_sum_mul_sub_one b u (by omega)]
  have hsum_pos : 0 < ∑ i ∈ Finset.range u, b ^ i := by
    have h0 : 0 ∈ Finset.range u := Finset.mem_range.mpr (by omega)
    have hle : b ^ 0 ≤ ∑ i ∈ Finset.range u, b ^ i :=
      Finset.single_le_sum (f := fun i => b ^ i) (fun _ _ => Nat.zero_le _) h0
    exact lt_of_lt_of_le Nat.zero_lt_one (by simpa using hle)
  have hnot_dvd_sum : ¬ p ∣ ∑ i ∈ Finset.range u, b ^ i := by
    rw [Nat.dvd_iff_mod_eq_zero, sum_pow_mod_eq_of_dvd_sub_one (by omega) hpb u]
    exact fun h => hpu (Nat.dvd_iff_mod_eq_zero.mpr h)
  rw [padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd hnot_dvd_sum, zero_add]

/-- **Step 2 of LTE**: raising to an odd prime power `p` increments the `p`-adic valuation by `1`. -/
theorem padicValNat_pow_prime_sub_one_odd {p x : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hx : 2 ≤ x) (hpx : p ∣ x - 1) :
    padicValNat p (x ^ p - 1) = padicValNat p (x - 1) + 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  set r := padicValNat p (x - 1)
  have hx1_ne : x - 1 ≠ 0 := by omega
  have hr1 : 1 ≤ r := by
    have h1 : p ^ 1 ∣ x - 1 := by simpa using hpx
    exact (padicValNat_dvd_iff_le hx1_ne).mp h1
  obtain ⟨c, hc⟩ : p ^ r ∣ x - 1 := pow_padicValNat_dvd
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hc
    exact hx1_ne hc
  have hpc : ¬ p ∣ c := by
    intro hdvd
    rcases hdvd with ⟨d, rfl⟩
    have hsucc : p ^ (r + 1) ∣ x - 1 := ⟨d, by rw [hc, pow_succ]; ring⟩
    have hle : r + 1 ≤ r := (padicValNat_dvd_iff_le hx1_ne).mp hsucc
    omega
  set y := p ^ r * c
  have hxy : x = y + 1 := by omega
  obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  have hexp : (y + 1) ^ p = 1 + p * y + ∑ j ∈ Finset.range (m + 1), p.choose (j + 2) * y ^ (j + 2) := by
    rw [add_pow]
    simp only [Nat.cast_id, one_pow, mul_one]
    rw [hm, show m + 2 + 1 = m + 1 + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [← hm, zero_add, pow_zero, Nat.choose_zero_right, mul_one, pow_one,
      Nat.choose_one_right]
    have hsum : ∑ x ∈ Finset.range (m + 1), y ^ (x + (1 + 1)) * p.choose (x + (1 + 1)) =
        ∑ j ∈ Finset.range (m + 1), p.choose (j + 2) * y ^ (j + 2) :=
      Finset.sum_congr rfl fun j _ => by ring_nf
    rw [hsum]
    ring
  have hxp_sub : x ^ p - 1 = p * y + ∑ j ∈ Finset.range (m + 1), p.choose (j + 2) * y ^ (j + 2) := by
    rw [hxy, hexp]
    omega
  have htail_dvd : p ^ (r + 2) ∣ ∑ j ∈ Finset.range (m + 1), p.choose (j + 2) * y ^ (j + 2) := by
    refine Finset.dvd_sum ?_
    intro j hj
    have hj_lt : j < m + 1 := Finset.mem_range.mp hj
    have hy_pow : p ^ (r * (j + 2)) ∣ y ^ (j + 2) := by
      dsimp [y]
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_right _ _
    by_cases hjp : j + 2 < p
    · have hch : p ∣ p.choose (j + 2) := Nat.Prime.dvd_choose_self hp (by omega) hjp
      have hr_le : r + 1 ≤ r * (j + 2) := by nlinarith
      have hy_r1 : p ^ (r + 1) ∣ y ^ (j + 2) := dvd_trans (Nat.pow_dvd_pow p hr_le) hy_pow
      have hmul : p * p ^ (r + 1) ∣ p.choose (j + 2) * y ^ (j + 2) := mul_dvd_mul hch hy_r1
      simpa [pow_succ'] using hmul
    · have hj_eq : j + 2 = p := by omega
      rw [hj_eq] at hy_pow ⊢
      have hr_le : r + 2 ≤ r * p := by nlinarith
      exact dvd_trans (Nat.pow_dvd_pow p hr_le) (dvd_trans hy_pow (dvd_mul_left _ _))
  rcases htail_dvd with ⟨t, ht⟩
  have hpy : p * y = p ^ (r + 1) * c := by
    dsimp [y]
    rw [pow_succ']
    ring
  have hfact : x ^ p - 1 = p ^ (r + 1) * (c + p * t) := by
    rw [hxp_sub, hpy, ht, pow_succ _ (r + 1)]
    ring
  have hcpt_ne : c + p * t ≠ 0 := by omega
  have hnot_dvd_cpt : ¬ p ∣ c + p * t := by
    intro hdvd
    exact hpc ((Nat.dvd_add_iff_left (dvd_mul_right p t)).mpr hdvd)
  rw [hfact, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hcpt_ne,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnot_dvd_cpt, add_zero]

private lemma padicValNat_pow_prime_pow_sub_one_odd {p x : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hx : 2 ≤ x) (hpx : p ∣ x - 1) :
    ∀ k : ℕ, padicValNat p (x ^ (p ^ k) - 1) = padicValNat p (x - 1) + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_ge : 2 ≤ x ^ (p ^ k) := by
      have hp_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      calc 2 ≤ x ^ 1 := by simp [hx]
        _ ≤ x ^ (p ^ k) := Nat.pow_le_pow_right (by omega) hp_pos
    have hdvd_k : p ∣ x ^ (p ^ k) - 1 := by
      rw [← geom_sum_mul_sub_one x (p ^ k) (by omega)]
      exact dvd_mul_of_dvd_right hpx _
    rw [pow_succ, pow_mul, padicValNat_pow_prime_sub_one_odd hp hodd hpow_ge hdvd_k, ih, add_assoc]

/-- **Odd-Prime Lifting-the-Exponent Lemma**: for every odd prime `p`, integer `b ≥ 2` with
`p ∣ b - 1`, and positive exponent `m ≥ 1`,
`padicValNat p (b ^ m - 1) = padicValNat p (b - 1) + padicValNat p m`. -/
theorem padicValNat_pow_sub_one_odd {p b m : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hb : 2 ≤ b) (hpb : p ∣ b - 1) (hm : 1 ≤ m) :
    padicValNat p (b ^ m - 1) = padicValNat p (b - 1) + padicValNat p m := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  set k := padicValNat p m
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨u, hu⟩ : p ^ k ∣ m := pow_padicValNat_dvd
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, mul_zero] at hu
    exact hm_ne hu
  have hpu : ¬ p ∣ u := by
    intro hdvd
    rcases hdvd with ⟨v, rfl⟩
    have hsucc : p ^ (k + 1) ∣ m := ⟨v, by rw [hu, pow_succ]; ring⟩
    have hle : k + 1 ≤ k := (padicValNat_dvd_iff_le hm_ne).mp hsucc
    omega
  have hbu_ge : 2 ≤ b ^ u := by
    calc 2 ≤ b ^ 1 := by simp [hb]
      _ ≤ b ^ u := Nat.pow_le_pow_right (by omega) hu_pos
  have hbu_dvd : p ∣ b ^ u - 1 := by
    rw [← geom_sum_mul_sub_one b u (by omega)]
    exact dvd_mul_of_dvd_right hpb _
  rw [hu, mul_comm, pow_mul,
    padicValNat_pow_prime_pow_sub_one_odd hp hodd hbu_ge hbu_dvd k,
    padicValNat_pow_sub_one_of_not_dvd hp hb hpb hu_pos hpu]

/-! ## Fermat divisibility and prime-factorization totient identities -/

theorem prime_dvd_pow_pred_sub_one {a p : ℕ} (hp : Nat.Prime p) (ha : 1 ≤ a)
    (hcop : Nat.Coprime a p) : p ∣ a ^ (p - 1) - 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hnot_dvd : ¬ p ∣ a := by
    intro hdvd
    have h1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p)
    exact hp.not_dvd_one h1
  have ha0 : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  rw [← ZMod.natCast_eq_zero_iff]
  have hle : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, hflt, sub_self]

private lemma coprime_pow_prod_primes {p : ℕ} {s : Finset ℕ} (hp : Nat.Prime p)
    (hps : p ∉ s) (hs : ∀ q ∈ s, Nat.Prime q) (k : ℕ) (e : ℕ → ℕ) :
    Nat.Coprime (p ^ k) (∏ q ∈ s, q ^ e q) := by
  refine Nat.Coprime.prod_right fun q hqs => ?_
  have hq : Nat.Prime q := hs q hqs
  have hne : p ≠ q := fun h => hps (h ▸ hqs)
  exact ((Nat.coprime_primes hp hq).mpr hne).pow k (e q)

theorem prod_primeFactors_pow_padicValNat : ∀ {n : ℕ}, 1 ≤ n →
    ∏ q ∈ n.primeFactors, q ^ padicValNat q n = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have : Fact (Nat.Prime p) := ⟨hp⟩
      set k := padicValNat p n
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hk_pos : 1 ≤ k := by
        have hp1 : p ^ 1 ∣ n := by simpa using hpn
        exact (padicValNat_dvd_iff_le (by omega)).mp hp1
      obtain ⟨m, hm⟩ : p ^ k ∣ n := pow_padicValNat_dvd
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hnot_pm : ¬ p ∣ m := by
        intro hdvd
        rcases hdvd with ⟨r, rfl⟩
        have hsucc : p ^ (k + 1) ∣ n := ⟨r, by rw [hm, pow_succ]; ring⟩
        have hle : k + 1 ≤ k := (padicValNat_dvd_iff_le (by omega)).mp hsucc
        omega
      have hpk_ge2 : 2 ≤ p ^ k := by
        calc 2 ≤ p ^ 1 := by simp [hp.two_le]
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
          _ = n := hm.symm
      have hcop_pkm : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr hnot_pm).pow_left k
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hm, Nat.Coprime.primeFactors_mul hcop_pkm,
          Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.singleton_union]
      have hnot_mem : p ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact fun h => hnot_pm h.2.1
      rw [hpf_eq, Finset.prod_insert hnot_mem]
      have hvp : padicValNat p n = k := rfl
      have hrest : ∏ q ∈ m.primeFactors, q ^ padicValNat q n =
          ∏ q ∈ m.primeFactors, q ^ padicValNat q m := by
        refine Finset.prod_congr rfl fun q hqm => ?_
        have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors hqm
        have : Fact (Nat.Prime q) := ⟨hq⟩
        have hne : q ≠ p := fun h => hnot_mem (h ▸ hqm)
        have hnot_qpk : ¬ q ∣ p ^ k := fun hd =>
          hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))
        rw [hm, padicValNat.mul (by omega) (by omega),
          padicValNat.eq_zero_of_not_dvd hnot_qpk, zero_add]
      rw [hvp, hrest, ih m hm_lt hm_pos, ← hm]

private lemma totient_prod_prime_pows {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q)
    {e : ℕ → ℕ} (he : ∀ q ∈ s, 1 ≤ e q) :
    Nat.totient (∏ q ∈ s, q ^ e q) = ∏ q ∈ s, (q ^ (e q - 1) * (q - 1)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p t hpt ih =>
    have hp : Nat.Prime p := hs p (Finset.mem_cons_self p t)
    have hpe : 1 ≤ e p := he p (Finset.mem_cons_self p t)
    have ht : ∀ q ∈ t, Nat.Prime q := fun q hq => hs q (Finset.mem_cons_of_mem hq)
    have hte : ∀ q ∈ t, 1 ≤ e q := fun q hq => he q (Finset.mem_cons_of_mem hq)
    rw [Finset.prod_cons, Finset.prod_cons,
      Nat.totient_mul (coprime_pow_prod_primes hp hpt ht (e p) e),
      Nat.totient_prime_pow hp hpe, ih ht hte]

private lemma padicValNat_prod_pos {p : ℕ} [Fact (Nat.Prime p)] {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ q ∈ s, f q ≠ 0) :
    padicValNat p (∏ q ∈ s, f q) = ∑ q ∈ s, padicValNat p (f q) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons q t hqt ih =>
    have hfq : f q ≠ 0 := hf q (Finset.mem_cons_self q t)
    have hft : ∀ r ∈ t, f r ≠ 0 := fun r hr => hf r (Finset.mem_cons_of_mem hr)
    have hprod_ne : (∏ r ∈ t, f r) ≠ 0 := Finset.prod_ne_zero_iff.mpr hft
    rw [Finset.prod_cons, Finset.sum_cons, padicValNat.mul hfq hprod_ne, ih hft]

/-- Exact `p`-adic valuation of `a ^ φ(n) - 1` at any **odd** prime factor `p` of `n`
(valid for all `n ≥ 1`, odd or even, whenever `a ≥ 2` is coprime to `p`). -/
theorem padicValNat_pow_totient_sub_one {a n p : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n)
    (hp_mem : p ∈ n.primeFactors) (hodd_p : Odd p) (hcop_p : Nat.Coprime a p) :
    padicValNat p (a ^ Nat.totient n - 1) =
      padicValNat p (a ^ (p - 1) - 1) + (padicValNat p n - 1) +
        ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1) := by
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd_p
  have hprimes : ∀ q ∈ n.primeFactors, Nat.Prime q :=
    fun _ hq => Nat.prime_of_mem_primeFactors hq
  have hexp_pos : ∀ q ∈ n.primeFactors, 1 ≤ padicValNat q n := by
    intro q hq
    have : Fact (Nat.Prime q) := ⟨hprimes q hq⟩
    have hqn : q ^ 1 ∣ n := by simpa using Nat.dvd_of_mem_primeFactors hq
    exact (padicValNat_dvd_iff_le (by omega)).mp hqn
  have htot : Nat.totient n = ∏ q ∈ n.primeFactors, (q ^ (padicValNat q n - 1) * (q - 1)) := by
    conv_lhs => rw [← prod_primeFactors_pow_padicValNat hn]
    exact totient_prod_prime_pows hprimes hexp_pos
  set M := p ^ (padicValNat p n - 1) *
    ∏ q ∈ n.primeFactors.erase p, (q ^ (padicValNat q n - 1) * (q - 1))
  have htot_split : Nat.totient n = (p - 1) * M := by
    rw [htot, ← Finset.mul_prod_erase n.primeFactors _ hp_mem]
    dsimp [M]
    ring
  have hterm_ne : ∀ q ∈ n.primeFactors.erase p, q ^ (padicValNat q n - 1) * (q - 1) ≠ 0 := by
    intro q hq
    have hqp : Nat.Prime q := hprimes q (Finset.mem_of_mem_erase hq)
    have hq2 : 2 ≤ q := hqp.two_le
    exact mul_ne_zero (pow_ne_zero _ hqp.ne_zero) (by omega)
  have hM_pos : 1 ≤ M := by
    have hp_pow_pos : 0 < p ^ (padicValNat p n - 1) := pow_pos hp.pos _
    have hprod_ne : (∏ q ∈ n.primeFactors.erase p, (q ^ (padicValNat q n - 1) * (q - 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hterm_ne
    exact Nat.mul_pos hp_pow_pos (Nat.pos_of_ne_zero hprod_ne)
  have hb_ge : 2 ≤ a ^ (p - 1) := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpb : p ∣ a ^ (p - 1) - 1 := prime_dvd_pow_pred_sub_one hp (by omega) hcop_p
  rw [htot_split, pow_mul, padicValNat_pow_sub_one_odd hp hodd_p hb_ge hpb hM_pos]
  have hvalM : padicValNat p M = (padicValNat p n - 1) +
      ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1) := by
    dsimp [M]
    have hprod_ne : (∏ q ∈ n.primeFactors.erase p, (q ^ (padicValNat q n - 1) * (q - 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hterm_ne
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hprod_ne, padicValNat.prime_pow,
      padicValNat_prod_pos hterm_ne]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : Nat.Prime q := hprimes q (Finset.mem_of_mem_erase hq)
    have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    have hnot_dvd_qpow : ¬ p ∣ q ^ (padicValNat q n - 1) := by
      intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hdvd))
    have hq2 : 2 ≤ q := hqp.two_le
    rw [padicValNat.mul (pow_ne_zero _ hqp.ne_zero) (by omega),
      padicValNat.eq_zero_of_not_dvd hnot_dvd_qpow, zero_add]
  rw [hvalM, add_assoc]

/-! ## Master Local-Global Criterion for Wieferich Numbers -/

private lemma coprime_mul_dvd_iff {x y m : ℕ} (hcop : Nat.Coprime x y) :
    x * y ∣ m ↔ x ∣ m ∧ y ∣ m :=
  ⟨fun h => ⟨dvd_trans (dvd_mul_right x y) h, dvd_trans (dvd_mul_left y x) h⟩,
   fun ⟨hx, hy⟩ => hcop.mul_dvd_of_dvd_of_dvd hx hy⟩

/-- **Exact Local-Global Criterion for All Odd Wieferich Numbers**: for every base `a ≥ 2` and
every odd `n ≥ 1` coprime to `a`, `n` is a Wieferich number (`n^2 ∣ (a ^ φ(n) - 1)`) if and only
if at every prime factor `p` of `n`,
`padicValNat p n + 1 ≤ padicValNat p (a ^ (p - 1) - 1) + ∑_{q ∣ n, q ≠ p} padicValNat p (q - 1)`. -/
theorem isWieferichNumber_odd_iff {a n : ℕ} (ha : 2 ≤ a) (hodd : Odd n) :
    IsWieferichNumber a n ↔
      1 ≤ n ∧ Nat.Coprime a n ∧
      ∀ p ∈ n.primeFactors,
        padicValNat p n + 1 ≤
          padicValNat p (a ^ (p - 1) - 1) +
            ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1) := by
  unfold IsWieferichNumber
  refine and_congr_right fun hn => and_congr_right fun hcop => ?_
  have htot_pos : 1 ≤ Nat.totient n := Nat.totient_pos.mpr hn
  have hpow_ge : 2 ≤ a ^ Nat.totient n := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ Nat.totient n := Nat.pow_le_pow_right (by omega) htot_pos
  have hM_ne : a ^ Nat.totient n - 1 ≠ 0 := by omega
  have hnsq : n ^ 2 = ∏ p ∈ n.primeFactors, p ^ (2 * padicValNat p n) := by
    conv_lhs => rw [← prod_primeFactors_pow_padicValNat hn, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hdvd_sub : ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      ((∏ p ∈ s, p ^ (2 * padicValNat p n)) ∣ (a ^ Nat.totient n - 1) ↔
        ∀ p ∈ s, p ^ (2 * padicValNat p n) ∣ (a ^ Nat.totient n - 1)) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons p t hpt ih =>
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors (hs (Finset.mem_cons_self p t))
      have ht_sub : t ⊆ n.primeFactors := fun q hq => hs (Finset.mem_cons_of_mem hq)
      have ht_primes : ∀ q ∈ t, Nat.Prime q :=
        fun q hq => Nat.prime_of_mem_primeFactors (ht_sub hq)
      have hcop_pt : Nat.Coprime (p ^ (2 * padicValNat p n))
          (∏ q ∈ t, q ^ (2 * padicValNat q n)) :=
        coprime_pow_prod_primes hp hpt ht_primes _ _
      rw [Finset.prod_cons, Finset.forall_mem_cons, coprime_mul_dvd_iff hcop_pt, ih ht_sub]
  rw [hnsq, hdvd_sub n.primeFactors (Finset.Subset.refl _)]
  refine forall₂_congr fun p hp_mem => ?_
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hodd_p : Odd p := odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hp_mem)
  have hcop_p : Nat.Coprime a p := hcop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp_mem)
  have hvp_pos : 1 ≤ padicValNat p n := by
    have hp1 : p ^ 1 ∣ n := by simpa using Nat.dvd_of_mem_primeFactors hp_mem
    exact (padicValNat_dvd_iff_le (by omega)).mp hp1
  rw [padicValNat_dvd_iff_le hM_ne, padicValNat_pow_totient_sub_one ha hn hp_mem hodd_p hcop_p]
  omega

/-- For **every even base `a ≥ 2`** (including `a = 2`, OEIS A077816), `Nat.Coprime a n`
automatically implies `Odd n`, so the local-global criterion characterizes **all** Wieferich
numbers without an extra parity hypothesis. -/
theorem isWieferichNumber_even_base_iff {a n : ℕ} (ha : 2 ≤ a) (heven : Even a) :
    IsWieferichNumber a n ↔
      1 ≤ n ∧ Nat.Coprime a n ∧
      ∀ p ∈ n.primeFactors,
        padicValNat p n + 1 ≤
          padicValNat p (a ^ (p - 1) - 1) +
            ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1) := by
  by_cases hcop : Nat.Coprime a n
  · exact isWieferichNumber_odd_iff ha (odd_of_even_coprime heven hcop)
  · simp [IsWieferichNumber, hcop]

/-! ## Largest-Prime-Factor Rigidity and OEIS A077816 Finiteness Equivalence -/

/-- **Largest-Prime-Factor Rigidity**: for every base `a ≥ 2` and every odd Wieferich number
`n > 1`, the largest prime factor of `n` is necessarily an odd Wieferich prime in base `a`. -/
theorem maxPrimeFactor_isWieferichPrime {a n : ℕ} (ha : 2 ≤ a) (hn : 2 ≤ n) (hodd : Odd n)
    (hw : IsWieferichNumber a n) :
    ∃ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) ∧
      IsWieferichPrime a p ∧ padicValNat p n + 1 ≤ padicValNat p (a ^ (p - 1) - 1) := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set p := n.primeFactors.max' hne
  have hp_mem : p ∈ n.primeFactors := Finset.max'_mem _ hne
  have hp_max : ∀ q ∈ n.primeFactors, q ≤ p := fun q hq => Finset.le_max' _ q hq
  obtain ⟨hn1, hcop, hcrit⟩ := (isWieferichNumber_odd_iff ha hodd).mp hw
  have hineq := hcrit p hp_mem
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hodd_p : Odd p := odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hp_mem)
  have hcop_p : Nat.Coprime a p := hcop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp_mem)
  have hsum_zero : ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hq_ne : q ≠ p := Finset.ne_of_mem_erase hq
    have hq_le : q ≤ p := hp_max q hq_mem
    have hq_ge : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq_mem).two_le
    have hnot_dvd : ¬ p ∣ q - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact padicValNat.eq_zero_of_not_dvd hnot_dvd
  rw [hsum_zero, add_zero] at hineq
  have hvp_pos : 1 ≤ padicValNat p n := by
    have hp1 : p ^ 1 ∣ n := by simpa using Nat.dvd_of_mem_primeFactors hp_mem
    exact (padicValNat_dvd_iff_le (by omega)).mp hp1
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd_p
  have ha_pow : 2 ≤ a ^ (p - 1) := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2_dvd : p ^ 2 ∣ a ^ (p - 1) - 1 :=
    (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
  exact ⟨p, hp_mem, hp_max, ⟨hp, hodd_p, hcop_p, hp2_dvd⟩, hineq⟩

/-- **OEIS A077816 Finiteness Equivalence (All Bases `a ≥ 2`)**: the set of odd Wieferich numbers
in base `a` is finite if and only if the set of odd Wieferich primes in base `a` is finite. -/
theorem finite_odd_wieferichNumbers_iff_finite_wieferichPrimes {a : ℕ} (ha : 2 ≤ a) :
    {n : ℕ | Odd n ∧ IsWieferichNumber a n}.Finite ↔ {p : ℕ | IsWieferichPrime a p}.Finite := by
  constructor
  · intro hfin
    refine hfin.subset fun p hp => ?_
    exact ⟨hp.2.1, (isWieferichNumber_prime_iff hp.1 hp.2.1).mpr hp⟩
  · intro hfin
    set P₀ := hfin.toFinset.sup id
    let E : ℕ → ℕ := fun p =>
      padicValNat p (a ^ (p - 1) - 1) + ∑ q ∈ Finset.Icc 2 P₀, padicValNat p (q - 1)
    set S := (Finset.Icc 2 P₀).filter Nat.Prime
    set N_bound := ∏ p ∈ S, p ^ E p
    have hN_pos : 0 < N_bound := by
      refine Finset.prod_pos fun p hpS => ?_
      have hp : Nat.Prime p := (Finset.mem_filter.mp hpS).2
      exact pow_pos hp.pos _
    refine (Set.finite_Iic (max 1 N_bound)).subset fun n ⟨hodd, hw⟩ => ?_
    simp only [Set.mem_Iic]
    by_cases hn2 : n < 2
    · have hn1 : 1 ≤ n := hw.1
      omega
    · push Not at hn2
      obtain ⟨p_max, hp_max_mem, hp_max_le, hwp_max, _⟩ :=
        maxPrimeFactor_isWieferichPrime ha hn2 hodd hw
      have hp_max_le_P0 : p_max ≤ P₀ :=
        Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hwp_max)
      obtain ⟨_, _, hcrit⟩ := (isWieferichNumber_odd_iff ha hodd).mp hw
      have hsub : n.primeFactors ⊆ S := by
        intro p hp_mem
        have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩, hp⟩
        exact le_trans (hp_max_le p hp_mem) hp_max_le_P0
      have hdvd : n ∣ N_bound := by
        rw [← prod_primeFactors_pow_padicValNat hw.1]
        have hsub_dvd : (∏ p ∈ n.primeFactors, p ^ E p) ∣ (∏ p ∈ S, p ^ E p) :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun p hp_mem => ?_) hsub_dvd
        refine Nat.pow_dvd_pow p ?_
        have hineq := hcrit p hp_mem
        have herase_sub : n.primeFactors.erase p ⊆ Finset.Icc 2 P₀ := by
          intro q hq
          have hqS := hsub (Finset.mem_of_mem_erase hq)
          exact (Finset.mem_filter.mp hqS).1
        have hsum_le : ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1) ≤
            ∑ q ∈ Finset.Icc 2 P₀, padicValNat p (q - 1) :=
          Finset.sum_le_sum_of_subset herase_sub
        dsimp [E]
        omega
      exact le_trans (Nat.le_of_dvd hN_pos hdvd) (le_max_right 1 N_bound)

/-- **OEIS A077816 Exact Finiteness Equivalence (`a = 2`)**: the sequence of base-`2` Wieferich
numbers (`2^φ(n) ≡ 1 (mod n^2)`, `gcd(2, n) = 1`) is finite if and only if there are finitely many
base-`2` Wieferich primes. -/
theorem finite_wieferichNumbers_base_two_iff :
    {n : ℕ | IsWieferichNumber 2 n}.Finite ↔ {p : ℕ | IsWieferichPrime 2 p}.Finite := by
  have hset : {n : ℕ | IsWieferichNumber 2 n} = {n : ℕ | Odd n ∧ IsWieferichNumber 2 n} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hw => ⟨odd_of_even_coprime even_two hw.2.1, hw⟩, fun h => h.2⟩
  rw [hset]
  exact finite_odd_wieferichNumbers_iff_finite_wieferichPrimes (by norm_num)

/-! ## Complete Tripartite Resolution of MathOverflow Problem `mo-435208` -/

/-- **Unconditional Disproof of `mo-435208` Q3**: for **every** base `a ≥ 2` and **every** bound
`B` (with zero hypothesis on Wieferich primes, even if every prime were Wieferich), there exists
an odd non-Wieferich number `n > 1` in base `a` whose smallest prime factor satisfies
`B ≤ n.minFac`. -/
theorem exists_odd_nonWieferichNumber_minFac_ge (a B : ℕ) (ha : 2 ≤ a) :
    ∃ n : ℕ, 2 ≤ n ∧ Odd n ∧ IsNonWieferichNumber a n ∧ B ≤ n.minFac := by
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max B (a + 3))
  have hqB : B ≤ q := le_trans (le_max_left B (a + 3)) hq_ge
  have hqa : a + 3 ≤ q := le_trans (le_max_right B (a + 3)) hq_ge
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  have hcop_q : Nat.Coprime a q := by
    refine (Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr ?_))
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  set r := padicValNat q (a ^ (q - 1) - 1)
  have ha_pow : 2 ≤ a ^ (q - 1) := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hr_pos : 1 ≤ r := by
    have h1 : q ^ 1 ∣ a ^ (q - 1) - 1 := by
      simpa using prime_dvd_pow_pred_sub_one hq (by omega) hcop_q
    exact (padicValNat_dvd_iff_le (by omega)).mp h1
  set n := q ^ r
  have hn2 : 2 ≤ n := by
    calc 2 ≤ q ^ 1 := by simp; omega
      _ ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr_pos
  have hodd_n : Odd n := Odd.pow hodd_q
  have hcop_n : Nat.Coprime a n := hcop_q.pow_right r
  have hminFac : n.minFac = q := by
    have hmf_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmf_dvd_q : n.minFac ∣ q := hmf_prime.dvd_of_dvd_pow (Nat.minFac_dvd n)
    exact (Nat.prime_dvd_prime_iff_eq hmf_prime hq).mp hmf_dvd_q
  have hnot_w : ¬ IsWieferichNumber a n := by
    rw [isWieferichNumber_odd_iff ha hodd_n]
    intro ⟨_, _, hcrit⟩
    have hq_mem : q ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hq, dvd_pow_self q (by omega), by omega⟩
    have hpf_eq : n.primeFactors = {q} := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpn, _⟩
        exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpn)
      · intro hpq
        rw [hpq]
        exact ⟨hq, dvd_pow_self q (by omega), by omega⟩
    have hineq := hcrit q hq_mem
    rw [hpf_eq, Finset.erase_singleton, Finset.sum_empty, add_zero] at hineq
    have hvn : padicValNat q n = r := by
      dsimp [n]
      exact padicValNat.prime_pow r
    rw [hvn] at hineq
    omega
  refine ⟨n, hn2, hodd_n, ⟨by omega, hcop_n, ?_⟩, ?_⟩
  · intro hdvd
    exact hnot_w ⟨by omega, hcop_n, hdvd⟩
  · rw [hminFac]
    exact hqB

/-- **Sharp Squarefree Dichotomy for `mo-435208` Q3**: every squarefree odd non-Wieferich number
`n` in base `a ≥ 2` contains an odd non-Wieferich prime factor `p` such that no other prime factor
`q` of `n` satisfies `p ∣ (q - 1)`. In particular, if all odd non-Wieferich primes in base `a` are
`≤ M`, then `n.minFac ≤ M` for every squarefree odd non-Wieferich number `n`. -/
theorem squarefree_odd_nonWieferichNumber_witness {a n : ℕ} (ha : 2 ≤ a) (hodd : Odd n)
    (hsq : Squarefree n) (hnw : IsNonWieferichNumber a n) :
    ∃ p ∈ n.primeFactors, IsNonWieferichPrime a p ∧
      ∀ q ∈ n.primeFactors.erase p, ¬ p ∣ q - 1 := by
  obtain ⟨hn1, hcop, hnot_dvd⟩ := hnw
  have hnot_w : ¬ IsWieferichNumber a n := fun hw => hnot_dvd hw.2.2
  rw [isWieferichNumber_odd_iff ha hodd] at hnot_w
  push Not at hnot_w
  obtain ⟨p, hp_mem, hlt⟩ := hnot_w hn1 hcop
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hodd_p : Odd p := odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hp_mem)
  have hcop_p : Nat.Coprime a p := hcop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp_mem)
  have hvp_eq_one : padicValNat p n = 1 := by
    have hge1 : 1 ≤ padicValNat p n := by
      have hp1 : p ^ 1 ∣ n := by simpa using Nat.dvd_of_mem_primeFactors hp_mem
      exact (padicValNat_dvd_iff_le (by omega)).mp hp1
    have hnot2 : ¬ 2 ≤ padicValNat p n := by
      intro h2
      have hp2 : p * p ∣ n := by
        simpa [sq] using (padicValNat_dvd_iff_le (p := p) (a := n) (by omega) (n := 2)).mpr h2
      exact hp.not_isUnit (hsq p hp2)
    omega
  rw [hvp_eq_one] at hlt
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd_p
  have ha_pow : 2 ≤ a ^ (p - 1) := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hvp_a_ge1 : 1 ≤ padicValNat p (a ^ (p - 1) - 1) := by
    have hp1 : p ^ 1 ∣ a ^ (p - 1) - 1 := by
      simpa using prime_dvd_pow_pred_sub_one hp (by omega) hcop_p
    exact (padicValNat_dvd_iff_le (by omega)).mp hp1
  have hvp_a_eq1 : padicValNat p (a ^ (p - 1) - 1) = 1 := by omega
  have hsum_zero : ∑ q ∈ n.primeFactors.erase p, padicValNat p (q - 1) = 0 := by omega
  have hnot_p2 : ¬ p ^ 2 ∣ a ^ (p - 1) - 1 := by
    intro hp2
    have hge2 : 2 ≤ padicValNat p (a ^ (p - 1) - 1) :=
      (padicValNat_dvd_iff_le (by omega)).mp hp2
    omega
  refine ⟨p, hp_mem, ⟨hp, hodd_p, hcop_p, hnot_p2⟩, fun q hq hdvd_q => ?_⟩
  have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq_mem).two_le
  have hpos_q : 1 ≤ padicValNat p (q - 1) := by
    have hp1 : p ^ 1 ∣ q - 1 := by simpa using hdvd_q
    exact (padicValNat_dvd_iff_le (by omega)).mp hp1
  have hle_sum : padicValNat p (q - 1) ≤ ∑ r ∈ n.primeFactors.erase p, padicValNat p (r - 1) :=
    Finset.single_le_sum (f := fun r => padicValNat p (r - 1)) (fun _ _ => Nat.zero_le _) hq
  omega

theorem squarefree_odd_nonWieferichNumber_minFac_le {a M n : ℕ} (ha : 2 ≤ a)
    (hbound : ∀ p : ℕ, IsNonWieferichPrime a p → p ≤ M)
    (hodd : Odd n) (hsq : Squarefree n) (hnw : IsNonWieferichNumber a n) :
    n.minFac ≤ M := by
  obtain ⟨p, hp_mem, hnwp, _⟩ := squarefree_odd_nonWieferichNumber_witness ha hodd hsq hnw
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  exact le_trans (Nat.minFac_le_of_dvd hp.two_le hpn) (hbound p hnwp)

private lemma exists_prime_dvd_mod_ne_one (p : ℕ) :
    ∀ m : ℕ, 1 ≤ m → m % p ≠ 1 % p → ∃ q : ℕ, Nat.Prime q ∧ q ∣ m ∧ q % p ≠ 1 % p := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmod
    by_cases hm_eq : m = 1
    · subst hm_eq
      exact False.elim (hmod rfl)
    · set q := m.minFac
      have hq : Nat.Prime q := Nat.minFac_prime hm_eq
      have hqm : q ∣ m := Nat.minFac_dvd m
      by_cases hq_mod : q % p ≠ 1 % p
      · exact ⟨q, hq, hqm, hq_mod⟩
      · push Not at hq_mod
        rcases hqm with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk
          omega
        have hk_lt : k < m := by
          have hq2 : 2 ≤ q := hq.two_le
          nlinarith
        have hk_mod : k % p ≠ 1 % p := by
          intro hkm
          apply hmod
          rw [hk, Nat.mul_mod, hq_mod, hkm, ← Nat.mul_mod, one_mul]
        obtain ⟨q', hq', hq'k, hq'_mod⟩ := ih k hk_lt hk_pos hk_mod
        exact ⟨q', hq', dvd_trans hq'k ⟨q, by rw [hk, mul_comm]⟩, hq'_mod⟩

/-- **Elementary Primorial Infinitude of Squarefree Non-Wieferich Numbers (`mo-435208` Q1)**:
whenever base `a ≥ 2` admits at least one odd non-Wieferich prime `p`, there exist squarefree odd
non-Wieferich numbers `n = p * q` in base `a` with arbitrarily large prime factor `q > B`. -/
theorem exists_squarefree_odd_nonWieferichNumber_gt_of_nonWieferichPrime {a p : ℕ}
    (ha : 2 ≤ a) (hp_nw : IsNonWieferichPrime a p) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Odd n ∧ Squarefree n ∧ IsNonWieferichNumber a n := by
  obtain ⟨hp, hodd_p, hcop_p, hnot_p2⟩ := hp_nw
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd_p
  let K := B + p + a
  let N := 2 * p * a * K.factorial - 1
  have hfact_pos : 1 ≤ K.factorial := Nat.factorial_pos K
  have h2pa_ge : 12 ≤ 2 * p * a := by nlinarith
  have hprod_ge : 12 ≤ 2 * p * a * K.factorial := by
    calc 12 = 12 * 1 := by ring
      _ ≤ (2 * p * a) * K.factorial := Nat.mul_le_mul h2pa_ge hfact_pos
  have hN_ge : 11 ≤ N := by dsimp [N]; omega
  have hN_mod : N % p ≠ 1 % p := by
    have h2a_pos : 1 ≤ 2 * a * K.factorial := by
      have h4 : 4 ≤ 2 * a := by omega
      calc 1 ≤ 4 * 1 := by norm_num
        _ ≤ (2 * a) * K.factorial := Nat.mul_le_mul h4 hfact_pos
    have hN_eq : N = p * (2 * a * K.factorial - 1) + (p - 1) := by
      dsimp [N]
      have hmul_add : p * (2 * a * K.factorial - 1) + p = 2 * p * a * K.factorial := by
        zify [h2a_pos]
        ring
      omega
    rw [hN_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p),
      Nat.mod_eq_of_lt (by omega : 1 < p)]
    omega
  obtain ⟨q, hq, hqN, hq_mod⟩ := exists_prime_dvd_mod_ne_one p N (by omega) hN_mod
  have hq_gt_K : K < q := by
    by_contra hle
    push Not at hle
    have hq_fact : q ∣ K.factorial := Nat.dvd_factorial hq.pos hle
    have hq_succ : q ∣ N + 1 := by
      have hN1 : N + 1 = 2 * p * a * K.factorial := by dsimp [N]; omega
      rw [hN1]
      exact dvd_mul_of_dvd_right hq_fact _
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hqN).mp hq_succ
    exact hq.not_dvd_one hq1
  have hKB : B < K := by dsimp [K]; omega
  have hKp : p < K := by dsimp [K]; omega
  have hKa : a < K := by dsimp [K]; omega
  have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
  have hcop_aq : Nat.Coprime a q :=
    Nat.coprime_comm.mp (hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hne_pq : p ≠ q := by omega
  have hnot_dvd_q1 : ¬ p ∣ q - 1 := by
    intro hdvd
    rcases hdvd with ⟨t, ht⟩
    have hq_eq : q = p * t + 1 := by
      have hq1 : 1 ≤ q := hq.one_le
      omega
    apply hq_mod
    rw [hq_eq, Nat.mul_add_mod]
  let n := p * q
  have hn_gt_B : B < n := by
    dsimp [n]
    have hq_gt_B : B < q := lt_trans hKB hq_gt_K
    nlinarith
  have hn_pos : 1 ≤ n := by
    dsimp [n]
    nlinarith
  have hodd_n : Odd n := Odd.mul hodd_p hodd_q
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne_pq
  have hsq_n : Squarefree n :=
    (Nat.squarefree_mul hcop_pq).mpr ⟨hp.squarefree, hq.squarefree⟩
  have hcop_an : Nat.Coprime a n := hcop_p.mul_right hcop_aq
  have hnot_wn : ¬ IsWieferichNumber a n := by
    rw [isWieferichNumber_odd_iff ha hodd_n]
    intro ⟨_, _, hcrit⟩
    have hp_mem : p ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp, dvd_mul_right p q, by omega⟩
    have hpf_eq : n.primeFactors = {p, q} := by
      change (p * q).primeFactors = {p, q}
      rw [Nat.Coprime.primeFactors_mul hcop_pq, hp.primeFactors, hq.primeFactors]
      ext x
      simp
    have hineq := hcrit p hp_mem
    have herase : ({p, q} : Finset ℕ).erase p = {q} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      aesop
    rw [hpf_eq, herase, Finset.sum_singleton,
      padicValNat.eq_zero_of_not_dvd hnot_dvd_q1, add_zero] at hineq
    have hvn : padicValNat p n = 1 := by
      change padicValNat p (p * q) = 1
      have hnot_pq : ¬ p ∣ q := fun h => hne_pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      have hp_self : padicValNat p p = 1 := by simp
      rw [padicValNat.mul hp.ne_zero hq.ne_zero, hp_self,
        padicValNat.eq_zero_of_not_dvd hnot_pq, add_zero]
    rw [hvn] at hineq
    have ha_pow : 2 ≤ a ^ (p - 1) := by
      calc 2 ≤ a ^ 1 := by simp [ha]
        _ ≤ a ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : p ^ 2 ∣ a ^ (p - 1) - 1 :=
      (padicValNat_dvd_iff_le (by omega)).mpr hineq
    exact hnot_p2 hp2
  refine ⟨n, hn_gt_B, hodd_n, hsq_n, ⟨hn_pos, hcop_an, ?_⟩⟩
  intro hdvd
  exact hnot_wn ⟨hn_pos, hcop_an, hdvd⟩

theorem infinite_squarefree_odd_nonWieferichNumbers_of_nonWieferichPrime {a p : ℕ}
    (ha : 2 ≤ a) (hp_nw : IsNonWieferichPrime a p) :
    {n : ℕ | Odd n ∧ Squarefree n ∧ IsNonWieferichNumber a n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨n, hgt, hodd, hsq, hnw⟩ :=
    exists_squarefree_odd_nonWieferichNumber_gt_of_nonWieferichPrime ha hp_nw B
  exact ⟨n, ⟨hodd, hsq, hnw⟩, hgt⟩

theorem isNonWieferichPrime_two_three : IsNonWieferichPrime 2 3 := by
  refine ⟨by norm_num, ⟨1, by ring⟩, by norm_num, ?_⟩
  norm_num

/-- **Unconditional Infinitude of Squarefree Non-Wieferich Numbers in Base `2` (`mo-435208` Q1)**:
there are unconditionally infinitely many squarefree base-`2` non-Wieferich numbers. -/
theorem infinite_squarefree_nonWieferichNumbers_base_two :
    {n : ℕ | Squarefree n ∧ IsNonWieferichNumber 2 n}.Infinite := by
  refine (infinite_squarefree_odd_nonWieferichNumbers_of_nonWieferichPrime
    (by norm_num) isNonWieferichPrime_two_three).mono ?_
  intro n ⟨_, hsq, hnw⟩
  exact ⟨hsq, hnw⟩

end TruthMines.WieferichNumbersAndAbcBounds
