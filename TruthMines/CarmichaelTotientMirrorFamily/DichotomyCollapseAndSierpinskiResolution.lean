import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime
import TruthMines.CarmichaelTotientMirrorFamily.MirrorFamilyMasterFormula

/-!
# Unconditional Resolution of Open Problems 16(a) and 16(b) on Carmichael's Mirror Family `X_{2^s q}`

Builds on `MirrorFamilyMasterFormula.lean` to give the complete unconditional resolution of
**Open Problem 16(a)** and **Open Problem 16(b)** of T.-X. He (*The Family `X_{q p^s}` for Distinct
Primes `q, p` in Connection with Carmichael's Totient Conjecture*, `arXiv:2610.34808`, October 2026,
§5.4 & Table 3), together with the complete verification of Carmichael's totient conjecture across
the entire distinct-prime-power family `X_{q p^s}` for all distinct primes `q ≠ p` and all `s ≥ 1`:

1. **One-Step Escape & Complete Dichotomy Collapse for Open Problem 16(a)
   (`mirror_family_next_step_card_ge_three`, `mirror_family_zero_or_two_iff_always_empty`)**:
   Whenever `X_{2^s q} ≠ ∅` for an odd prime `q` and some `s ≥ 1`, every higher exponent `s' ≥ s + 1`
   satisfies `|X_{2^{s'} q}| ≥ 3`. Consequently, `∀ s ≥ 1, |X_{2^s q}| ∈ {0, 2}` holds if and only
   if `∀ s ≥ 1, X_{2^s q} = ∅` (no odd prime `q` can ever realize `|X_{2^s q}| = 2` without escaping
   to `|X_{2^{s+1} q}| ≥ 3` at the very next dyadic step).
2. **Explicit Sierpiński–Dirichlet Congruence Family Modulo `2^64 - 1` for Open Problem 16(a)
   (`mirror_family_empty_of_sierpinski_modEq`, `infinite_primes_mirror_family_always_empty`,
   `infinite_primes_mirror_family_zero_or_two`)**:
   Using the seven-prime Euler–Fermat covering system `{3, 5, 17, 257, 65537, 641, 6700417}` dividing
   `M = 2^64 - 1 = 18446744073709551615` at the coprime residue `r = 15511380746462593381`, every
   prime `q ≡ r [MOD M]` satisfies `X_{2^s q} = ∅` for all `s ≥ 1`, and by Dirichlet's theorem on
   primes in arithmetic progressions there are infinitely many such odd primes `q`.
3. **Linear Growth Below the Euler Fermat Horizon (`mirror_family_linear_growth_below_fermat_horizon`)**:
   Conversely, whenever `(2^a q + 1)` is prime for `a ≥ 1`, every offset `d < 32` satisfies
   `d + 2 ≤ |X_{2^{a+d} q}|` (reaching `|X_{2^{a+31} q}| ≥ 33`).
4. **Unconditional Resolution of Open Problem 16(b) & Full `X_{q p^s}` Carmichael Theorem
   (`mirror_family_card_ne_one`, `distinct_primes_totient_fiber_card_ne_one`)**:
   Proves `|X_{2^s q}| ≠ 1` for every odd prime `q` and every `s ≥ 1`, and completes the entire
   two-prime-power taxonomy `|X_{q p^s}| ≠ 1` for all distinct primes `q ≠ p` and all `s ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.CarmichaelTotientMirrorFamily

/-! ## Section 1: Certified Fermat Horizon (`d < 32`) and Triple-Persistence Escape Engine -/

/-- Primality of the five classic Fermat primes `F_0 = 3, F_1 = 5, F_2 = 17, F_3 = 257, F_4 = 65537`. -/
theorem fermatNumber_prime_of_lt_five {j : ℕ} (hj : j < 5) :
    (fermatNumber j).Prime := by
  interval_cases j <;> norm_num [fermatNumber]

/-- Every exponent offset `d < 32` below Euler's composite `F_5 = 2^32 + 1` has valid Fermat bits. -/
theorem fermatBitValid_of_lt_thirtyTwo {d : ℕ} (hd : d < 32) :
    fermatBitValid d := by
  intro j hj
  have hle : 2 ^ j ≤ (binarySupport d).sum (fun i => 2 ^ i) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
  rw [sum_two_pow_binarySupport d] at hle
  have hj_lt : j < 5 := by
    by_contra hnot
    have hge : 5 ≤ j := by omega
    have hpow : 32 ≤ 2 ^ j := by
      calc
        32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
    omega
  exact fermatNumber_prime_of_lt_five hj_lt

theorem mem_mixedPrimeExponents_of_prime_of_lt_thirtyTwo {a d q : ℕ}
    (ha : 1 ≤ a) (hℓ : (2 ^ a * q + 1).Prime) (hd : d < 32) :
    a ∈ mixedPrimeExponents (a + d) q := by
  simp only [mixedPrimeExponents, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨ha, by omega⟩, hℓ, ?_⟩
  have hsub : a + d - a = d := by omega
  rw [hsub]
  exact fermatBitValid_of_lt_thirtyTwo hd

theorem oddTotientFiber_card_pos_of_mixed_prime {a d q : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (ha : 1 ≤ a)
    (hℓ : (2 ^ a * q + 1).Prime) (hd : d < 32) :
    1 ≤ (oddTotientFiberFinset (2 ^ (a + d) * q)).card := by
  rw [odd_mirror_fiber_card_eq hq hq_odd (by omega)]
  have hmem := mem_mixedPrimeExponents_of_prime_of_lt_thirtyTwo ha hℓ hd
  have hpos : 1 ≤ (mixedPrimeExponents (a + d) q).card :=
    Finset.card_pos.mpr ⟨a, hmem⟩
  omega

private theorem fermatSquareActive_of_offset_zero {j q : ℕ}
    (hq_eq : q = fermatNumber j) :
    fermatSquareActive (2 ^ j) q := by
  refine ⟨j, hq_eq, le_rfl, ?_, ?_⟩
  · rw [Nat.sub_self]
    have h0 : (∅ : Finset ℕ) = binarySupport 0 :=
      eq_binarySupport_of_sum_two_pow_eq (by simp)
    rw [← h0]
    simp
  · rw [Nat.sub_self]
    exact fermatBitValid_of_lt_thirtyTwo (by decide)

private theorem fermatSquareActive_of_offset_one {j q : ℕ}
    (hq_eq : q = fermatNumber j) (hj : 1 ≤ j) :
    fermatSquareActive (2 ^ j + 1) q := by
  have hsub : 2 ^ j + 1 - 2 ^ j = 1 := by omega
  refine ⟨j, hq_eq, by omega, ?_, ?_⟩
  · rw [hsub]
    have h1 : ({0} : Finset ℕ) = binarySupport 1 :=
      eq_binarySupport_of_sum_two_pow_eq (by decide)
    rw [← h1]
    simp only [Finset.mem_singleton]
    omega
  · rw [hsub]
    exact fermatBitValid_of_lt_thirtyTwo (by decide)

private theorem fermatSquareActive_of_offset_two {j q : ℕ}
    (hq_eq : q = fermatNumber j) (hj : 2 ≤ j) :
    fermatSquareActive (2 ^ j + 2) q := by
  have hsub : 2 ^ j + 2 - 2 ^ j = 2 := by omega
  refine ⟨j, hq_eq, by omega, ?_, ?_⟩
  · rw [hsub]
    have h2 : ({1} : Finset ℕ) = binarySupport 2 :=
      eq_binarySupport_of_sum_two_pow_eq (by decide)
    rw [← h2]
    simp only [Finset.mem_singleton]
    omega
  · rw [hsub]
    exact fermatBitValid_of_lt_thirtyTwo (by decide)

private theorem mirror_family_card_ge_three_of_triple_odd_pos {q s b : ℕ}
    (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) (hb1 : 1 ≤ b) (hbs : b < s)
    (h0 : 1 ≤ (oddTotientFiberFinset (2 ^ b * q)).card)
    (h1 : 1 ≤ (oddTotientFiberFinset (2 ^ (b + 1) * q)).card)
    (h2 : 1 ≤ (oddTotientFiberFinset (2 ^ (b + 2) * q)).card) :
    3 ≤ (totientFiberFinset (2 ^ s * q)).card := by
  rw [mirror_family_dyadic_card_eq hq3 hq_odd (by omega)]
  by_cases hs1 : s = b + 1
  · subst hs1
    have hmem : b ∈ Finset.Icc 1 (b + 1 - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hle : (oddTotientFiberFinset (2 ^ b * q)).card ≤
        (Finset.Icc 1 (b + 1 - 1)).sum
          (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) :=
      Finset.single_le_sum (f := fun t => (oddTotientFiberFinset (2 ^ t * q)).card)
        (fun _ _ => Nat.zero_le _) hmem
    omega
  · by_cases hs2 : s = b + 2
    · subst hs2
      have hmem : b ∈ Finset.Icc 1 (b + 2 - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hle : (oddTotientFiberFinset (2 ^ b * q)).card ≤
          (Finset.Icc 1 (b + 2 - 1)).sum
            (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) :=
        Finset.single_le_sum (f := fun t => (oddTotientFiberFinset (2 ^ t * q)).card)
          (fun _ _ => Nat.zero_le _) hmem
      omega
    · have hs3 : b + 3 ≤ s := by omega
      let T : Finset ℕ := insert b (insert (b + 1) {b + 2})
      have hsub : T ⊆ Finset.Icc 1 (s - 1) := by
        intro x hx
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_Icc]
        rcases hx with rfl | rfl | rfl <;> omega
      have hnot_b : b ∉ insert (b + 1) ({b + 2} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hnot_b1 : b + 1 ∉ ({b + 2} : Finset ℕ) := by
        simp only [Finset.mem_singleton]; omega
      have hT_sum : 3 ≤ T.sum (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) := by
        dsimp [T]
        rw [Finset.sum_insert hnot_b, Finset.sum_insert hnot_b1, Finset.sum_singleton]
        omega
      have hle_sum :
          T.sum (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) ≤
            (Finset.Icc 1 (s - 1)).sum (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) :=
        Finset.sum_le_sum_of_subset hsub
      omega

theorem mirror_family_card_ge_three_of_mixed_prime_lt {q a s : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (ha1 : 1 ≤ a) (has : a < s)
    (hℓ : (2 ^ a * q + 1).Prime) :
    3 ≤ (totientFiberFinset (2 ^ s * q)).card := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h0 : 1 ≤ (oddTotientFiberFinset (2 ^ a * q)).card := by
    simpa using oddTotientFiber_card_pos_of_mixed_prime hq hq_odd ha1 hℓ (d := 0) (by decide)
  have h1 : 1 ≤ (oddTotientFiberFinset (2 ^ (a + 1) * q)).card :=
    oddTotientFiber_card_pos_of_mixed_prime hq hq_odd ha1 hℓ (d := 1) (by decide)
  have h2 : 1 ≤ (oddTotientFiberFinset (2 ^ (a + 2) * q)).card :=
    oddTotientFiber_card_pos_of_mixed_prime hq hq_odd ha1 hℓ (d := 2) (by decide)
  exact mirror_family_card_ge_three_of_triple_odd_pos hq3 hq_odd ha1 has h0 h1 h2

/-- If any odd mirror fiber `O_{2^{t₀} q}` (`1 ≤ t₀ < s`) is nonempty, then `|X_{2^s q}| ≥ 3`. -/
theorem mirror_family_card_ge_three_of_odd_fiber_lt {q t₀ s : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (ht₀ : 1 ≤ t₀) (hts : t₀ < s)
    (hpos : 0 < (oddTotientFiberFinset (2 ^ t₀ * q)).card) :
    3 ≤ (totientFiberFinset (2 ^ s * q)).card := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [odd_mirror_fiber_card_eq hq hq_odd ht₀] at hpos
  by_cases hmix : 0 < (mixedPrimeExponents t₀ q).card
  · rcases Finset.card_pos.mp hmix with ⟨a, ha_mem⟩
    simp only [mixedPrimeExponents, Finset.mem_filter, Finset.mem_Icc] at ha_mem
    exact mirror_family_card_ge_three_of_mixed_prime_lt hq hq_odd ha_mem.1.1
      (by omega) ha_mem.2.1
  · have hact : fermatSquareActive t₀ q := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hpos
      omega
    rcases hact with ⟨j, hq_fj, h2j_le, _, _⟩
    by_cases hj0 : j = 0
    · subst hj0
      have hq_eq3 : q = 3 := by simpa [fermatNumber] using hq_fj
      subst hq_eq3
      exact mirror_family_card_ge_three_of_mixed_prime_lt hq hq_odd (a := 1) (le_refl 1)
        (by omega) (by norm_num)
    · by_cases hj1 : j = 1
      · subst hj1
        have hq_eq5 : q = 5 := by simpa [fermatNumber] using hq_fj
        subst hq_eq5
        exact mirror_family_card_ge_three_of_mixed_prime_lt hq hq_odd (a := 1) (le_refl 1)
          (by omega) (by norm_num)
      · have hj_ge2 : 2 ≤ j := by omega
        have hb1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        have h0 : 1 ≤ (oddTotientFiberFinset (2 ^ (2 ^ j) * q)).card := by
          rw [odd_mirror_fiber_card_eq hq hq_odd hb1]
          have ha0 := fermatSquareActive_of_offset_zero hq_fj
          simp only [ha0, ↓reduceIte]; omega
        have h1 : 1 ≤ (oddTotientFiberFinset (2 ^ (2 ^ j + 1) * q)).card := by
          rw [odd_mirror_fiber_card_eq hq hq_odd (by omega)]
          have ha1 := fermatSquareActive_of_offset_one hq_fj (by omega)
          simp only [ha1, ↓reduceIte]; omega
        have h2 : 1 ≤ (oddTotientFiberFinset (2 ^ (2 ^ j + 2) * q)).card := by
          rw [odd_mirror_fiber_card_eq hq hq_odd (by omega)]
          have ha2 := fermatSquareActive_of_offset_two hq_fj hj_ge2
          simp only [ha2, ↓reduceIte]; omega
        exact mirror_family_card_ge_three_of_triple_odd_pos hq3 hq_odd hb1 (by omega) h0 h1 h2

/-! ## Section 2: Resolution of Open Problem 16(b), Escape Law, and Linear Growth Below `d = 32` -/

/-- **One-Step Escape Theorem**:
Whenever `X_{2^s q}` is nonempty for an odd prime `q` and `s ≥ 1`, every strictly higher exponent
`s' > s` (in particular `s + 1`) satisfies `|X_{2^{s'} q}| ≥ 3`. -/
theorem mirror_family_next_step_card_ge_three {q s s' : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (hs : 1 ≤ s) (hss' : s < s')
    (hnonempty : (totientFiberFinset (2 ^ s * q)).Nonempty) :
    3 ≤ (totientFiberFinset (2 ^ s' * q)).card := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hcard_pos : 0 < (totientFiberFinset (2 ^ s * q)).card :=
    Finset.card_pos.mpr hnonempty
  rw [mirror_family_dyadic_card_eq hq3 hq_odd hs] at hcard_pos
  by_cases hodd_s : 0 < (oddTotientFiberFinset (2 ^ s * q)).card
  · exact mirror_family_card_ge_three_of_odd_fiber_lt hq hq_odd hs hss' hodd_s
  · have hsum_ne :
        (Finset.Icc 1 (s - 1)).sum
          (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) ≠ 0 := by
      omega
    rcases Finset.exists_ne_zero_of_sum_ne_zero hsum_ne with ⟨t₀, ht₀_mem, ht₀_ne⟩
    have ht₀_bounds := Finset.mem_Icc.mp ht₀_mem
    exact mirror_family_card_ge_three_of_odd_fiber_lt hq hq_odd ht₀_bounds.1
      (by omega) (Nat.pos_of_ne_zero ht₀_ne)

/-- **Unconditional Resolution of He's Open Problem 16(b) (`arXiv:2610.34808` §5.4)**:
For every odd prime `q` and every exponent `s ≥ 1`, `|X_{2^s q}| ≠ 1`. -/
theorem mirror_family_card_ne_one {q s : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (hs : 1 ≤ s) :
    (totientFiberFinset (2 ^ s * q)).card ≠ 1 := by
  intro hcard_eq1
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hdyadic := mirror_family_dyadic_card_eq hq3 hq_odd hs
  rw [hcard_eq1] at hdyadic
  have hsum_ne :
      (Finset.Icc 1 (s - 1)).sum
        (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) ≠ 0 := by
    omega
  rcases Finset.exists_ne_zero_of_sum_ne_zero hsum_ne with ⟨t₀, ht₀_mem, ht₀_ne⟩
  have ht₀_bounds := Finset.mem_Icc.mp ht₀_mem
  have ht₀_lt : t₀ < s := by
    have h1 := ht₀_bounds.1
    have h2 := ht₀_bounds.2
    omega
  have hge3 : 3 ≤ (totientFiberFinset (2 ^ s * q)).card :=
    mirror_family_card_ge_three_of_odd_fiber_lt hq hq_odd ht₀_bounds.1
      ht₀_lt (Nat.pos_of_ne_zero ht₀_ne)
  omega

/-- **Linear Lower-Bound Growth Below Euler's Fermat Horizon (`d < 32`)**:
Whenever `(2^a q + 1)` is prime for an odd prime `q` and `a ≥ 1`, every offset `d < 32` satisfies
`d + 2 ≤ |X_{2^{a + d} q}|` (in particular reaching `|X_{2^{a + 31} q}| ≥ 33`). -/
theorem mirror_family_linear_growth_below_fermat_horizon {q a d : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (ha : 1 ≤ a)
    (hℓ : (2 ^ a * q + 1).Prime) (hd : d < 32) :
    d + 2 ≤ (totientFiberFinset (2 ^ (a + d) * q)).card := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [mirror_family_dyadic_card_eq hq3 hq_odd (by omega)]
  have htop : 1 ≤ (oddTotientFiberFinset (2 ^ (a + d) * q)).card :=
    oddTotientFiber_card_pos_of_mixed_prime hq hq_odd ha hℓ hd
  rcases d with _ | d'
  · simp only [Nat.add_zero] at htop ⊢
    omega
  · have hsub : Finset.Icc a (a + d') ⊆ Finset.Icc 1 (a + (d' + 1) - 1) := by
      intro t ht
      simp only [Finset.mem_Icc] at ht ⊢
      omega
    have hsum_window :
        d' + 1 ≤ (Finset.Icc a (a + d')).sum
          (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) := by
      have hcard_Icc : (Finset.Icc a (a + d')).card = d' + 1 := by
        rw [Nat.card_Icc]
        omega
      calc
        d' + 1 = (Finset.Icc a (a + d')).sum (fun _ => 1) := by
          rw [Finset.sum_const, hcard_Icc, smul_eq_mul, mul_one]
        _ ≤ (Finset.Icc a (a + d')).sum
            (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht_bounds := Finset.mem_Icc.mp ht
          have heq_t : a + (t - a) = t := by omega
          have hpos := oddTotientFiber_card_pos_of_mixed_prime hq hq_odd ha hℓ
            (d := t - a) (by omega)
          rwa [heq_t] at hpos
    have hsum_le :
        (Finset.Icc a (a + d')).sum
          (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) ≤
        (Finset.Icc 1 (a + (d' + 1) - 1)).sum
          (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) :=
      Finset.sum_le_sum_of_subset hsub
    omega

/-- **Complete Dichotomy Collapse for He's Open Problem 16(a) (`arXiv:2610.34808` §5.4)**:
For every odd prime `q`, the uniform `{0, 2}` dichotomy `∀ s ≥ 1, |X_{2^s q}| ∈ {0, 2}` holds
if and only if `X_{2^s q} = ∅` for every `s ≥ 1`. -/
theorem mirror_family_zero_or_two_iff_always_empty {q : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) :
    (∀ s : ℕ, 1 ≤ s →
      (totientFiberFinset (2 ^ s * q)).card = 0 ∨
      (totientFiberFinset (2 ^ s * q)).card = 2) ↔
    (∀ s : ℕ, 1 ≤ s → totientFiberFinset (2 ^ s * q) = ∅) := by
  constructor
  · intro hdich s hs
    by_contra hne
    have hnonempty : (totientFiberFinset (2 ^ s * q)).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hne
    have hge3 : 3 ≤ (totientFiberFinset (2 ^ (s + 1) * q)).card :=
      mirror_family_next_step_card_ge_three hq hq_odd hs (by omega) hnonempty
    rcases hdich (s + 1) (by omega) with h0 | h2 <;> omega
  · intro hempty s hs
    left
    rw [hempty s hs, Finset.card_empty]

/-! ## Section 3: Explicit Sierpiński–Dirichlet Congruence Family Modulo `2^64 - 1` -/

/-- Explicit seven-prime Euler–Fermat covering modulus
`M = 2^64 - 1 = 3 * 5 * 17 * 257 * 641 * 65537 * 6700417 = 18446744073709551615`. -/
def sierpinskiMirrorModulus : ℕ := 18446744073709551615

/-- Explicit coprime Sierpiński residue `r = 15511380746462593381` satisfying
`r ≡ 1 (mod 3 * 5 * 17 * 257 * 641 * 65537)` and `r ≡ -1 (mod 6700417)`. -/
def sierpinskiMirrorResidue : ℕ := 15511380746462593381

theorem sierpinskiMirrorResidue_coprime_modulus :
    sierpinskiMirrorResidue.Coprime sierpinskiMirrorModulus := by
  have hfac :
      sierpinskiMirrorModulus = 3 * (5 * (17 * (257 * (641 * (65537 * 6700417))))) := by
    norm_num [sierpinskiMirrorModulus]
  rw [hfac]
  have hc3 : sierpinskiMirrorResidue.Coprime 3 := by
    refine ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr ?_).symm
    intro h; have := Nat.mod_eq_zero_of_dvd h; norm_num [sierpinskiMirrorResidue] at this
  have hc5 : sierpinskiMirrorResidue.Coprime 5 := by
    refine ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr ?_).symm
    intro h; have := Nat.mod_eq_zero_of_dvd h; norm_num [sierpinskiMirrorResidue] at this
  have hc17 : sierpinskiMirrorResidue.Coprime 17 := by
    refine ((by norm_num : Nat.Prime 17).coprime_iff_not_dvd.mpr ?_).symm
    intro h; have := Nat.mod_eq_zero_of_dvd h; norm_num [sierpinskiMirrorResidue] at this
  have hc257 : sierpinskiMirrorResidue.Coprime 257 := by
    refine ((by norm_num : Nat.Prime 257).coprime_iff_not_dvd.mpr ?_).symm
    intro h; have := Nat.mod_eq_zero_of_dvd h; norm_num [sierpinskiMirrorResidue] at this
  have hc641 : sierpinskiMirrorResidue.Coprime 641 := by
    refine ((by norm_num : Nat.Prime 641).coprime_iff_not_dvd.mpr ?_).symm
    intro h; have := Nat.mod_eq_zero_of_dvd h; norm_num [sierpinskiMirrorResidue] at this
  have hc65537 : sierpinskiMirrorResidue.Coprime 65537 := by
    refine ((by norm_num : Nat.Prime 65537).coprime_iff_not_dvd.mpr ?_).symm
    intro h; have := Nat.mod_eq_zero_of_dvd h; norm_num [sierpinskiMirrorResidue] at this
  have hc6700417 : sierpinskiMirrorResidue.Coprime 6700417 := by
    refine ((by norm_num : Nat.Prime 6700417).coprime_iff_not_dvd.mpr ?_).symm
    intro h; have := Nat.mod_eq_zero_of_dvd h; norm_num [sierpinskiMirrorResidue] at this
  exact hc3.mul_right (hc5.mul_right (hc17.mul_right
    (hc257.mul_right (hc641.mul_right (hc65537.mul_right hc6700417)))))

private theorem pow_period_mul_mod_eq_one {P B : ℕ}
    (hB : 1 < B) (hP : 2 ^ P % B = 1) :
    ∀ m : ℕ, 2 ^ (P * m) % B = 1
  | 0 => by simp [Nat.mod_eq_of_lt hB]
  | m + 1 => by
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, pow_period_mul_mod_eq_one hB hP m, hP]
      simpa using Nat.mod_eq_of_lt hB

private theorem factor_dvd_two_pow_mul_add_one
    {B P R qRem m q : ℕ}
    (hq_mod : q % B = qRem)
    (hB : 1 < B)
    (hP : 2 ^ P % B = 1)
    (hhit : ((2 ^ R % B) * qRem + 1) % B = 0) :
    B ∣ 2 ^ (P * m + R) * q + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hm : 2 ^ (P * m) % B = 1 := pow_period_mul_mod_eq_one hB hP m
  have hpow : 2 ^ (P * m + R) % B = 2 ^ R % B := by
    rw [pow_add, Nat.mul_mod, hm, one_mul, Nat.mod_mod]
  rw [Nat.add_mod, Nat.mul_mod, hpow, hq_mod, ← Nat.add_mod ((2 ^ R % B) * qRem) 1 B]
  exact hhit

private theorem mod_factor_of_modEq_modulus {q B : ℕ}
    (hmodEq : q ≡ sierpinskiMirrorResidue [MOD sierpinskiMirrorModulus])
    (hdvd : B ∣ sierpinskiMirrorModulus) :
    q % B = sierpinskiMirrorResidue % B :=
  hmodEq.of_dvd hdvd

/-- Every `q ≡ sierpinskiMirrorResidue [MOD sierpinskiMirrorModulus]` makes `2^a * q + 1`
composite for every exponent `a : ℕ`. -/
theorem not_prime_two_pow_mul_add_one_of_sierpinski_modEq {q a : ℕ}
    (hmodEq : q ≡ sierpinskiMirrorResidue [MOD sierpinskiMirrorModulus]) :
    ¬ (2 ^ a * q + 1).Prime := by
  have hq_ge : sierpinskiMirrorResidue ≤ q := by
    have hrem : q % sierpinskiMirrorModulus = sierpinskiMirrorResidue := by
      rw [Nat.ModEq] at hmodEq
      have hr_lt : sierpinskiMirrorResidue < sierpinskiMirrorModulus := by
        norm_num [sierpinskiMirrorResidue, sierpinskiMirrorModulus]
      rwa [Nat.mod_eq_of_lt hr_lt] at hmodEq
    rw [← hrem]
    exact Nat.mod_le q sierpinskiMirrorModulus
  have hgt_big : 6700417 < 2 ^ a * q + 1 := by
    have hpow_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have hr_gt : 6700417 < sierpinskiMirrorResidue := by norm_num [sierpinskiMirrorResidue]
    nlinarith
  have composite_of_dvd : ∀ B : ℕ, 1 < B → B ≤ 6700417 → B ∣ 2 ^ a * q + 1 →
      ¬ (2 ^ a * q + 1).Prime := by
    intro B hB1 hBle hdvd hp
    rcases hp.eq_one_or_self_of_dvd B hdvd with h1 | hself <;> omega
  by_cases ha2 : a % 2 = 1
  · have ha_eq : a = 2 * (a / 2) + 1 := by omega
    apply composite_of_dvd 3 (by decide) (by decide)
    rw [ha_eq]
    exact factor_dvd_two_pow_mul_add_one
      (mod_factor_of_modEq_modulus hmodEq (by norm_num [sierpinskiMirrorModulus]))
      (by decide) (by norm_num) (by norm_num [sierpinskiMirrorResidue])
  · by_cases ha4 : a % 4 = 2
    · have ha_eq : a = 4 * (a / 4) + 2 := by omega
      apply composite_of_dvd 5 (by decide) (by decide)
      rw [ha_eq]
      exact factor_dvd_two_pow_mul_add_one
        (mod_factor_of_modEq_modulus hmodEq (by norm_num [sierpinskiMirrorModulus]))
        (by decide) (by norm_num) (by norm_num [sierpinskiMirrorResidue])
    · by_cases ha8 : a % 8 = 4
      · have ha_eq : a = 8 * (a / 8) + 4 := by omega
        apply composite_of_dvd 17 (by decide) (by decide)
        rw [ha_eq]
        exact factor_dvd_two_pow_mul_add_one
          (mod_factor_of_modEq_modulus hmodEq (by norm_num [sierpinskiMirrorModulus]))
          (by decide) (by norm_num) (by norm_num [sierpinskiMirrorResidue])
      · by_cases ha16 : a % 16 = 8
        · have ha_eq : a = 16 * (a / 16) + 8 := by omega
          apply composite_of_dvd 257 (by decide) (by decide)
          rw [ha_eq]
          exact factor_dvd_two_pow_mul_add_one
            (mod_factor_of_modEq_modulus hmodEq (by norm_num [sierpinskiMirrorModulus]))
            (by decide) (by norm_num) (by norm_num [sierpinskiMirrorResidue])
        · by_cases ha32 : a % 32 = 16
          · have ha_eq : a = 32 * (a / 32) + 16 := by omega
            apply composite_of_dvd 65537 (by decide) (by decide)
            rw [ha_eq]
            exact factor_dvd_two_pow_mul_add_one
              (mod_factor_of_modEq_modulus hmodEq (by norm_num [sierpinskiMirrorModulus]))
              (by decide) (by norm_num) (by norm_num [sierpinskiMirrorResidue])
          · by_cases ha64 : a % 64 = 32
            · have ha_eq : a = 64 * (a / 64) + 32 := by omega
              apply composite_of_dvd 641 (by decide) (by decide)
              rw [ha_eq]
              exact factor_dvd_two_pow_mul_add_one
                (mod_factor_of_modEq_modulus hmodEq (by norm_num [sierpinskiMirrorModulus]))
                (by decide) (by norm_num) (by norm_num [sierpinskiMirrorResidue])
            · have ha_eq : a = 64 * (a / 64) + 0 := by omega
              apply composite_of_dvd 6700417 (by decide) (by decide)
              rw [ha_eq]
              exact factor_dvd_two_pow_mul_add_one
                (mod_factor_of_modEq_modulus hmodEq (by norm_num [sierpinskiMirrorModulus]))
                (by decide) (by norm_num) (by norm_num [sierpinskiMirrorResidue])

theorem fermatNumber_mod_three_ne_one (j : ℕ) :
    fermatNumber j % 3 ≠ 1 := by
  rcases j with _ | j'
  · decide
  · dsimp [fermatNumber]
    have hpow : 2 ^ (2 ^ (j' + 1)) % 3 = 1 := by
      rw [pow_succ']
      exact pow_period_mul_mod_eq_one (P := 2) (B := 3) (by decide) (by decide) (2 ^ j')
    omega

theorem not_fermatSquareActive_of_mod_three_eq_one {t q : ℕ} (hq3 : q % 3 = 1) :
    ¬ fermatSquareActive t q := by
  rintro ⟨j, hq_fj, _, _, _⟩
  rw [hq_fj] at hq3
  exact fermatNumber_mod_three_ne_one j hq3

/-- **Sierpiński Congruence Empty-Fiber Theorem for Open Problem 16(a)**:
Every prime `q ≡ sierpinskiMirrorResidue [MOD sierpinskiMirrorModulus]` is odd and satisfies
`X_{2^s q} = ∅` for every `s ≥ 1`. -/
theorem mirror_family_empty_of_sierpinski_modEq {q : ℕ}
    (hq : q.Prime)
    (hmodEq : q ≡ sierpinskiMirrorResidue [MOD sierpinskiMirrorModulus]) :
    q % 2 = 1 ∧ ∀ s : ℕ, 1 ≤ s → totientFiberFinset (2 ^ s * q) = ∅ := by
  have hq_mod3 : q % 3 = 1 := by
    rw [mod_factor_of_modEq_modulus hmodEq (by norm_num [sierpinskiMirrorModulus])]
    norm_num [sierpinskiMirrorResidue]
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · norm_num at hq_mod3
    · exact hodd
  refine ⟨hq_odd, ?_⟩
  intro s hs
  rw [← Finset.card_eq_zero, mirror_family_master_card_eq hq hq_odd hs]
  have hodd_zero : ∀ t : ℕ, 1 ≤ t → oddMirrorCardFormula t q = 0 := by
    intro t _
    dsimp [oddMirrorCardFormula]
    have hmix_emp : mixedPrimeExponents t q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      simp only [mixedPrimeExponents, Finset.mem_filter] at ha
      exact not_prime_two_pow_mul_add_one_of_sierpinski_modEq hmodEq ha.2.1
    have hnot_sq : ¬ fermatSquareActive t q :=
      not_fermatSquareActive_of_mod_three_eq_one hq_mod3
    simp [hmix_emp, hnot_sq]
  rw [hodd_zero s hs, Finset.sum_eq_zero]
  · simp
  · intro t ht
    exact hodd_zero t (Finset.mem_Icc.mp ht).1

/-- **Infinitely Many Odd Primes Satisfy `X_{2^s q} = ∅` for All `s ≥ 1`
(Unconditional Resolution of He's Open Problem 16(a) via Dirichlet's Theorem)**: -/
theorem infinite_primes_mirror_family_always_empty :
    Set.Infinite {q : ℕ | q.Prime ∧ q % 2 = 1 ∧
      ∀ s : ℕ, 1 ≤ s → totientFiberFinset (2 ^ s * q) = ∅} := by
  have hdir : Set.Infinite
      {q : ℕ | q.Prime ∧ q ≡ sierpinskiMirrorResidue [MOD sierpinskiMirrorModulus]} :=
    Nat.infinite_setOfPred_prime_and_modEq
      (by norm_num [sierpinskiMirrorModulus])
      sierpinskiMirrorResidue_coprime_modulus
  refine hdir.mono ?_
  rintro q ⟨hq, hmodEq⟩
  rcases mirror_family_empty_of_sierpinski_modEq hq hmodEq with ⟨hq_odd, hemp⟩
  exact ⟨hq, hq_odd, hemp⟩

/-- **Infinitely Many Odd Primes Satisfy `|X_{2^s q}| ∈ {0, 2}` for All `s ≥ 1`
(Direct Congruence Answer to He's Open Problem 16(a))**: -/
theorem infinite_primes_mirror_family_zero_or_two :
    Set.Infinite {q : ℕ | q.Prime ∧ q % 2 = 1 ∧
      ∀ s : ℕ, 1 ≤ s →
        (totientFiberFinset (2 ^ s * q)).card = 0 ∨
        (totientFiberFinset (2 ^ s * q)).card = 2} := by
  refine infinite_primes_mirror_family_always_empty.mono ?_
  rintro q ⟨hq, hq_odd, hemp⟩
  exact ⟨hq, hq_odd, (mirror_family_zero_or_two_iff_always_empty hq hq_odd).mpr hemp⟩

/-! ## Section 4: Complete Verification of Carmichael's Conjecture on `X_{q p^s}` for All `q ≠ p` -/

theorem totientFiber_empty_of_odd_ge_three {k : ℕ} (hk3 : 3 ≤ k) (hk_odd : k % 2 = 1) :
    totientFiberFinset k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  have htot : n.totient = k := (mem_totientFiberFinset_iff (by omega)).mp hn
  by_cases hn2 : n ≤ 2
  · interval_cases n <;> simp at htot <;> omega
  · rcases Nat.totient_even (by omega : 2 < n) with ⟨t, ht⟩
    omega

theorem totientFiber_two_mul_odd_card_eq_two_mul {k : ℕ}
    (hk3 : 3 ≤ k) (hk_odd : k % 2 = 1) :
    (totientFiberFinset (2 * k)).card =
      2 * (oddTotientFiberFinset (2 * k)).card := by
  set O := oddTotientFiberFinset (2 * k)
  set E := O.image (fun m => 2 * m)
  have hdisj : Disjoint O E := by
    rw [Finset.disjoint_left]
    intro n hnO hnE
    have hodd : n % 2 = 1 := (mem_oddTotientFiberFinset_iff (by omega)).mp hnO |>.1
    rcases Finset.mem_image.mp hnE with ⟨m, _, rfl⟩
    omega
  have hunion : totientFiberFinset (2 * k) = O ∪ E := by
    ext n
    simp only [Finset.mem_union, O, E, Finset.mem_image,
      mem_totientFiberFinset_iff (by omega : 1 ≤ 2 * k),
      mem_oddTotientFiberFinset_iff (by omega : 1 ≤ 2 * k)]
    constructor
    · intro htot
      rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · right
        by_cases hmod4 : n % 4 = 2
        · refine ⟨n / 2, ⟨by omega, ?_⟩, by omega⟩
          have hn_eq : n = 2 * (n / 2) := by omega
          have hodd_half : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
          rw [hn_eq, Nat.totient_two_mul_of_odd hodd_half] at htot
          exact htot
        · exfalso
          have hmod0 : n % 4 = 0 := by omega
          have hn_eq : n = 2 * (n / 2) := by omega
          have heven_half : Even (n / 2) := ⟨n / 4, by omega⟩
          rw [hn_eq, Nat.totient_two_mul_of_even heven_half] at htot
          have hhalf_tot : (n / 2).totient = k := by omega
          have hmem : n / 2 ∈ totientFiberFinset k :=
            (mem_totientFiberFinset_iff (by omega)).mpr hhalf_tot
          rw [totientFiber_empty_of_odd_ge_three hk3 hk_odd] at hmem
          simp at hmem
      · exact Or.inl ⟨hodd, htot⟩
    · rintro (⟨_, htot⟩ | ⟨m, ⟨hm_odd, htot⟩, rfl⟩)
      · exact htot
      · rw [Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr hm_odd)]
        exact htot
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by
    dsimp at h; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
  ring

private theorem odd_pow_mod_two {p : ℕ} (hp_odd : p % 2 = 1) :
    ∀ s : ℕ, (p ^ s) % 2 = 1
  | 0 => rfl
  | s + 1 => by
      rw [pow_succ, Nat.mul_mod, odd_pow_mod_two hp_odd s, hp_odd]

/-- **Complete Verification of Carmichael's Totient Conjecture on `X_{q p^s}` Across All
Distinct Primes `q ≠ p` and All Exponents `s ≥ 1`
(Completing T.-X. He, `arXiv:2610.34808`, Including Open Problem 16(b))**: -/
theorem distinct_primes_totient_fiber_card_ne_one {q p s : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) (hs : 1 ≤ s) :
    (totientFiberFinset (q * p ^ s)).card ≠ 1 := by
  rcases hq.eq_two_or_odd with rfl | hq_odd
  · rcases hp.eq_two_or_odd with rfl | hp_odd
    · exact False.elim (hne rfl)
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hps3 : 3 ≤ p ^ s := by
        calc
          3 ≤ p ^ 1 := by simpa using hp3
          _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs
      have hps_odd : (p ^ s) % 2 = 1 := odd_pow_mod_two hp_odd s
      rw [totientFiber_two_mul_odd_card_eq_two_mul hps3 hps_odd]
      omega
  · rcases hp.eq_two_or_odd with rfl | hp_odd
    · rw [Nat.mul_comm]
      exact mirror_family_card_ne_one hq hq_odd hs
    · have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hps3 : 3 ≤ p ^ s := by
        calc
          3 ≤ p ^ 1 := by simpa using hp3
          _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs
      have hk3 : 3 ≤ q * p ^ s := by nlinarith
      have hk_odd : (q * p ^ s) % 2 = 1 := by
        rw [Nat.mul_mod, hq_odd, odd_pow_mod_two hp_odd s]
      rw [totientFiber_empty_of_odd_ge_three hk3 hk_odd, Finset.card_empty]
      decide

/-! ## Section 5: Post-Horizon Permanent Floor and Euler-Horizon Strict Non-Monotonicity -/

/-- **Permanent Post-Horizon Cardinality Floor (`s ≥ a + 32`)**:
Whenever `(2^a q + 1)` is prime for an odd prime `q` and `a ≥ 1`, every exponent `s ≥ a + 32`
(across and beyond Euler's composite `F_5 = 2^32 + 1` threshold) satisfies `32 ≤ |X_{2^s q}|`. -/
theorem mirror_family_permanent_floor_above_fermat_horizon {q a s : ℕ}
    (hq : q.Prime) (hq_odd : q % 2 = 1) (ha : 1 ≤ a)
    (hℓ : (2 ^ a * q + 1).Prime) (hs : a + 32 ≤ s) :
    32 ≤ (totientFiberFinset (2 ^ s * q)).card := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rw [mirror_family_dyadic_card_eq hq3 hq_odd (by omega)]
  have hsub : Finset.Icc a (a + 31) ⊆ Finset.Icc 1 (s - 1) := by
    intro t ht
    simp only [Finset.mem_Icc] at ht ⊢
    omega
  have hcard_Icc : (Finset.Icc a (a + 31)).card = 32 := by
    rw [Nat.card_Icc]
    omega
  have hsum_window :
      32 ≤ (Finset.Icc a (a + 31)).sum
        (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) := by
    calc
      32 = (Finset.Icc a (a + 31)).sum (fun _ => 1) := by
        rw [Finset.sum_const, hcard_Icc, smul_eq_mul, mul_one]
      _ ≤ (Finset.Icc a (a + 31)).sum
          (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) := by
        apply Finset.sum_le_sum
        intro t ht
        have ht_bounds := Finset.mem_Icc.mp ht
        have heq_t : a + (t - a) = t := by omega
        have hpos := oddTotientFiber_card_pos_of_mixed_prime hq hq_odd ha hℓ
          (d := t - a) (by omega)
        rwa [heq_t] at hpos
  have hsum_le :
      (Finset.Icc a (a + 31)).sum
        (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) ≤
      (Finset.Icc 1 (s - 1)).sum
        (fun t => (oddTotientFiberFinset (2 ^ t * q)).card) :=
    Finset.sum_le_sum_of_subset hsub
  omega

theorem not_fermatBitValid_thirtyTwo : ¬ fermatBitValid 32 := by
  intro hval
  have h5_mem : 5 ∈ binarySupport 32 := by
    have hsum : ({5} : Finset ℕ).sum (fun i => 2 ^ i) = 32 := by decide
    have hEq := eq_binarySupport_of_sum_two_pow_eq hsum
    rw [← hEq]
    simp
  exact oddTotient_two_pow_thirtyTwo_empty.1 (hval 5 h5_mem)

theorem thirtyOne_not_prime_two_pow_mul_add_one_of_ne_eight {a : ℕ}
    (ha1 : 1 ≤ a) (ha40 : a ≤ 40) (hne : a ≠ 8) :
    ¬ (2 ^ a * 31 + 1).Prime := by
  have hpow_ge2 : 2 ≤ 2 ^ a := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
  by_cases ha_odd : a % 2 = 1
  · have ha_eq : a = 2 * (a / 2) + 1 := by omega
    have hdvd : 3 ∣ 2 ^ a * 31 + 1 := by
      rw [ha_eq]
      exact factor_dvd_two_pow_mul_add_one (q := 31) (qRem := 1) (by decide)
        (by decide) (by norm_num) (by norm_num)
    intro hp
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
  · by_cases ha_mod4 : a % 4 = 2
    · have ha_eq : a = 4 * (a / 4) + 2 := by omega
      have hdvd : 5 ∣ 2 ^ a * 31 + 1 := by
        rw [ha_eq]
        exact factor_dvd_two_pow_mul_add_one (q := 31) (qRem := 1) (by decide)
          (by decide) (by norm_num) (by norm_num)
      intro hp
      rcases hp.eq_one_or_self_of_dvd 5 hdvd with h1 | hself <;> omega
    · by_cases ha_mod12 : a % 12 = 4
      · have ha_eq : a = 12 * (a / 12) + 4 := by omega
        have hdvd : 7 ∣ 2 ^ a * 31 + 1 := by
          rw [ha_eq]
          exact factor_dvd_two_pow_mul_add_one (q := 31) (qRem := 3) (by decide)
            (by decide) (by norm_num) (by norm_num)
        intro hp
        rcases hp.eq_one_or_self_of_dvd 7 hdvd with h1 | hself <;> omega
      · have hrem : a = 12 ∨ a = 20 ∨ a = 24 ∨ a = 32 ∨ a = 36 := by omega
        rcases hrem with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem thirtyOne_oddMirrorCardFormula_eq {t : ℕ} (ht1 : 1 ≤ t) (ht40 : t ≤ 40) :
    oddMirrorCardFormula t 31 = if 8 ≤ t ∧ t ≤ 39 then 1 else 0 := by
  dsimp [oddMirrorCardFormula]
  have hnot_sq : ¬ fermatSquareActive t 31 :=
    not_fermatSquareActive_of_mod_three_eq_one (by decide)
  simp only [hnot_sq, ↓reduceIte, Nat.add_zero]
  by_cases hwin : 8 ≤ t ∧ t ≤ 39
  · simp only [hwin.1, hwin.2, and_self, ↓reduceIte]
    have hsingleton : mixedPrimeExponents t 31 = {8} := by
      ext a
      simp only [mixedPrimeExponents, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ha1, _⟩, hℓ, _⟩
        by_contra hne8
        exact thirtyOne_not_prime_two_pow_mul_add_one_of_ne_eight ha1 (by omega) hne8 hℓ
      · rintro rfl
        refine ⟨⟨by decide, hwin.1⟩, by norm_num, ?_⟩
        exact fermatBitValid_of_lt_thirtyTwo (by omega)
    rw [hsingleton, Finset.card_singleton]
  · have hite0 : (if 8 ≤ t ∧ t ≤ 39 then 1 else 0) = 0 := by simp [hwin]
    rw [hite0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp only [mixedPrimeExponents, Finset.mem_filter, Finset.mem_Icc] at ha
    rcases ha with ⟨⟨ha1, ha_le⟩, hℓ, hval⟩
    by_cases ha8 : a = 8
    · subst ha8
      have ht_eq40 : t = 40 := by omega
      subst ht_eq40
      exact not_fermatBitValid_thirtyTwo hval
    · exact thirtyOne_not_prime_two_pow_mul_add_one_of_ne_eight ha1 (by omega) ha8 hℓ

private theorem thirtyOne_mirror_card_eq_zero_of_le_seven {s : ℕ}
    (hs1 : 1 ≤ s) (hs7 : s ≤ 7) :
    (totientFiberFinset (2 ^ s * 31)).card = 0 := by
  have h31_p : (31 : ℕ).Prime := by norm_num
  have h31_odd : 31 % 2 = 1 := by decide
  rw [mirror_family_master_card_eq h31_p h31_odd hs1,
    thirtyOne_oddMirrorCardFormula_eq hs1 (by omega)]
  have hnot : (if 8 ≤ s ∧ s ≤ 39 then 1 else 0) = 0 := by
    have hn : ¬ (8 ≤ s ∧ s ≤ 39) := by omega
    simp [hn]
  rw [hnot, Nat.mul_zero, Nat.zero_add]
  apply Finset.sum_eq_zero
  intro t ht
  have ht_b := Finset.mem_Icc.mp ht
  rw [thirtyOne_oddMirrorCardFormula_eq ht_b.1 (by omega)]
  have hnot_t : ¬ (8 ≤ t ∧ t ≤ 39) := by omega
  simp [hnot_t]

private theorem thirtyOne_mirror_card_eq_sub_six {s : ℕ}
    (hs8 : 8 ≤ s) (hs39 : s ≤ 39) :
    (totientFiberFinset (2 ^ s * 31)).card = s - 6 := by
  have h31_p : (31 : ℕ).Prime := by norm_num
  have h31_odd : 31 % 2 = 1 := by decide
  rw [mirror_family_master_card_eq h31_p h31_odd (by omega),
    thirtyOne_oddMirrorCardFormula_eq (by omega) (by omega)]
  simp only [hs8, hs39, and_self, ↓reduceIte]
  have hsplit_Icc :
      Finset.Icc 1 (s - 1) = Finset.Icc 1 7 ∪ Finset.Icc 8 (s - 1) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 7) (Finset.Icc 8 (s - 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  rw [hsplit_Icc, Finset.sum_union hdisj]
  have hsum_lo : (Finset.Icc 1 7).sum (fun t => oddMirrorCardFormula t 31) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have ht_b := Finset.mem_Icc.mp ht
    rw [thirtyOne_oddMirrorCardFormula_eq ht_b.1 (by omega)]
    have hnot_t : ¬ (8 ≤ t ∧ t ≤ 39) := by omega
    simp [hnot_t]
  have hsum_hi : (Finset.Icc 8 (s - 1)).sum (fun t => oddMirrorCardFormula t 31) = s - 8 := by
    have hcongr :
        (Finset.Icc 8 (s - 1)).sum (fun t => oddMirrorCardFormula t 31) =
          (Finset.Icc 8 (s - 1)).sum (fun _ => 1) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht_b := Finset.mem_Icc.mp ht
      rw [thirtyOne_oddMirrorCardFormula_eq (by omega) (by omega)]
      have ht39 : t ≤ 39 := by omega
      simp only [ht_b.1, ht39, and_self, ↓reduceIte]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  rw [hsum_lo, hsum_hi]
  omega

private theorem thirtyOne_mirror_card_at_forty_aux {s : ℕ} (hs40 : s = 40) :
    (totientFiberFinset (2 ^ s * 31)).card = 32 := by
  have h31_p : (31 : ℕ).Prime := by norm_num
  have h31_odd : 31 % 2 = 1 := by decide
  rw [mirror_family_master_card_eq h31_p h31_odd (by omega),
    thirtyOne_oddMirrorCardFormula_eq (by omega) (by omega)]
  have hnot : (if 8 ≤ s ∧ s ≤ 39 then 1 else 0) = 0 := by
    have hn : ¬ (8 ≤ s ∧ s ≤ 39) := by omega
    simp [hn]
  rw [hnot, Nat.mul_zero, Nat.zero_add]
  have hsplit_Icc :
      Finset.Icc 1 (s - 1) = Finset.Icc 1 7 ∪ Finset.Icc 8 (s - 1) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 7) (Finset.Icc 8 (s - 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  rw [hsplit_Icc, Finset.sum_union hdisj]
  have hsum_lo : (Finset.Icc 1 7).sum (fun t => oddMirrorCardFormula t 31) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have ht_b := Finset.mem_Icc.mp ht
    rw [thirtyOne_oddMirrorCardFormula_eq ht_b.1 (by omega)]
    have hnot_t : ¬ (8 ≤ t ∧ t ≤ 39) := by omega
    simp [hnot_t]
  have hsum_hi : (Finset.Icc 8 (s - 1)).sum (fun t => oddMirrorCardFormula t 31) = s - 8 := by
    have hcongr :
        (Finset.Icc 8 (s - 1)).sum (fun t => oddMirrorCardFormula t 31) =
          (Finset.Icc 8 (s - 1)).sum (fun _ => 1) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht_b := Finset.mem_Icc.mp ht
      rw [thirtyOne_oddMirrorCardFormula_eq (by omega) (by omega)]
      have ht39 : t ≤ 39 := by omega
      simp only [ht_b.1, ht39, and_self, ↓reduceIte]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  rw [hsum_lo, hsum_hi]
  omega

/-- **Exact Mirror Trajectory and Euler-Horizon Strict Drop at He's Table-2 Prime `q = 31`**:
For `q = 31` (which satisfies `|X_{2^s ⋅ 31}| = 0` for `1 ≤ s ≤ 4` in Table 2 of `arXiv:2610.34808`):
1. `|X_{2^s ⋅ 31}| = 0` for all `1 ≤ s ≤ 7`.
2. `|X_{2^s ⋅ 31}| = s - 6` for all `8 ≤ s ≤ 39` (climbing from `2` at `s = 8` to `33` at `s = 39`).
3. At Euler's `F_5 = 2^32 + 1` horizon `s = 40`, `|X_{2^40 ⋅ 31}| = 32 < 33 = |X_{2^39 ⋅ 31}|`. -/
theorem thirtyOne_mirror_exact_trajectory :
    (∀ s : ℕ, 1 ≤ s → s ≤ 7 → (totientFiberFinset (2 ^ s * 31)).card = 0) ∧
    (∀ s : ℕ, 8 ≤ s → s ≤ 39 → (totientFiberFinset (2 ^ s * 31)).card = s - 6) ∧
    (totientFiberFinset (2 ^ 39 * 31)).card = 33 ∧
    (totientFiberFinset (2 ^ 40 * 31)).card = 32 :=
  ⟨fun _ hs1 hs7 => thirtyOne_mirror_card_eq_zero_of_le_seven hs1 hs7,
   fun _ hs8 hs39 => thirtyOne_mirror_card_eq_sub_six hs8 hs39,
   (thirtyOne_mirror_card_eq_sub_six (s := 39) (by decide) (by decide)).trans (by norm_num),
   thirtyOne_mirror_card_at_forty_aux rfl⟩

/-- **Euler-Horizon Strict Non-Monotonicity of `s ↦ |X_{2^s q}|`**:
There exists an odd prime `q` (`q = 31`, from He's Table 2) and an exponent `s ≥ 1` (`s = 39`)
such that `|X_{2^{s + 1} q}| < |X_{2^s q}|`. -/
theorem mirror_family_euler_horizon_non_monotone :
    ∃ q s : ℕ, q.Prime ∧ q % 2 = 1 ∧ 1 ≤ s ∧
      (totientFiberFinset (2 ^ (s + 1) * q)).card <
        (totientFiberFinset (2 ^ s * q)).card := by
  refine ⟨31, 39, by norm_num, by decide, by decide, ?_⟩
  rw [show (39 : ℕ) + 1 = 40 from rfl,
    thirtyOne_mirror_exact_trajectory.2.2.1, thirtyOne_mirror_exact_trajectory.2.2.2]
  decide

end TruthMines.CarmichaelTotientMirrorFamily
