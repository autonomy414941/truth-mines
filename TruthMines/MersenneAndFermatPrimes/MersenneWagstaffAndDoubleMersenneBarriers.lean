import TruthMines.MersenneAndFermatPrimes.SquarefreenessAndWieferichBarriers
import Mathlib.NumberTheory.LucasLehmer

/-!
# Sophie Germain Dual Divisibility, the New Mersenne Conjecture, Double-Mersenne Frontiers, and Chen's 2025 Conjecture Barriers

Establishes structural divisibility equivalences, pure-kernel Pocklington/Lucas–Lehmer frontier
classifications, and double-Mersenne method barriers for **Mersenne primes** (`M_p = 2^p - 1`),
**Wagstaff primes** (`W_p = (2^p + 1) / 3`), **Catalan–Mersenne numbers**, the **1989
Bateman–Selfridge–Wagstaff New Mersenne Conjecture**, and **Chen's 2025 Mersenne Conjecture**
(Wagstaff, *J. Integer Seq.* 28 (2025), Article 25.7.2):

1. **Euler–Lagrange Dual Sophie Germain Equivalences & Mutual Exclusion Barrier**:
   - `two_mul_add_one_dvd_mersenne_iff`: for every odd prime `p`,
     `(2p + 1) ∣ M_p ↔ (Nat.Prime (2p + 1) ∧ p % 4 = 3)`.
   - `two_mul_add_one_dvd_wagstaff_iff`: for every odd prime `p`,
     `(2p + 1) ∣ W_p ↔ (Nat.Prime (2p + 1) ∧ p % 4 = 1)`.
   - `sophie_germain_mersenne_wagstaff_exclusion_barrier`: for every Sophie Germain prime `p > 5`
     (`Nat.Prime p ∧ Nat.Prime (2p + 1)`), `2p + 1` properly divides either `M_p` (when `p % 4 = 3`)
     or `W_p` (when `p % 4 = 1`), so `M_p` and `W_p` can never both be prime.
2. **Block-Chunked Pocklington Engine & Bateman–Selfridge–Wagstaff New Mersenne Conjecture up to `p ≤ 127`**:
   - Pure-kernel Pocklington primality theorem (`prime_of_pocklington_certificate`) backed by
     two-level block modular exponentiation (`powModFast`, depth `outer + blk`), certifying all
     nine known triple-coincidence primes `p ∈ {3, 5, 7, 13, 17, 19, 31, 61, 127}` (OEIS A107360,
     including the `38`-digit Wagstaff prime `W_{127}` and `39`-digit Mersenne prime `M_{127}`).
   - `prime_of_mersenneNumber_prime` and `odd_prime_of_wagstaffNumber_prime`: primality of `M_n` or
     `W_n` for odd `n ≥ 3` forces `n` to be prime.
   - `newMersenneConjecture_holds_up_to_hundred_twenty_seven`: complete pure-kernel verification of
     the 1989 New Mersenne Conjecture across all odd `3 ≤ p ≤ 127` (covering Mersenne's classical
     range including `p = 67`, `89`, `107`, and `127`).
3. **Complete Double-Mersenne Classification Below the Open Frontier `M_{M_{61}}` & Catalan–Mersenne Frontier**:
   - `catalanMersenne_prime_up_to_four`: certifies primality of all five known Catalan–Mersenne
     primes `c_0 = 2, c_1 = 3, c_2 = 7, c_3 = 127, c_4 = 2^{127} - 1`.
   - `doubleMersenne_prime_iff_below_sixty_one`: for all `n < 61`, `M_{M_n}` is prime if and only
     if `n ∈ {2, 3, 5, 7}`, certifying compositeness of `M_{M_{13}}`, `M_{M_{17}}`, `M_{M_{19}}`,
     and the `646,456,993`-digit triple-Mersenne number `M_{M_{31}}`, while certifying
     `Nat.Prime M_{61}` so `M_{M_{61}}` is the exact smallest open Double-Mersenne number.
4. **Chen's 2025 Mersenne Conjecture & Wagstaff's Double-Mersenne Incompatibility Theorem
   (*J. Integer Seq.* 28 (2025), Article 25.7.2)**:
   - `mersenne_mod_eq_one_iff_orderOf_dvd_pred`: Wagstaff's exact order reduction
     `M_q % p = 1 ↔ orderOf (2 : ZMod p) ∣ (q - 1)` for odd primes `p` and `q ≥ 1`.
   - `doubleMersenne_chen_incompatibility`: whenever `2 ≤ r`, `1 ≤ q < M_r`, `r ∣ (q - 1)`, and
     `M_q` is prime, Chen's 2025 conjecture at `M_r` forces `¬ Nat.Prime M_{M_r}`; instantiated
     unconditionally at `(13, 521)` and at the open double-Mersenne frontiers `(89, 19937)` and
     `(107, 86243)`.
-/

namespace TruthMines.MersenneAndFermatPrimes

@[simp]
theorem mersenne_eq_mersenneNumber (n : ℕ) : mersenne n = mersenneNumber n := rfl

/-- The `n`-th double Mersenne number `M_{M_n} = 2^{2^n - 1} - 1`. -/
def doubleMersenneNumber (n : ℕ) : ℕ :=
  mersenneNumber (mersenneNumber n)

/-- The Catalan–Mersenne tower `c_0 = 2`, `c_{k+1} = 2^{c_k} - 1`. -/
def catalanMersenne : ℕ → ℕ
  | 0 => 2
  | k + 1 => mersenneNumber (catalanMersenne k)

/-! ## Two-Level Block-Chunked Binary Modular Exponentiation (`O(outer + blk)` Stack Depth) -/

/-- Single 4-bit (base-16) modular exponentiation step so `128`-bit exponents finish in `32` steps. -/
def powModStep (acc base exp modulus : ℕ) : ℕ × ℕ × ℕ :=
  ((acc * (base ^ (exp % 16))) % modulus, (base ^ 16) % modulus, exp / 16)

/-- Processes `blk` 4-bit steps of modular exponentiation. -/
def powModBlock : ℕ → (ℕ × ℕ × ℕ) → ℕ → (ℕ × ℕ × ℕ)
  | 0, st, _ => st
  | k + 1, (acc, base, exp), m => powModBlock k (powModStep acc base exp m) m

/-- Processes `outer` blocks of `blk` 4-bit steps (`4 * outer * blk` total bits). -/
def powModOuter : ℕ → ℕ → (ℕ × ℕ × ℕ) → ℕ → ℕ
  | 0, _, (acc, _, _), m => acc % m
  | o + 1, blk, st, m => powModOuter o blk (powModBlock blk st m) m

/-- Fast low-depth modular exponentiation `powModFast outer blk base exp modulus = (base ^ exp) % modulus`
for `exp < 16 ^ (outer * blk)`. -/
def powModFast (outer blk base exp modulus : ℕ) : ℕ :=
  powModOuter outer blk (1, base, exp) modulus

theorem powModStep_spec (acc base exp m : ℕ) :
    ((powModStep acc base exp m).1 * (powModStep acc base exp m).2.1 ^ (powModStep acc base exp m).2.2) % m =
      (acc * base ^ exp) % m ∧
    (powModStep acc base exp m).2.2 = exp / 16 := by
  refine ⟨?_, rfl⟩
  dsimp only [powModStep]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, mul_assoc, ← pow_add,
    Nat.mod_add_div]

theorem powModBlock_spec :
    ∀ (blk : ℕ) (st : ℕ × ℕ × ℕ) (m : ℕ),
      ((powModBlock blk st m).1 * (powModBlock blk st m).2.1 ^ (powModBlock blk st m).2.2) % m =
        (st.1 * st.2.1 ^ st.2.2) % m ∧
      (powModBlock blk st m).2.2 = st.2.2 / (16 ^ blk)
  | 0, (acc, base, exp), m => by simp [powModBlock]
  | k + 1, (acc, base, exp), m => by
      simp only [powModBlock]
      rcases powModBlock_spec k (powModStep acc base exp m) m with ⟨hinv, hexp⟩
      rcases powModStep_spec acc base exp m with ⟨hstep_inv, hstep_exp⟩
      refine ⟨hinv.trans hstep_inv, ?_⟩
      rw [hexp, hstep_exp, Nat.div_div_eq_div_mul, ← pow_succ']

theorem powModOuter_spec :
    ∀ (outer blk : ℕ) (st : ℕ × ℕ × ℕ) (m : ℕ),
      st.2.2 < 16 ^ (outer * blk) →
      powModOuter outer blk st m = (st.1 * st.2.1 ^ st.2.2) % m
  | 0, blk, (acc, base, exp), m, hlt => by
      have hexp0 : exp = 0 := by simp at hlt; omega
      subst hexp0
      simp [powModOuter]
  | o + 1, blk, st, m, hlt => by
      simp only [powModOuter]
      rcases powModBlock_spec blk st m with ⟨hinv, hexp⟩
      have hdiv_lt : (powModBlock blk st m).2.2 < 16 ^ (o * blk) := by
        rw [hexp, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        have hmul : o * blk + blk = (o + 1) * blk := by ring
        rwa [hmul]
      rw [powModOuter_spec o blk (powModBlock blk st m) m hdiv_lt, hinv]

theorem powModFast_eq {outer blk base exp m : ℕ} (hlt : exp < 16 ^ (outer * blk)) :
    powModFast outer blk base exp m = (base ^ exp) % m := by
  unfold powModFast
  rw [powModOuter_spec outer blk (1, base, exp) m hlt, one_mul]

theorem zmod_pow_eq_one_of_powModFast {outer blk a e m : ℕ}
    (he : e < 16 ^ (outer * blk)) (h : powModFast outer blk a e m = 1) :
    ((a : ℕ) : ZMod m) ^ e = 1 := by
  have hrem := (powModFast_eq (base := a) (m := m) he).symm.trans h
  have hcast : ((a ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [← ZMod.natCast_mod, hrem]
  simpa using hcast

/-! ## Primality of `M_n` or `W_n` Forces Primality of Odd `n` -/

theorem three_mul_wagstaffNumber_of_odd {n : ℕ} (hodd : Odd n) :
    3 * wagstaffNumber n = 2 ^ n + 1 := by
  unfold wagstaffNumber
  have hdvd : 3 ∣ (2 ^ n + 1) := add_one_dvd_pow_add_one_of_odd 2 hodd
  exact Nat.mul_div_cancel' hdvd

/-- If `M_n = 2^n - 1` is prime, then `n` is prime. -/
theorem prime_of_mersenneNumber_prime {n : ℕ} (h : Nat.Prime (mersenneNumber n)) :
    Nat.Prime n := by
  by_cases hn0 : n = 0
  · subst hn0; revert h; decide
  · by_cases hn1 : n = 1
    · subst hn1; revert h; decide
    · by_contra hnot
      have hmin_p : Nat.Prime n.minFac := Nat.minFac_prime hn1
      have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      rcases hmin_dvd with ⟨q, hnq⟩
      have hq_ge2 : 2 ≤ q := by
        have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
        have hmin_ge2 := hmin_p.two_le
        nlinarith
      have hdvd : mersenneNumber n.minFac ∣ mersenneNumber n := by
        unfold mersenneNumber
        have hZ : ((2 ^ n.minFac - 1 : ℕ) : ℤ) ∣ ((2 ^ n - 1 : ℕ) : ℤ) := by
          have h1a : 1 ≤ 2 ^ n.minFac := Nat.one_le_pow _ 2 (by decide)
          have h1b : 1 ≤ 2 ^ n := Nat.one_le_pow _ 2 (by decide)
          rw [Nat.cast_sub h1a, Nat.cast_sub h1b]
          push_cast
          conv_rhs => rw [hnq, pow_mul]
          exact sub_one_dvd_pow_sub_one _ q
        exact Int.ofNat_dvd.mp hZ
      have hgt1 : 1 < mersenneNumber n.minFac := by
        unfold mersenneNumber
        have : 2 ^ 2 ≤ 2 ^ n.minFac := Nat.pow_le_pow_right (by decide) hmin_p.two_le
        omega
      have hlt : mersenneNumber n.minFac < mersenneNumber n := by
        unfold mersenneNumber
        have hlt_exp : n.minFac < n := by
          have := hmin_p.two_le
          nlinarith
        have hpow : 2 ^ n.minFac < 2 ^ n := (Nat.pow_lt_pow_iff_right (by decide)).mpr hlt_exp
        have : 1 ≤ 2 ^ n.minFac := Nat.one_le_pow _ 2 (by decide)
        omega
      rcases h.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega

/-- For every odd `n ≥ 3`, if the Wagstaff number `W_n = (2^n + 1) / 3` is prime, then `n` is prime. -/
theorem odd_prime_of_wagstaffNumber_prime {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n)
    (h : Nat.Prime (wagstaffNumber n)) : Nat.Prime n := by
  by_contra hnot
  have hmin_p : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmin_odd : Odd n.minFac := by
    rcases hodd with ⟨k, hk⟩
    rcases hmin_dvd with ⟨q, hnq⟩
    by_cases hev : 2 ∣ n.minFac
    · exfalso; rcases hev with ⟨r, hr⟩; rw [hr, mul_assoc] at hnq; omega
    · exact Nat.not_even_iff_odd.mp fun he => hev (even_iff_two_dvd.mp he)
  have hmin_ge3 : 3 ≤ n.minFac := by
    have := hmin_p.two_le
    rcases hmin_odd with ⟨k, hk⟩
    omega
  rcases hmin_dvd with ⟨q, hnq⟩
  have hq_odd : Odd q := by
    by_cases hev : 2 ∣ q
    · exfalso; rcases hev with ⟨r, hr⟩; rcases hodd with ⟨k, hk⟩
      rw [hr, ← mul_assoc, mul_comm _ 2, mul_assoc] at hnq; omega
    · exact Nat.not_even_iff_odd.mp fun he => hev (even_iff_two_dvd.mp he)
  have hq_ge3 : 3 ≤ q := by
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
    rcases hq_odd with ⟨k, hk⟩
    by_cases hq1 : q = 1
    · exfalso; subst hq1; nlinarith
    · omega
  have hdvd_pow : (2 ^ n.minFac + 1) ∣ (2 ^ n + 1) := by
    conv_rhs => rw [hnq, pow_mul]
    exact add_one_dvd_pow_add_one_of_odd (2 ^ n.minFac) hq_odd
  have hdvd_W : wagstaffNumber n.minFac ∣ wagstaffNumber n := by
    rcases hdvd_pow with ⟨t, ht⟩
    have h1 := three_mul_wagstaffNumber_of_odd hmin_odd
    have h2 := three_mul_wagstaffNumber_of_odd hodd
    rw [← h1, ← h2] at ht
    refine ⟨t, ?_⟩
    linarith
  have hgt1 : 1 < wagstaffNumber n.minFac := by
    have h1 := three_mul_wagstaffNumber_of_odd hmin_odd
    have : 2 ^ 3 ≤ 2 ^ n.minFac := Nat.pow_le_pow_right (by decide) hmin_ge3
    omega
  have hlt : wagstaffNumber n.minFac < wagstaffNumber n := by
    have h1 := three_mul_wagstaffNumber_of_odd hmin_odd
    have h2 := three_mul_wagstaffNumber_of_odd hodd
    have hlt_exp : n.minFac < n := by nlinarith
    have hpow : 2 ^ n.minFac < 2 ^ n := (Nat.pow_lt_pow_iff_right (by decide)).mpr hlt_exp
    omega
  rcases h.eq_one_or_self_of_dvd _ hdvd_W with h1 | hself <;> omega

/-! ## Euler–Lagrange Dual Sophie Germain Theorems for `M_p` and `W_p` -/

/-- **Euler–Lagrange Sophie Germain Theorem for Mersenne Numbers**: for every odd prime `p`,
`(2p + 1) ∣ M_p = 2^p - 1` if and only if `2p + 1` is prime and `p % 4 = 3`. -/
theorem two_mul_add_one_dvd_mersenne_iff {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    (2 * p + 1) ∣ mersenneNumber p ↔ (Nat.Prime (2 * p + 1) ∧ p % 4 = 3) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  constructor
  · intro hdvd
    let q := (2 * p + 1).minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_2p1 : q ∣ (2 * p + 1) := Nat.minFac_dvd (2 * p + 1)
    have hq_dvd_Mp : q ∣ mersenneNumber p := dvd_trans hq_dvd_2p1 hdvd
    rcases mersenne_prime_index_divisor_laws hp hp_odd hq_prime hq_dvd_Mp with ⟨_, h2p_dvd, hmod8⟩
    have hq_ge : 2 * p + 1 ≤ q := by
      have : 2 * p ≤ q - 1 := Nat.le_of_dvd (by have := hq_prime.two_le; omega) h2p_dvd
      omega
    have hq_le : q ≤ 2 * p + 1 := Nat.minFac_le (by omega)
    have hq_eq : q = 2 * p + 1 := le_antisymm hq_le hq_ge
    rw [hq_eq] at hq_prime hmod8
    have hp_odd_nat : Odd p := hp.eq_two_or_odd'.resolve_left hp_odd
    rcases hp_odd_nat with ⟨k, rfl⟩
    refine ⟨hq_prime, ?_⟩
    omega
  · rintro ⟨hq_prime, hp_mod4⟩
    let q := 2 * p + 1
    have : Fact (Nat.Prime q) := ⟨hq_prime⟩
    have hq_ne2 : q ≠ 2 := by omega
    have hq_mod8 : q % 8 = 7 := by omega
    have hsq2 : IsSquare (2 : ZMod q) :=
      (ZMod.exists_sq_eq_two_iff hq_ne2).mpr (Or.inr hq_mod8)
    rcases hsq2 with ⟨u, hu⟩
    have hu_ne0 : u ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hu
      have h20 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hu)
      have := Nat.le_of_dvd (by decide) h20
      omega
    have hpow : (2 : ZMod q) ^ p = 1 := by
      have hq1 : 2 * p = q - 1 := by omega
      rw [hu, ← sq, ← pow_mul, hq1]
      exact ZMod.pow_card_sub_one_eq_one hu_ne0
    have h1le : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    rw [← ZMod.natCast_eq_zero_iff]
    unfold mersenneNumber
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_two, Nat.cast_one, hpow, sub_self]

/-- For every odd prime `p ≥ 5`, `3 ∤ W_p = (2^p + 1) / 3`. -/
theorem not_three_dvd_wagstaff_of_prime_gt_three {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ¬ (3 ∣ wagstaffNumber p) := by
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  intro h3
  rcases h3 with ⟨t, ht⟩
  have hmul := three_mul_wagstaffNumber_of_odd hp_odd
  rw [ht] at hmul
  have h9dvd : 9 ∣ (2 ^ p + 1) := ⟨t, by linarith⟩
  have hcycle : ∀ m : ℕ, 2 ^ (6 * m + 1) % 9 = 2 ∧
      2 ^ (6 * m + 3) % 9 = 8 ∧ 2 ^ (6 * m + 5) % 9 = 5 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
        rcases ih with ⟨h1, h3', h5'⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [show 6 * (m + 1) + 1 = (6 * m + 1) + 6 by ring, pow_add, Nat.mul_mod, h1]; decide
        · rw [show 6 * (m + 1) + 3 = (6 * m + 3) + 6 by ring, pow_add, Nat.mul_mod, h3']; decide
        · rw [show 6 * (m + 1) + 5 = (6 * m + 5) + 6 by ring, pow_add, Nat.mul_mod, h5']; decide
  rcases hp_odd with ⟨k, hk⟩
  have hrem0 : (2 ^ p + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9dvd
  rcases hcycle (k / 3) with ⟨hc1, hc3, hc5⟩
  have h3p : 3 ∣ p := by
    have hk_rem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk_rem with hr0 | hr1 | hr2
    · exfalso
      have heq : p = 6 * (k / 3) + 1 := by omega
      rw [heq, Nat.add_mod, hc1] at hrem0; norm_num at hrem0
    · exact ⟨2 * (k / 3) + 1, by omega⟩
    · exfalso
      have heq : p = 6 * (k / 3) + 5 := by omega
      rw [heq, Nat.add_mod, hc5] at hrem0; norm_num at hrem0
  rcases (Nat.dvd_prime hp).mp h3p with h1 | h3eq <;> omega

/-- **Dual Euler–Lagrange Sophie Germain Theorem for Wagstaff Numbers**: for every odd prime `p`,
`(2p + 1) ∣ W_p = (2^p + 1) / 3` if and only if `2p + 1` is prime and `p % 4 = 1`. -/
theorem two_mul_add_one_dvd_wagstaff_iff {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    (2 * p + 1) ∣ wagstaffNumber p ↔ (Nat.Prime (2 * p + 1) ∧ p % 4 = 1) := by
  by_cases hp3_eq : p = 3
  · subst hp3_eq
    decide
  · have hp_odd_nat : Odd p := hp.eq_two_or_odd'.resolve_left hp_odd
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      rcases hp_odd_nat with ⟨k, hk⟩; omega
    constructor
    · intro hdvd
      let q := (2 * p + 1).minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd_2p1 : q ∣ (2 * p + 1) := Nat.minFac_dvd (2 * p + 1)
      have hq_dvd_W : q ∣ wagstaffNumber p := dvd_trans hq_dvd_2p1 hdvd
      have hq_ne2 : q ≠ 2 := by
        intro hq2; rw [hq2] at hq_dvd_2p1; omega
      have hq_ne3 : q ≠ 3 := by
        intro hq3; rw [hq3] at hq_dvd_W
        exact not_three_dvd_wagstaff_of_prime_gt_three hp hp5 hq_dvd_W
      have hq5 : 5 ≤ q := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        rcases hq_prime.eq_two_or_odd'.resolve_left hq_ne2 with ⟨k, hk⟩
        change q = 2 * k + 1 at hk
        omega
      have : Fact (Nat.Prime q) := ⟨hq_prime⟩
      have hq_dvd_pow : q ∣ (2 ^ p + 1) := by
        rw [← three_mul_wagstaffNumber_of_odd hp_odd_nat]
        exact dvd_mul_of_dvd_right hq_dvd_W 3
      have hcast : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_pow
      have hpow_neg : (2 : ZMod q) ^ p = -1 := by
        push_cast at hcast
        exact eq_neg_of_add_eq_zero_left hcast
      have hpow_2p : (2 : ZMod q) ^ (2 * p) = 1 := by
        rw [Nat.mul_comm, pow_mul, hpow_neg]
        norm_num
      let d := orderOf (2 : ZMod q)
      have hd_dvd_2p : d ∣ 2 * p := orderOf_dvd_iff_pow_eq_one.mpr hpow_2p
      have hnot_d_p : ¬ (d ∣ p) := by
        intro hdp
        have h1 : (2 : ZMod q) ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hdp
        exact zmod_neg_one_ne_one (by omega) (hpow_neg.symm.trans h1)
      have hnot_d_2 : ¬ (d ∣ 2) := by
        intro hd2
        have h1 : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
        have h30 : (3 : ZMod q) = 0 := by
          calc
            (3 : ZMod q) = (2 : ZMod q) ^ 2 - 1 := by norm_num
            _ = 1 - 1 := by rw [h1]
            _ = 0 := sub_self 1
        have hq3_dvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast h30)
        have := Nat.le_of_dvd (by decide) hq3_dvd
        omega
      have hd_eq_2p : d = 2 * p := by
        by_cases h2d : 2 ∣ d
        · rcases h2d with ⟨c, hdc⟩
          have hc_dvd_p : c ∣ p := by
            rw [hdc] at hd_dvd_2p
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd_dvd_2p
          rcases hp.eq_one_or_self_of_dvd c hc_dvd_p with rfl | rfl
          · exfalso; apply hnot_d_2; rw [hdc, mul_one]
          · exact hdc
        · have hcop2d : Nat.Coprime d 2 :=
            (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2d |>.symm
          exfalso
          exact hnot_d_p (hcop2d.dvd_of_dvd_mul_left hd_dvd_2p)
      have h2ne0 : (2 : ZMod q) ≠ 0 := by
        intro h0
        have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
        have := Nat.le_of_dvd (by decide) this; omega
      have h2p_dvd : (2 * p) ∣ (q - 1) := by
        rw [← hd_eq_2p]
        exact ZMod.orderOf_dvd_card_sub_one h2ne0
      have hq_ge : 2 * p + 1 ≤ q := by
        have : 2 * p ≤ q - 1 := Nat.le_of_dvd (by omega) h2p_dvd
        omega
      have hq_eq : q = 2 * p + 1 := le_antisymm (Nat.minFac_le (by omega)) hq_ge
      have hnot_sq2 : ¬ IsSquare (2 : ZMod q) := by
        rintro ⟨u, hu⟩
        have hu_ne0 : u ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hu; exact h2ne0 hu
        have h2p_q1 : 2 * p = q - 1 := by omega
        have hu2p : (2 : ZMod q) ^ p = 1 := by
          rw [hu, ← sq, ← pow_mul, h2p_q1]
          exact ZMod.pow_card_sub_one_eq_one hu_ne0
        exact zmod_neg_one_ne_one (by omega) (hpow_neg.symm.trans hu2p)
      have hnot_mod8 : ¬ (q % 8 = 1 ∨ q % 8 = 7) :=
        fun h => hnot_sq2 ((ZMod.exists_sq_eq_two_iff hq_ne2).mpr h)
      rw [hq_eq] at hq_prime hnot_mod8
      rcases hp_odd_nat with ⟨k, rfl⟩
      refine ⟨hq_prime, ?_⟩
      omega
    · rintro ⟨hq_prime, hp_mod4⟩
      let q := 2 * p + 1
      have : Fact (Nat.Prime q) := ⟨hq_prime⟩
      have hq_ne2 : q ≠ 2 := by omega
      have hq_mod8 : q % 8 = 3 := by omega
      have hnot_sq2 : ¬ IsSquare (2 : ZMod q) := by
        intro hsq
        have h17 := (ZMod.exists_sq_eq_two_iff hq_ne2).mp hsq
        omega
      have h2ne0 : (2 : ZMod q) ≠ 0 := by
        intro h0
        have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
        have := Nat.le_of_dvd (by decide) this; omega
      have hpow_sq1 : ((2 : ZMod q) ^ p) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm p 2, show 2 * p = q - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one h2ne0
      have hpow_neg : (2 : ZMod q) ^ p = -1 := by
        rcases sq_eq_one_iff.mp hpow_sq1 with h1 | hm1
        · exfalso
          rcases hp_odd_nat with ⟨k, hk⟩
          apply hnot_sq2
          refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
          rw [← sq, ← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by ring, ← hk, pow_succ, h1,
            one_mul]
        · exact hm1
      have hq_dvd_pow : q ∣ (2 ^ p + 1) := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [hpow_neg, neg_add_cancel]
      rw [← three_mul_wagstaffNumber_of_odd hp_odd_nat] at hq_dvd_pow
      have hcop_q3 : Nat.Coprime q 3 := by
        refine hq_prime.coprime_iff_not_dvd.mpr fun hq3 => ?_
        have := Nat.le_of_dvd (by decide) hq3
        omega
      exact hcop_q3.dvd_of_dvd_mul_left hq_dvd_pow

/-- **Sophie Germain Mersenne–Wagstaff Mutual Exclusion Barrier**: for every Sophie Germain prime
`p > 5` (`Nat.Prime p ∧ Nat.Prime (2p + 1)`), `2p + 1` is a proper divisor of either `M_p`
(when `p % 4 = 3`) or `W_p` (when `p % 4 = 1`), so `M_p` and `W_p` can never both be prime. -/
theorem sophie_germain_mersenne_wagstaff_exclusion_barrier {p : ℕ}
    (hp : Nat.Prime p) (hsg : Nat.Prime (2 * p + 1)) (hp_gt : 5 < p) :
    ((2 * p + 1) ∣ mersenneNumber p ∧ ¬ Nat.Prime (mersenneNumber p)) ∨
      ((2 * p + 1) ∣ wagstaffNumber p ∧ ¬ Nat.Prime (wagstaffNumber p)) := by
  have hp_odd : p ≠ 2 := by omega
  have hp_odd_nat : Odd p := hp.eq_two_or_odd'.resolve_left hp_odd
  have hp7 : 7 ≤ p := by
    rcases hp_odd_nat with ⟨k, rfl⟩; omega
  have h2p_lt_W : ∀ m : ℕ, 7 ≤ m → 3 * (2 * m + 1) < 2 ^ m + 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        rw [pow_succ]
        omega
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp_odd_nat with ⟨k, rfl⟩; omega
  rcases hmod4 with h1 | h3
  · refine Or.inr ⟨(two_mul_add_one_dvd_wagstaff_iff hp hp_odd).mpr ⟨hsg, h1⟩, fun hWp => ?_⟩
    have hdvd := (two_mul_add_one_dvd_wagstaff_iff hp hp_odd).mpr ⟨hsg, h1⟩
    have hmul := three_mul_wagstaffNumber_of_odd hp_odd_nat
    have hlt_mul := h2p_lt_W p hp7
    have hlt : 2 * p + 1 < wagstaffNumber p := by omega
    rcases hWp.eq_one_or_self_of_dvd _ hdvd with hEq1 | hEqS <;> omega
  · refine Or.inl ⟨(two_mul_add_one_dvd_mersenne_iff hp hp_odd).mpr ⟨hsg, h3⟩, fun hMp => ?_⟩
    have hdvd := (two_mul_add_one_dvd_mersenne_iff hp hp_odd).mpr ⟨hsg, h3⟩
    have hmul := three_mul_wagstaffNumber_of_odd hp_odd_nat
    have hlt_mul := h2p_lt_W p hp7
    have hlt : 2 * p + 1 < mersenneNumber p := by
      unfold mersenneNumber
      omega
    rcases hMp.eq_one_or_self_of_dvd _ hdvd with hEq1 | hEqS <;> omega

/-! ## Pure-Kernel Pocklington Primality Engine (`powModFast`) -/

theorem prime_mem_of_dvd_list_prod {q : ℕ} (hq : Nat.Prime q) :
    ∀ {L : List ℕ}, q ∣ L.prod → ∃ r ∈ L, q ∣ r
  | [], hdvd => False.elim (hq.not_dvd_one hdvd)
  | x :: xs, hdvd => by
      rw [List.prod_cons] at hdvd
      rcases hq.dvd_mul.mp hdvd with hqx | hqxs
      · exact ⟨x, List.mem_cons_self, hqx⟩
      · rcases prime_mem_of_dvd_list_prod hq hqxs with ⟨r, hr, hqr⟩
        exact ⟨r, List.mem_cons_of_mem x hr, hqr⟩

/-- **Pocklington's Primality Theorem (Pure-Kernel `powModFast` Certificate)**: if `factors` is a
list of primes whose product `F = factors.prod` divides `n - 1` (`2 ≤ n`) and satisfies `n < F^2`,
and `g^{n-1} ≡ 1 (mod n)` while `gcd(g^{(n-1)/r} mod n + n - 1, n) = 1` for every `r ∈ factors`,
then `n` is prime. -/
theorem prime_of_pocklington_certificate {n g outer blk : ℕ} (factors : List ℕ)
    (hn2 : 2 ≤ n)
    (hall_prime : ∀ r ∈ factors, Nat.Prime r)
    (hF_dvd : factors.prod ∣ (n - 1))
    (hF_sq : n < factors.prod ^ 2)
    (he_lt : n - 1 < 16 ^ (outer * blk))
    (hfermat : powModFast outer blk g (n - 1) n = 1)
    (hcop : ∀ r ∈ factors, Nat.gcd (powModFast outer blk g ((n - 1) / r) n + n - 1) n = 1) :
    Nat.Prime n := by
  by_contra hnot
  let p := n.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
  have hp_sq_le : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  let φ : ZMod n →+* ZMod p := ZMod.castHom hp_dvd_n (ZMod p)
  have hgn : ((g : ℕ) : ZMod n) ^ (n - 1) = 1 :=
    zmod_pow_eq_one_of_powModFast he_lt hfermat
  have hgp : ((g : ℕ) : ZMod p) ^ (n - 1) = 1 := by
    have hmap := congrArg φ hgn
    simpa using hmap
  let d := orderOf ((g : ℕ) : ZMod p)
  have hd_dvd_n1 : d ∣ (n - 1) := orderOf_dvd_iff_pow_eq_one.mpr hgp
  have hg_ne0 : ((g : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hn1_pos : 0 < n - 1 := by omega
    rw [h0, zero_pow hn1_pos.ne'] at hgp
    exact zero_ne_one hgp
  have hd_dvd_p1 : d ∣ (p - 1) := ZMod.orderOf_dvd_card_sub_one hg_ne0
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_n1 (by omega)
  let F := factors.prod
  have hF_sq' : n < F ^ 2 := hF_sq
  have hF_pos : 0 < F := by
    by_contra h0; have : F = 0 := by omega
    rw [this] at hF_sq'; norm_num at hF_sq'
  have hF_dvd_d : F ∣ d := by
    by_contra hnot_Fd
    let G := Nat.gcd F d
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left d hF_pos
    have hFG_ne1 : F / G ≠ 1 := by
      intro hEq1
      have hG_dvd_F : G ∣ F := Nat.gcd_dvd_left F d
      have hFG : F = G := by
        have := Nat.div_mul_cancel hG_dvd_F
        rw [hEq1, one_mul] at this
        exact this.symm
      apply hnot_Fd
      rw [hFG]
      exact Nat.gcd_dvd_right F d
    let r := (F / G).minFac
    have hr_prime : Nat.Prime r := Nat.minFac_prime hFG_ne1
    have hr_dvd_FG : r ∣ (F / G) := Nat.minFac_dvd (F / G)
    have hr_dvd_F : r ∣ F := dvd_trans hr_dvd_FG (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left F d))
    rcases prime_mem_of_dvd_list_prod hr_prime hr_dvd_F with ⟨r', hr'_mem, hrr'⟩
    have hr_eq : r = r' :=
      ((Nat.dvd_prime (hall_prime r' hr'_mem)).mp hrr').resolve_left hr_prime.ne_one
    have hr_mem : r ∈ factors := hr_eq ▸ hr'_mem
    rcases hd_dvd_n1 with ⟨Q, hn1_dQ⟩
    have hFG_cop_dG : Nat.Coprime (F / G) (d / G) :=
      Nat.coprime_div_gcd_div_gcd hG_pos
    have hr_cop_dG : Nat.Coprime r (d / G) := hFG_cop_dG.coprime_dvd_left hr_dvd_FG
    have hFG_dvd_prod : (F / G) ∣ (d / G) * Q := by
      rcases hF_dvd with ⟨R, hn1_FR⟩
      have hG_F : G * (F / G) = F := Nat.mul_div_cancel' (Nat.gcd_dvd_left F d)
      have hG_d : G * (d / G) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right F d)
      have heq : G * ((F / G) * R) = G * ((d / G) * Q) := by
        calc
          G * ((F / G) * R) = (G * (F / G)) * R := by ring
          _ = F * R := by rw [hG_F]
          _ = n - 1 := hn1_FR.symm
          _ = d * Q := hn1_dQ
          _ = (G * (d / G)) * Q := by rw [hG_d]
          _ = G * ((d / G) * Q) := by ring
      have hmul_eq := Nat.eq_of_mul_eq_mul_left hG_pos heq
      exact ⟨R, hmul_eq.symm⟩
    have hr_dvd_Q : r ∣ Q := hr_cop_dG.dvd_of_dvd_mul_left (dvd_trans hr_dvd_FG hFG_dvd_prod)
    rcases hr_dvd_Q with ⟨Q', rfl⟩
    have hd_dvd_div : d ∣ ((n - 1) / r) := by
      have hdiv : (n - 1) / r = d * Q' := by
        rw [hn1_dQ, show d * (r * Q') = r * (d * Q') by ring]
        exact Nat.mul_div_right (d * Q') hr_prime.pos
      rw [hdiv]
      exact dvd_mul_right d Q'
    have hgp_r : ((g : ℕ) : ZMod p) ^ ((n - 1) / r) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hd_dvd_div
    let u := powModFast outer blk g ((n - 1) / r) n
    have hr_lt : (n - 1) / r < 16 ^ (outer * blk) :=
      lt_of_le_of_lt (Nat.div_le_self (n - 1) r) he_lt
    have hu_eq : u = g ^ ((n - 1) / r) % n := powModFast_eq hr_lt
    have hp_dvd_un1 : p ∣ (u + n - 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1le : 1 ≤ u + n := by omega
      rw [Nat.cast_sub h1le, Nat.cast_add, Nat.cast_one]
      have hpn0 : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hp_dvd_n
      have hun : ((u : ℕ) : ZMod n) = ((g : ℕ) : ZMod n) ^ ((n - 1) / r) := by
        rw [hu_eq, ZMod.natCast_mod, Nat.cast_pow]
      have hup : ((u : ℕ) : ZMod p) = ((g : ℕ) : ZMod p) ^ ((n - 1) / r) := by
        have hmap := congrArg φ hun
        simpa using hmap
      rw [hup, hpn0, add_zero, hgp_r, sub_self]
    have hp_dvd_gcd : p ∣ Nat.gcd (u + n - 1) n := Nat.dvd_gcd hp_dvd_un1 hp_dvd_n
    rw [hcop r hr_mem] at hp_dvd_gcd
    exact hp_prime.not_dvd_one hp_dvd_gcd
  have hF_le_p1 : F ≤ p - 1 := Nat.le_of_dvd (by have := hp_prime.two_le; omega) (dvd_trans hF_dvd_d hd_dvd_p1)
  have hF_lt_p : F < p := by have := hp_prime.two_le; omega
  nlinarith

/-! ## Pure-Kernel Primality & Compositeness Helpers for `M_p`, `W_p`, and `M_{M_p}` -/

/-- Fast pure-kernel Mersenne compositeness certificate via `powModFast`. -/
theorem not_prime_mersenneNumber_of_powModFast {outer blk n m d : ℕ}
    (hmn : m ≤ n) (hd1 : 1 < d) (hd_lt : d < 2 ^ m - 1) (hn_lt : n < 16 ^ (outer * blk))
    (hmod : powModFast outer blk 2 n d = 1) :
    d ∣ mersenneNumber n ∧ ¬ Nat.Prime (mersenneNumber n) := by
  have hrem := (powModFast_eq (base := 2) (m := d) hn_lt).symm.trans hmod
  have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hdvd : d ∣ mersenneNumber n := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold mersenneNumber
    rw [Nat.cast_sub h1le, ← ZMod.natCast_mod, hrem, Nat.cast_one, sub_self]
  have hd_lt_Mn : d < mersenneNumber n := by
    unfold mersenneNumber
    have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
    omega
  refine ⟨hdvd, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | hEq <;> omega

/-- Fast pure-kernel Wagstaff compositeness certificate via `powModFast`. -/
theorem not_prime_wagstaffNumber_of_powModFast {outer blk n m d : ℕ}
    (hodd : Odd n) (hmn : m ≤ n) (hd3 : 3 < d) (hnot3 : ¬ (3 ∣ d))
    (hd_lt : 3 * d < 2 ^ m + 1) (hn_lt : n < 16 ^ (outer * blk))
    (hmod : powModFast outer blk 2 n d + 1 = d) :
    d ∣ wagstaffNumber n ∧ ¬ Nat.Prime (wagstaffNumber n) := by
  have hrem := powModFast_eq (base := 2) (m := d) hn_lt
  have hdvd_pow : d ∣ (2 ^ n + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← hrem, show 1 % d = 1 from Nat.mod_eq_of_lt (by omega), hmod, Nat.mod_self]
  rw [← three_mul_wagstaffNumber_of_odd hodd] at hdvd_pow
  have hcop : Nat.Coprime d 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3).symm
  have hdvd_W : d ∣ wagstaffNumber n := hcop.dvd_of_dvd_mul_left hdvd_pow
  have hd_lt_W : d < wagstaffNumber n := by
    have hmul := three_mul_wagstaffNumber_of_odd hodd
    have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
    omega
  refine ⟨hdvd_W, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd_W with rfl | hEq <;> omega

/-! ## Certified Small Auxiliary Primes & All Nine Triple-Coincidence Exponents (OEIS A107360) -/

private theorem small_prime_le_two_five_seven {p : ℕ}
    (hp : p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 41, 43, 61, 73, 89, 127, 151, 257] : List ℕ)) :
    Nat.Prime p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact fermatNumber_three_prime

private theorem prime_three_three_one : Nat.Prime 331 :=
  prime_of_pocklington_certificate (g := 3) (outer := 1) (blk := 10) [2, 3, 5, 11]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

private theorem prime_three_three_seven : Nat.Prime 337 :=
  prime_of_pocklington_certificate (g := 10) (outer := 1) (blk := 10) [2, 2, 2, 2, 3, 7]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

private theorem prime_six_eight_three : Nat.Prime 683 :=
  prime_of_pocklington_certificate (g := 5) (outer := 1) (blk := 10) [2, 11, 31]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

private theorem prime_thousand_three_two_one : Nat.Prime 1321 :=
  prime_of_pocklington_certificate (g := 13) (outer := 1) (blk := 11) [2, 2, 2, 3, 5, 11]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

private theorem prime_five_four_one_nine : Nat.Prime 5419 :=
  prime_of_pocklington_certificate (g := 3) (outer := 1) (blk := 13) [2, 3, 3, 7, 43]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

private theorem prime_nine_two_seven_three_seven : Nat.Prime 92737 :=
  prime_of_pocklington_certificate (g := 5) (outer := 2) (blk := 9) [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

theorem wagstaffNumber_three_prime : Nat.Prime (wagstaffNumber 3) := by decide
theorem wagstaffNumber_five_prime : Nat.Prime (wagstaffNumber 5) := by decide
theorem wagstaffNumber_seven_prime : Nat.Prime (wagstaffNumber 7) := by decide
theorem wagstaffNumber_eleven_prime : Nat.Prime (wagstaffNumber 11) := prime_six_eight_three

theorem wagstaffNumber_thirteen_prime : Nat.Prime (wagstaffNumber 13) :=
  prime_of_pocklington_certificate (g := 3) (outer := 1) (blk := 12) [2, 3, 5, 7, 13]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

theorem wagstaffNumber_seventeen_prime : Nat.Prime (wagstaffNumber 17) :=
  prime_of_pocklington_certificate (g := 6) (outer := 1) (blk := 16) [2, 5, 17, 257]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

theorem wagstaffNumber_nineteen_prime : Nat.Prime (wagstaffNumber 19) :=
  prime_of_pocklington_certificate (g := 17) (outer := 2) (blk := 9) [2, 3, 3, 7, 19, 73]
    (by decide)
    (fun r hr => small_prime_le_two_five_seven (by simp only [List.mem_cons, List.not_mem_nil] at hr ⊢; tauto))
    (by decide) (by decide) (by decide) (by rfl) (by decide)

theorem wagstaffNumber_twenty_three_prime : Nat.Prime (wagstaffNumber 23) :=
  prime_of_pocklington_certificate (g := 5) (outer := 2) (blk := 11) [2, 23, 89, 683]
    (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact small_prime_le_two_five_seven (by simp)
      · exact prime_six_eight_three)
    (by decide) (by decide) (by decide) (by rfl) (by decide)

theorem wagstaffNumber_thirty_one_prime : Nat.Prime (wagstaffNumber 31) :=
  prime_of_pocklington_certificate (g := 5) (outer := 2) (blk := 15) [2, 3, 7, 11, 31, 151, 331]
    (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact small_prime_le_two_five_seven (by simp)
      · exact prime_three_three_one)
    (by decide) (by decide) (by decide) (by rfl) (by decide)

theorem wagstaffNumber_sixty_one_prime : Nat.Prime (wagstaffNumber 61) :=
  prime_of_pocklington_certificate (g := 3) (outer := 4) (blk := 16)
    [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact small_prime_le_two_five_seven (by simp)
      · exact prime_three_three_one
      · exact prime_thousand_three_two_one)
    (by decide) (by decide) (by decide) (by rfl)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rfl)

private theorem gcd_eq_one_of_mul_eq_mul_add_one {u n a b : ℕ}
    (h : a * u = b * n + 1) : Nat.gcd u n = 1 := by
  have hd : Nat.gcd u n ∣ 1 := by
    have h1 : Nat.gcd u n ∣ a * u := dvd_mul_of_dvd_right (Nat.gcd_dvd_left u n) a
    have h2 : Nat.gcd u n ∣ b * n := dvd_mul_of_dvd_right (Nat.gcd_dvd_right u n) b
    rw [h] at h1
    exact (Nat.dvd_add_right h2).mp h1
  exact Nat.eq_one_of_dvd_one hd

/-- Pure-kernel primality certificate for the `38`-digit Wagstaff prime
`W_{127} = (2^{127} + 1) / 3 = 56713727820156410577229101238628035243`. -/
theorem wagstaffNumber_hundred_twenty_seven_prime : Nat.Prime (wagstaffNumber 127) :=
  prime_of_pocklington_certificate (g := 3) (outer := 2) (blk := 16)
    [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737]
    (by norm_num [wagstaffNumber])
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact small_prime_le_two_five_seven (by simp)
      · exact small_prime_le_two_five_seven (by simp)
      · exact prime_three_three_seven
      · exact prime_five_four_one_nine
      · exact prime_nine_two_seven_three_seven)
    ⟨50126672628692353, rfl⟩
    (by norm_num [wagstaffNumber, List.prod_cons, List.prod_nil])
    (by norm_num [wagstaffNumber])
    (by rfl)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 28356863910078205288614550619314017621)
          (b := 56713727820156410577229101238628035241) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 33176205805868221678522088532458462198)
          (b := 41306701455902918850820838684755723445) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 33176205805868221678522088532458462198)
          (b := 41306701455902918850820838684755723445) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 38132554067385714925694715643566777221)
          (b := 53202451726802793186317542048167599877) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 38132554067385714925694715643566777221)
          (b := 53202451726802793186317542048167599877) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 49329670623637225091239561504630707690)
          (b := 68192938012356717950290982463035037953) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 33471944569262193939245070824918574569)
          (b := 62085235330296490971357192569978357823) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 25553807235266073822608900278670817639)
          (b := 50047133922543822465925882540999198130) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 25058264882415149150447266627429004819)
          (b := 25058264882415149150447266627429005271) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 8937690005731366792597870573874002766)
          (b := 11500585158170721204424667017885752765) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 31354239112930402288946199012619578918)
          (b := 57639959481855176756630538249431124023) rfl
      · exact gcd_eq_one_of_mul_eq_mul_add_one
          (a := 4716412399517861578269835877974414216)
          (b := 6837031417541989801672225467043269421) rfl)

theorem mersenneNumber_prime_of_known_small {p : ℕ}
    (hp : p ∈ ([2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521] : List ℕ)) :
    Nat.Prime (mersenneNumber p) := by
  rw [← mersenne_eq_mersenneNumber]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact lucas_lehmer_sufficiency 3 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 5 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 7 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 13 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 17 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 19 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 31 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 61 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 89 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 107 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 127 (by decide) (by norm_num)
  · exact lucas_lehmer_sufficiency 521 (by decide) (by norm_num)

/-! ## The 1989 Bateman–Selfridge–Wagstaff New Mersenne Conjecture -/

/-- Exponent shape condition (a) of Bateman–Selfridge–Wagstaff (1989):
`p = 2^k ± 1` or `p = 4^k ± 3` for some positive integer `k ≥ 1`. -/
def IsNewMersenneExponentShape (p : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (p = 2 ^ k + 1 ∨ p + 1 = 2 ^ k ∨ p = 4 ^ k + 3 ∨ p + 3 = 4 ^ k)

/-- The **Bateman–Selfridge–Wagstaff New Mersenne Conjecture** at an odd integer `p`: if any two of
(a) `IsNewMersenneExponentShape p`, (b) `Nat.Prime (mersenneNumber p)`, and
(c) `Nat.Prime (wagstaffNumber p)` hold, then so does the third. -/
def NewMersenneConjectureAt (p : ℕ) : Prop :=
  (IsNewMersenneExponentShape p ∧ Nat.Prime (mersenneNumber p) → Nat.Prime (wagstaffNumber p)) ∧
  (IsNewMersenneExponentShape p ∧ Nat.Prime (wagstaffNumber p) → Nat.Prime (mersenneNumber p)) ∧
  (Nat.Prime (mersenneNumber p) ∧ Nat.Prime (wagstaffNumber p) → IsNewMersenneExponentShape p)

theorem not_isNewMersenneExponentShape_of_bounded {p : ℕ} (hp_le : p ≤ 127)
    (hno : ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      p ≠ 2 ^ k + 1 ∧ p + 1 ≠ 2 ^ k ∧ p ≠ 4 ^ k + 3 ∧ p + 3 ≠ 4 ^ k) :
    ¬ IsNewMersenneExponentShape p := by
  rintro ⟨k, hk1, hshape⟩
  by_cases hk7 : k ≤ 7
  · rcases hno k hk1 hk7 with ⟨h1, h2, h3, h4⟩
    rcases hshape with h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  · have hk8 : 8 ≤ k := by omega
    have h2pow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk8
    have h4pow : 4 ^ 8 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk8
    rcases hshape with h | h | h | h <;> omega

/-- **All Nine Known Triple-Coincidence Exponents (OEIS A107360; Wagstaff *JIS* 2025, §2)**:
every `p ∈ {3, 5, 7, 13, 17, 19, 31, 61, 127}` simultaneously satisfies all three conditions of
the New Mersenne Conjecture. -/
theorem newMersenne_all_nine_triple_exponents_certified {p : ℕ}
    (hp : p ∈ ([3, 5, 7, 13, 17, 19, 31, 61, 127] : List ℕ)) :
    IsNewMersenneExponentShape p ∧ Nat.Prime (mersenneNumber p) ∧ Nat.Prime (wagstaffNumber p) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide, Or.inl rfl⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_three_prime⟩
  · exact ⟨⟨2, by decide, Or.inl rfl⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_five_prime⟩
  · exact ⟨⟨1, by decide, Or.inr (Or.inr (Or.inl rfl))⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_seven_prime⟩
  · exact ⟨⟨2, by decide, Or.inr (Or.inr (Or.inr rfl))⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_thirteen_prime⟩
  · exact ⟨⟨4, by decide, Or.inl rfl⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_seventeen_prime⟩
  · exact ⟨⟨2, by decide, Or.inr (Or.inr (Or.inl rfl))⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_nineteen_prime⟩
  · exact ⟨⟨5, by decide, Or.inr (Or.inl rfl)⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_thirty_one_prime⟩
  · exact ⟨⟨3, by decide, Or.inr (Or.inr (Or.inr rfl))⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_sixty_one_prime⟩
  · exact ⟨⟨7, by decide, Or.inr (Or.inl rfl)⟩, mersenneNumber_prime_of_known_small (by simp), wagstaffNumber_hundred_twenty_seven_prime⟩

private theorem nmc_of_all_three {p : ℕ}
    (h : IsNewMersenneExponentShape p ∧ Nat.Prime (mersenneNumber p) ∧ Nat.Prime (wagstaffNumber p)) :
    NewMersenneConjectureAt p :=
  ⟨fun _ => h.2.2, fun _ => h.2.1, fun _ => h.1⟩

private theorem nmc_of_not_mersenne_not_wagstaff {p : ℕ}
    (hM : ¬ Nat.Prime (mersenneNumber p)) (hW : ¬ Nat.Prime (wagstaffNumber p)) :
    NewMersenneConjectureAt p :=
  ⟨fun h => False.elim (hM h.2), fun h => False.elim (hW h.2), fun h => False.elim (hM h.1)⟩

private theorem nmc_of_not_shape_not_mersenne {p : ℕ}
    (hS : ¬ IsNewMersenneExponentShape p) (hM : ¬ Nat.Prime (mersenneNumber p)) :
    NewMersenneConjectureAt p :=
  ⟨fun h => False.elim (hS h.1), fun h => False.elim (hS h.1), fun h => False.elim (hM h.1)⟩

private theorem nmc_of_not_shape_not_wagstaff {p : ℕ}
    (hS : ¬ IsNewMersenneExponentShape p) (hW : ¬ Nat.Prime (wagstaffNumber p)) :
    NewMersenneConjectureAt p :=
  ⟨fun h => False.elim (hS h.1), fun h => False.elim (hS h.1), fun h => False.elim (hW h.2)⟩

/-- **Complete Pure-Kernel Verification of the Bateman–Selfridge–Wagstaff New Mersenne Conjecture
Across Mersenne's Classical Range (`3 ≤ p ≤ 127` odd)**: for every odd integer `3 ≤ p ≤ 127`
(including Mersenne's `p = 67` false positive and the non-shape Mersenne primes `p = 89, 107`),
`NewMersenneConjectureAt p` holds unconditionally. -/
theorem newMersenneConjecture_holds_up_to_hundred_twenty_seven {p : ℕ}
    (hp3 : 3 ≤ p) (hp_le : p ≤ 127) (hodd : Odd p) :
    NewMersenneConjectureAt p := by
  by_cases hnine : p ∈ ([3, 5, 7, 13, 17, 19, 31, 61, 127] : List ℕ)
  · exact nmc_of_all_three (newMersenne_all_nine_triple_exponents_certified hnine)
  · by_cases hp_prime : Nat.Prime p
    · have hcases : p = 11 ∨ p = 23 ∨ p = 29 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨
          p = 59 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨
          p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 := by
        rcases hodd with ⟨k, rfl⟩
        have hk : 1 ≤ k ∧ k ≤ 63 := by omega
        rcases hk with ⟨hk1, hk63⟩
        interval_cases k <;>
          first
          | (exfalso; apply hnine; decide)
          | (exfalso; revert hp_prime; decide)
          | omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 5) (m := 5) (d := 23) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 5) (m := 6) (d := 47) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 5) (m := 8) (d := 233) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 8) (d := 223) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 14) (d := 13367) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 9) (d := 431) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 12) (d := 2351) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 13) (d := 6361) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 18) (d := 179951) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_mersenne_not_wagstaff
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 28) (d := 193707721) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
          (not_prime_wagstaffNumber_of_powModFast (outer := 1) (blk := 7) (m := 25) (d := 7327657) ⟨33, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 18) (d := 228479) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 9) (d := 439) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 12) (d := 2687) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 8) (d := 167) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_wagstaff
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_wagstaffNumber_of_powModFast (outer := 1) (blk := 7) (m := 10) (d := 179) ⟨44, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 14) (d := 11447) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 43) (d := 7432339208719) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 32) (d := 2550183799) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_wagstaff
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_wagstaffNumber_of_powModFast (outer := 1) (blk := 7) (m := 12) (d := 643) ⟨53, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 30) (d := 745988807) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
      · exact nmc_of_not_shape_not_mersenne
          (not_isNewMersenneExponentShape_of_bounded (by decide) (by decide))
          (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 7) (m := 12) (d := 3391) (by decide) (by decide) (by decide) (by decide) (by rfl)).2
    · exact nmc_of_not_mersenne_not_wagstaff
        (fun hM => hp_prime (prime_of_mersenneNumber_prime hM))
        (fun hW => hp_prime (odd_prime_of_wagstaffNumber_prime hp3 hodd hW))

/-! ## Complete Double-Mersenne Frontier Below `M_{M_{61}}` & Catalan–Mersenne Primes -/

/-- All five known Catalan–Mersenne terms `c_0 = 2, c_1 = 3, c_2 = 7, c_3 = 127, c_4 = 2^{127} - 1`
are certified prime in pure kernel. -/
theorem catalanMersenne_prime_up_to_four {k : ℕ} (hk : k ≤ 4) :
    Nat.Prime (catalanMersenne k) := by
  interval_cases k
  · decide
  · decide
  · decide
  · have hc3 : catalanMersenne 3 = mersenneNumber 7 := by rfl
    rw [hc3]
    exact mersenneNumber_prime_of_known_small (by simp)
  · have hc4 : catalanMersenne 4 = mersenneNumber 127 := by rfl
    rw [hc4]
    exact mersenneNumber_prime_of_known_small (by simp)

/-- Pure-kernel compositeness certificates for `M_{M_{13}}`, `M_{M_{17}}`, `M_{M_{19}}`, and the
`646,456,993`-digit triple-Mersenne number `M_{M_{31}} = 2^{2147483647} - 1`. -/
theorem composite_doubleMersenne_thirteen_seventeen_nineteen_thirty_one :
    (338193759479 ∣ doubleMersenneNumber 13 ∧ ¬ Nat.Prime (doubleMersenneNumber 13)) ∧
    (231733529 ∣ doubleMersenneNumber 17 ∧ ¬ Nat.Prime (doubleMersenneNumber 17)) ∧
    (62914441 ∣ doubleMersenneNumber 19 ∧ ¬ Nat.Prime (doubleMersenneNumber 19)) ∧
    (295257526626031 ∣ doubleMersenneNumber 31 ∧ ¬ Nat.Prime (doubleMersenneNumber 31)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 14) (n := mersenneNumber 13)
      (m := 39) (d := 338193759479) (by decide) (by decide) (by decide) (by decide) (by rfl)
  · exact not_prime_mersenneNumber_of_powModFast (outer := 2) (blk := 9) (n := mersenneNumber 17)
      (m := 28) (d := 231733529) (by decide) (by decide) (by decide) (by decide) (by rfl)
  · exact not_prime_mersenneNumber_of_powModFast (outer := 2) (blk := 10) (n := mersenneNumber 19)
      (m := 26) (d := 62914441) (by decide) (by decide) (by decide) (by decide) (by rfl)
  · exact not_prime_mersenneNumber_of_powModFast (outer := 2) (blk := 16) (n := mersenneNumber 31)
      (m := 49) (d := 295257526626031) (by decide) (by decide) (by decide) (by decide) (by rfl)

/-- **Complete Pure-Kernel Double-Mersenne Classification Below the Open Frontier `M_{M_{61}}`**:
for every `n < 61`, `M_{M_n} = 2^{2^n - 1} - 1` is prime if and only if `n ∈ {2, 3, 5, 7}`,
while `M_{61}` is prime so `M_{M_{61}}` is the exact smallest open Double-Mersenne number. -/
theorem doubleMersenne_prime_iff_below_sixty_one {n : ℕ} (hn : n < 61) :
    Nat.Prime (doubleMersenneNumber n) ↔ (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7) := by
  constructor
  · intro hMM
    have hM : Nat.Prime (mersenneNumber n) := prime_of_mersenneNumber_prime hMM
    have hn_p : Nat.Prime n := prime_of_mersenneNumber_prime hM
    have hcases : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨
        n = 23 ∨ n = 29 ∨ n = 31 ∨ n = 37 ∨ n = 41 ∨ n = 43 ∨ n = 47 ∨ n = 53 ∨ n = 59 := by
      interval_cases n <;>
        first
        | (exfalso; revert hn_p; decide)
        | omega
    rcases composite_doubleMersenne_thirteen_seventeen_nineteen_thirty_one with ⟨h13, h17, h19, h31⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 5) (m := 5) (d := 23) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
    · exact False.elim (h13.2 hMM)
    · exact False.elim (h17.2 hMM)
    · exact False.elim (h19.2 hMM)
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 5) (m := 6) (d := 47) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 5) (m := 8) (d := 233) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
    · exact False.elim (h31.2 hMM)
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 8) (d := 223) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 14) (d := 13367) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 9) (d := 431) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 12) (d := 2351) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 13) (d := 6361) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
    · exfalso; exact (not_prime_mersenneNumber_of_powModFast (outer := 1) (blk := 6) (m := 18) (d := 179951) (by decide) (by decide) (by decide) (by decide) (by rfl)).2 hM
  · rintro (rfl | rfl | rfl | rfl)
    · exact mersenneNumber_prime_of_known_small (show 3 ∈ _ by simp)
    · exact mersenneNumber_prime_of_known_small (show 7 ∈ _ by simp)
    · exact mersenneNumber_prime_of_known_small (show 31 ∈ _ by simp)
    · have h7 : doubleMersenneNumber 7 = mersenneNumber 127 := by rfl
      rw [h7]
      exact mersenneNumber_prime_of_known_small (by simp)

/-! ## Chen's 2025 Mersenne Conjecture & Wagstaff's Double-Mersenne Incompatibility (*JIS* 2025) -/

/-- **Chen's 2025 Mersenne Conjecture** at exponent `p` (Wagstaff, *J. Integer Seq.* 28 (2025),
Article 25.7.2, Conjecture 2): if `M_p` is prime, then `M_p` is the smallest Mersenne prime
congruent to `1` modulo `p` (no `q < p` has `M_q` prime and `M_q % p = 1`). -/
def ChenMersenneConjectureAt (p : ℕ) : Prop :=
  Nat.Prime (mersenneNumber p) →
    ¬ ∃ q : ℕ, q < p ∧ Nat.Prime (mersenneNumber q) ∧ mersenneNumber q % p = 1

/-- Fermat's Little Theorem baseline for Chen's Conjecture: every odd prime `p` satisfies
`M_p % p = 1`. -/
theorem mersenneNumber_mod_prime_eq_one {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    mersenneNumber p % p = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by decide) this; omega
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hpow : (2 : ZMod p) ^ p = 2 := by
    have hpeq : (p - 1) + 1 = p := by omega
    calc
      (2 : ZMod p) ^ p = (2 : ZMod p) ^ ((p - 1) + 1) := by congr 1; exact hpeq.symm
      _ = (2 : ZMod p) ^ (p - 1) * 2 := pow_succ (2 : ZMod p) (p - 1)
      _ = 1 * 2 := by rw [hflt]
      _ = 2 := one_mul 2
  have hcast : ((mersenneNumber p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    unfold mersenneNumber
    rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), Nat.cast_pow, Nat.cast_two, hpow]
    norm_num
  have hlt1 : mersenneNumber p % p < p := Nat.mod_lt _ hp.pos
  have hlt2 : 1 < p := by omega
  have hcast_mod : ((mersenneNumber p % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rwa [ZMod.natCast_mod]
  exact (ZMod.val_natCast_of_lt hlt1).symm.trans
    ((congrArg ZMod.val hcast_mod).trans (ZMod.val_natCast_of_lt hlt2))

/-- **Wagstaff's Exact Order Reduction for Chen's Conjecture (*JIS* 28 (2025), §3)**:
for every odd prime `p` and `q ≥ 1`, `M_q % p = 1` if and only if `orderOf (2 : ZMod p) ∣ (q - 1)`. -/
theorem mersenne_mod_eq_one_iff_orderOf_dvd_pred {p q : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hq1 : 1 ≤ q) :
    mersenneNumber q % p = 1 ↔ orderOf (2 : ZMod p) ∣ (q - 1) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by decide) this; omega
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1le2q : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
  constructor
  · intro hmod
    have hcast : ((mersenneNumber q : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hmod, Nat.cast_one]
    unfold mersenneNumber at hcast
    rw [Nat.cast_sub h1le2q, Nat.cast_pow, Nat.cast_two, Nat.cast_one] at hcast
    have h2q : (2 : ZMod p) ^ q = 2 := by
      calc
        (2 : ZMod p) ^ q = ((2 : ZMod p) ^ q - 1) + 1 := by ring
        _ = 1 + 1 := by rw [hcast]
        _ = 2 := by norm_num
    have hmul : (2 : ZMod p) ^ (q - 1) * 2 = 1 * 2 := by
      rw [← pow_succ, show q - 1 + 1 = q by omega, h2q, one_mul]
    exact mul_right_cancel₀ h2ne0 hmul
  · intro hpow
    have h2q : (2 : ZMod p) ^ q = 2 := by
      have hqeq : (q - 1) + 1 = q := by omega
      calc
        (2 : ZMod p) ^ q = (2 : ZMod p) ^ ((q - 1) + 1) := by rw [hqeq]
        _ = (2 : ZMod p) ^ (q - 1) * 2 := pow_succ (2 : ZMod p) (q - 1)
        _ = 1 * 2 := by rw [hpow]
        _ = 2 := one_mul 2
    have hcast : ((mersenneNumber q % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod]
      unfold mersenneNumber
      rw [Nat.cast_sub h1le2q, Nat.cast_pow, Nat.cast_two, h2q]
      norm_num
    have hlt1 : mersenneNumber q % p < p := Nat.mod_lt _ hp.pos
    have hlt2 : 1 < p := by omega
    exact (ZMod.val_natCast_of_lt hlt1).symm.trans
      ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt hlt2))

/-- Unconditional congruence `M_q % M_r = 1` whenever `2 ≤ r`, `1 ≤ q`, and `r ∣ (q - 1)`. -/
theorem mersenne_mod_mersenne_eq_one_of_dvd_pred {r q : ℕ}
    (hr2 : 2 ≤ r) (hq1 : 1 ≤ q) (hdvd : r ∣ (q - 1)) :
    mersenneNumber q % mersenneNumber r = 1 := by
  rcases hdvd with ⟨k, hqk⟩
  have hq_eq : q = r * k + 1 := by omega
  have hMr_ge3 : 3 ≤ mersenneNumber r := by
    unfold mersenneNumber
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    omega
  have hdvd_diff : mersenneNumber r ∣ (mersenneNumber q - 1) := by
    unfold mersenneNumber
    have hZ : ((2 ^ r - 1 : ℕ) : ℤ) ∣ (((2 ^ q - 1) - 1 : ℕ) : ℤ) := by
      have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      have h2q : 2 ≤ 2 ^ q := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hq1
        simpa using this
      have h1_sub : 1 ≤ 2 ^ q - 1 := by omega
      rw [Nat.cast_sub h1r, Nat.cast_sub h1_sub, Nat.cast_sub (by omega : 1 ≤ 2 ^ q)]
      push_cast
      have hfactor : ((2 : ℤ) ^ q - 1) - 1 = 2 * (((2 : ℤ) ^ r) ^ k - 1) := by
        rw [hq_eq, pow_succ, pow_mul]
        ring
      rw [hfactor]
      exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one _ k) 2
    exact Int.ofNat_dvd.mp hZ
  rcases hdvd_diff with ⟨t, ht⟩
  have hMq_ge1 : 1 ≤ mersenneNumber q := by
    unfold mersenneNumber
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hq1
    omega
  have hMq_eq : mersenneNumber q = mersenneNumber r * t + 1 := by omega
  rw [hMq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- **Wagstaff's Double-Mersenne Incompatibility Theorem (*J. Integer Seq.* 28 (2025), §3)**:
if `2 ≤ r`, `1 ≤ q < M_r`, `r ∣ (q - 1)`, and `M_q` is prime, then `ChenMersenneConjectureAt M_r`
forces `¬ Nat.Prime M_{M_r}` (`¬ Nat.Prime (doubleMersenneNumber r)`). -/
theorem doubleMersenne_chen_incompatibility {r q : ℕ}
    (hr2 : 2 ≤ r) (hq1 : 1 ≤ q) (hq_lt : q < mersenneNumber r)
    (hdvd : r ∣ (q - 1)) (hMq : Nat.Prime (mersenneNumber q))
    (hchen : ChenMersenneConjectureAt (mersenneNumber r)) :
    ¬ Nat.Prime (doubleMersenneNumber r) := by
  intro hMMr
  exact hchen hMMr ⟨q, hq_lt, hMq, mersenne_mod_mersenne_eq_one_of_dvd_pred hr2 hq1 hdvd⟩

/-- **Concrete Double-Mersenne Obstruction Certificates for Chen's 2025 Conjecture**:
1. Unconditional `(13, 521)` certificate: `M_{13}` and `M_{521}` are both certified prime,
   `521 < M_{13}`, and `M_{521} % M_{13} = 1`, so `ChenMersenneConjectureAt M_{13}` independently
   forces `¬ Nat.Prime M_{M_{13}}`.
2. Open double-Mersenne frontier `(89, 19937)` and `(107, 86243)` certificates (Wagstaff *JIS* 2025):
   `M_{89}` and `M_{107}` are certified prime, `M_{19937} % M_{89} = 1` (`19937 < M_{89}`), and
   `M_{86243} % M_{107} = 1` (`86243 < M_{107}`), so `ChenMersenneConjectureAt` at `M_{89}` / `M_{107}`
   is incompatible with primality of `M_{M_{89}}` / `M_{M_{107}}` given primality of `M_{19937}` /
   `M_{86243}`. -/
theorem wagstaff_doubleMersenne_chen_frontier_barriers :
    (Nat.Prime (mersenneNumber 13) ∧ Nat.Prime (mersenneNumber 521) ∧
      mersenneNumber 521 % mersenneNumber 13 = 1 ∧
      (ChenMersenneConjectureAt (mersenneNumber 13) → ¬ Nat.Prime (doubleMersenneNumber 13))) ∧
    (Nat.Prime (mersenneNumber 89) ∧ 19937 < mersenneNumber 89 ∧
      mersenneNumber 19937 % mersenneNumber 89 = 1 ∧
      (Nat.Prime (mersenneNumber 19937) → ChenMersenneConjectureAt (mersenneNumber 89) →
        ¬ Nat.Prime (doubleMersenneNumber 89))) ∧
    (Nat.Prime (mersenneNumber 107) ∧ 86243 < mersenneNumber 107 ∧
      mersenneNumber 86243 % mersenneNumber 107 = 1 ∧
      (Nat.Prime (mersenneNumber 86243) → ChenMersenneConjectureAt (mersenneNumber 107) →
        ¬ Nat.Prime (doubleMersenneNumber 107))) := by
  have h13 : Nat.Prime (mersenneNumber 13) := mersenneNumber_prime_of_known_small (by simp)
  have h521 : Nat.Prime (mersenneNumber 521) := mersenneNumber_prime_of_known_small (by simp)
  have h89 : Nat.Prime (mersenneNumber 89) := mersenneNumber_prime_of_known_small (by simp)
  have h107 : Nat.Prime (mersenneNumber 107) := mersenneNumber_prime_of_known_small (by simp)
  have hlt89 : 19937 < mersenneNumber 89 := by
    unfold mersenneNumber
    have : 2 ^ 15 ≤ 2 ^ 89 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hlt107 : 86243 < mersenneNumber 107 := by
    unfold mersenneNumber
    have : 2 ^ 17 ≤ 2 ^ 107 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  refine ⟨⟨h13, h521, mersenne_mod_mersenne_eq_one_of_dvd_pred (by decide) (by decide) (by decide),
      doubleMersenne_chen_incompatibility (by decide) (by decide) (by decide) (by decide) h521⟩,
    ⟨h89, hlt89, mersenne_mod_mersenne_eq_one_of_dvd_pred (by decide) (by decide) (by decide),
      fun hM19937 => doubleMersenne_chen_incompatibility (by decide) (by decide) hlt89 (by decide) hM19937⟩,
    ⟨h107, hlt107, mersenne_mod_mersenne_eq_one_of_dvd_pred (by decide) (by decide) (by decide),
      fun hM86243 => doubleMersenne_chen_incompatibility (by decide) (by decide) hlt107 (by decide) hM86243⟩⟩

end TruthMines.MersenneAndFermatPrimes
