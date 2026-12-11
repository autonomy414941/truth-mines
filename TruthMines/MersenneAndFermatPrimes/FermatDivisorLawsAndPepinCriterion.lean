import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Fermat Divisor Laws, Klaška's Goldbach Tower Trichotomy, and Pépin's Exact Primality Criterion

Develops foundational structural reductions, divisor congruences, tower GCD trichotomies, and
pure-kernel compositeness certificates for the **Fermat numbers** `F_n = 2^{2^n} + 1` and
**generalized Fermat towers** `F_n(a, b) = a^{b^n} + 1`:

1. **Power-of-Two Exponent Reduction & Fermat–Mersenne Product Duality**:
   - `power_plus_one_prime_implies_no_odd_factor` and `power_plus_one_prime_exists_fermat`:
     every prime of the form `2^m + 1` with `1 ≤ m` has `m = 2^n`, i.e., is a Fermat prime.
   - `prod_fermatNumber_eq_sub_two`: exact telescoping product `∏_{k < n} F_k = F_n - 2 = 2^{2^n} - 1`.
2. **Klaška's Goldbach Tower GCD Trichotomy (*INTEGERS* 26 (2026), #A77, Proposition 1 & Theorem 7)**:
   - Generalizes Goldbach's 1730 coprimality theorem (`fermatNumber_pairwise_coprime`) to all
     generalized Fermat towers `F_n(a, b) = a^{b^n} + 1` (`a, b ≥ 2`, `n < m`):
     * `Even a ∧ Even b ⟹ Coprime (F_m(a, b)) (F_n(a, b))`,
     * `Odd a ∧ Even b ⟹ gcd (F_m(a, b)) (F_n(a, b)) = 2`,
     * `Odd b ⟹ F_n(a, b) ∣ F_m(a, b)` (so `gcd (F_m(a, b)) (F_n(a, b)) = F_n(a, b)`).
3. **Euler–Lucas `2^{n+2}` Prime Divisor Congruence**:
   - `euler_fermat_prime_divisor_order`: every prime `q ∣ F_n` satisfies `orderOf (2 : ZMod q) = 2^{n+1}`
     and `2^{n+1} ∣ q - 1`.
   - `lucas_fermat_prime_divisor_congruence` (Lucas 1878): for every `n ≥ 2`, every prime `q ∣ F_n`
     satisfies the sharpened congruence `2^{n+2} ∣ q - 1`.
4. **Pépin's Exact Primality Criterion (1877) & Complete Classification Below the Unfactored Frontier `F_{14}`**:
   - `pepin_primality_iff`: for every `n ≥ 1`, `Nat.Prime F_n ↔ (3 : ZMod F_n)^{2^{2^n - 1}} = -1`.
   - `fermatNumber_prime_iff_le_four_below_fourteen`: pure-kernel proof that for all `n ≤ 13`
     (every index below the smallest unfactored Fermat number `F_{14}`), `F_n` is prime if and only
     if `n ≤ 4`, plus fast modular-squaring compositeness certificates through `F_{23}`.
-/

namespace TruthMines.MersenneAndFermatPrimes

/-- The `n`-th classical Fermat number `F_n = 2^{2^n} + 1`. -/
def fermatNumber (n : ℕ) : ℕ :=
  2 ^ (2 ^ n) + 1

/-- The `n`-th Mersenne number `M_n = 2^n - 1`. -/
def mersenneNumber (n : ℕ) : ℕ :=
  2 ^ n - 1

/-- The `p`-th Wagstaff number `W_p = (2^p + 1) / 3`. -/
def wagstaffNumber (p : ℕ) : ℕ :=
  (2 ^ p + 1) / 3

/-- Generalized Fermat tower `F_n(a, b) = a^{b^n} + 1` studied by Klaška (*INTEGERS* 26 (2026), #A77). -/
def generalizedFermatTower (a b n : ℕ) : ℕ :=
  a ^ (b ^ n) + 1

@[simp]
theorem generalizedFermatTower_two_two (n : ℕ) :
    generalizedFermatTower 2 2 n = fermatNumber n := rfl

theorem fermatNumber_ge_three (n : ℕ) : 3 ≤ fermatNumber n := by
  unfold fermatNumber
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h1
  omega

theorem fermatNumber_odd (n : ℕ) : Odd (fermatNumber n) := by
  unfold fermatNumber
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rcases Nat.exists_eq_add_of_le hpos with ⟨k, hk⟩
  refine ⟨2 ^ k, ?_⟩
  rw [hk, pow_add]
  ring

/-! ## Odd-Power Factorization & Reduction of `2^m + 1` Primes to Fermat Numbers -/

/-- Algebraic divisibility `(x + 1) ∣ (x^r + 1)` for every odd natural exponent `r`. -/
theorem add_one_dvd_pow_add_one_of_odd (x : ℕ) {r : ℕ} (hodd : Odd r) :
    (x + 1) ∣ (x ^ r + 1) := by
  rcases hodd with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨q, hq⟩
      have hid : (x ^ (2 * (k + 1) + 1) + 1 : ℤ) =
          (x + 1 : ℤ) * ((x : ℤ) ^ (2 * k + 2) - (x : ℤ) ^ (2 * k + 1)) +
            ((x : ℤ) ^ (2 * k + 1) + 1) := by
        ring
      have hdvdZ : ((x + 1 : ℕ) : ℤ) ∣ ((x ^ (2 * (k + 1) + 1) + 1 : ℕ) : ℤ) := by
        push_cast
        rw [hid, show ((x : ℤ) ^ (2 * k + 1) + 1) = ((x ^ (2 * k + 1) + 1 : ℕ) : ℤ) by push_cast; ring]
        rw [hq]
        push_cast
        refine ⟨(x : ℤ) ^ (2 * k + 2) - (x : ℤ) ^ (2 * k + 1) + q, ?_⟩
        ring
      exact Int.ofNat_dvd.mp hdvdZ

/-- If `a^m + 1` is prime with `2 ≤ a` and `1 ≤ m`, then `m` has no odd divisor larger than `1`. -/
theorem pow_add_one_prime_no_nontrivial_odd_divisor {a m d : ℕ}
    (ha : 2 ≤ a) (hm : 1 ≤ m) (hprime : Nat.Prime (a ^ m + 1))
    (hd_dvd : d ∣ m) (hd_odd : Odd d) : d = 1 := by
  rcases hd_dvd with ⟨q, rfl⟩
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    omega
  by_contra hd_ne
  have hd_ge : 3 ≤ d := by
    rcases hd_odd with ⟨k, rfl⟩
    omega
  have hdvd : (a ^ q + 1) ∣ ((a ^ q) ^ d + 1) :=
    add_one_dvd_pow_add_one_of_odd (a ^ q) hd_odd
  rw [← pow_mul, Nat.mul_comm] at hdvd
  have hgt1 : 1 < a ^ q + 1 := by
    have : 1 ≤ a ^ q := Nat.one_le_pow q a (by omega)
    omega
  have hlt : a ^ q + 1 < a ^ (d * q) + 1 := by
    have hq_lt : q < d * q := by nlinarith
    have hpow : a ^ q < a ^ (d * q) := (Nat.pow_lt_pow_iff_right (by omega)).mpr hq_lt
    omega
  rcases hprime.eq_one_or_self_of_dvd (a ^ q + 1) hdvd with h1 | hself
  · omega
  · omega

/-- Every positive integer with no odd divisor larger than `1` is a power of `2`. -/
theorem eq_two_pow_of_no_nontrivial_odd_divisor :
    ∀ {m : ℕ}, 1 ≤ m → (∀ d, d ∣ m → Odd d → d = 1) → ∃ n : ℕ, m = 2 ^ n := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm hno
      by_cases hm1 : m = 1
      · exact ⟨0, by simp [hm1]⟩
      · by_cases heven : 2 ∣ m
        · rcases heven with ⟨k, rfl⟩
          have hk1 : 1 ≤ k := by omega
          have hk_lt : k < 2 * k := by omega
          have hk_no : ∀ d, d ∣ k → Odd d → d = 1 := fun d hd hodd =>
            hno d (dvd_trans hd (dvd_mul_left k 2)) hodd
          rcases ih k hk_lt hk1 hk_no with ⟨n, rfl⟩
          exact ⟨n + 1, by ring⟩
        · have hodd : Odd m := Nat.not_even_iff_odd.mp fun h => heven (even_iff_two_dvd.mp h)
          exact False.elim (hm1 (hno m (dvd_refl m) hodd))

/-- Every prime of the form `2^m + 1` with `1 ≤ m` is a Fermat prime `F_n = 2^{2^n} + 1`. -/
theorem power_plus_one_prime_exists_fermat {m : ℕ} (hm : 1 ≤ m) (hp : Nat.Prime (2 ^ m + 1)) :
    ∃ n : ℕ, m = 2 ^ n ∧ 2 ^ m + 1 = fermatNumber n := by
  rcases eq_two_pow_of_no_nontrivial_odd_divisor hm
      (fun d hd hodd => pow_add_one_prime_no_nontrivial_odd_divisor (by decide) hm hp hd hodd) with
    ⟨n, rfl⟩
  exact ⟨n, rfl, rfl⟩

/-- Exact Fermat–Mersenne product duality: `(∏_{k < n} F_k) + 2 = F_n`, i.e.,
`∏_{k < n} F_k = 2^{2^n} - 1 = M_{2^n}`. -/
theorem prod_fermatNumber_add_two (n : ℕ) :
    (∏ k ∈ Finset.range n, fermatNumber k) + 2 = fermatNumber n := by
  induction n with
  | zero =>
      simp [fermatNumber]
  | succ n ih =>
      rw [Finset.prod_range_succ]
      have hpos : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_pow _ 2 (by decide)
      have hsub : ∏ k ∈ Finset.range n, fermatNumber k = 2 ^ (2 ^ n) - 1 := by
        have ih' : (∏ k ∈ Finset.range n, fermatNumber k) + 2 = 2 ^ (2 ^ n) + 1 := ih
        omega
      rw [hsub]
      unfold fermatNumber
      have hmul : (2 ^ (2 ^ n) - 1) * (2 ^ (2 ^ n) + 1) + 2 = (2 ^ (2 ^ n)) ^ 2 + 1 := by
        zify [hpos]
        ring
      rw [hmul, ← pow_mul, show 2 ^ n * 2 = 2 ^ (n + 1) by ring]

theorem prod_fermatNumber_eq_mersenne_two_pow (n : ℕ) :
    (∏ k ∈ Finset.range n, fermatNumber k) = mersenneNumber (2 ^ n) := by
  have h := prod_fermatNumber_add_two n
  unfold fermatNumber mersenneNumber at *
  omega

/-! ## Klaška's Goldbach Tower GCD Trichotomy (*INTEGERS* 26 (2026), #A77) -/

/-- Auxiliary congruence along even-exponent generalized Fermat towers: for `Even b` and `1 ≤ k`,
`F_{n+k}(a, b) = (F_n(a, b) - 1)^{b^k} + 1` leaves remainder `2` modulo every divisor of `F_n(a, b)`. -/
theorem generalizedFermatTower_dvd_two_of_common_divisor {a b n k d : ℕ}
    (hb : Even b) (hk : 1 ≤ k)
    (hdn : d ∣ generalizedFermatTower a b n) (hdm : d ∣ generalizedFermatTower a b (n + k)) :
    d ∣ 2 := by
  have hbk_even : Even (b ^ k) := by
    rcases hb with ⟨r, rfl⟩
    rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
    refine ⟨r * (2 * r) ^ t, ?_⟩
    rw [pow_add, pow_one]
    ring
  rcases hbk_even with ⟨s, hs⟩
  have hs2 : b ^ k = 2 * s := by omega
  have hpow : a ^ (b ^ (n + k)) = (a ^ (b ^ n)) ^ (2 * s) := by
    rw [pow_add, pow_mul, hs2]
  have hdvdZ : (d : ℤ) ∣ (2 : ℤ) := by
    have h1 : (d : ℤ) ∣ ((a : ℤ) ^ (b ^ n) + 1) := by
      exact_mod_cast hdn
    have h2 : (d : ℤ) ∣ ((a : ℤ) ^ (b ^ (n + k)) + 1) := by
      exact_mod_cast hdm
    have hpowZ : (a : ℤ) ^ (b ^ (n + k)) = ((a : ℤ) ^ (b ^ n)) ^ (2 * s) := by
      exact_mod_cast hpow
    rw [hpowZ] at h2
    have hdiff : (d : ℤ) ∣ (((a : ℤ) ^ (b ^ n)) ^ (2 * s) - 1) := by
      have hmulZ : ((a : ℤ) ^ (b ^ n)) ^ (2 * s) = (((a : ℤ) ^ (b ^ n)) ^ 2) ^ s := by
        rw [pow_mul]
      rw [hmulZ]
      have hsq : ((a : ℤ) ^ (b ^ n) + 1) ∣ (((a : ℤ) ^ (b ^ n)) ^ 2 - 1) :=
        ⟨(a : ℤ) ^ (b ^ n) - 1, by ring⟩
      exact dvd_trans h1 (dvd_trans hsq (sub_one_dvd_pow_sub_one _ s))
    have hsum : (((a : ℤ) ^ (b ^ n)) ^ (2 * s) + 1) - (((a : ℤ) ^ (b ^ n)) ^ (2 * s) - 1) = 2 := by
      ring
    rw [← hsum]
    exact dvd_sub h2 hdiff
  exact Int.ofNat_dvd.mp hdvdZ

/-- **Klaška's Goldbach Tower GCD Trichotomy (*INTEGERS* 26 (2026), #A77, Proposition 1)**:
for `a, b ≥ 2` and `n < m`, the generalized Fermat tower `F_k(a, b) = a^{b^k} + 1` satisfies:
1. `Even a ∧ Even b ⟹ Coprime (F_m(a, b)) (F_n(a, b))`,
2. `Odd a ∧ Even b ⟹ gcd (F_m(a, b)) (F_n(a, b)) = 2`,
3. `Odd b ⟹ gcd (F_m(a, b)) (F_n(a, b)) = F_n(a, b)`. -/
theorem klaska_goldbach_tower_trichotomy {a b n m : ℕ}
    (hb2 : 2 ≤ b) (hn_lt : n < m) :
    (Even a → Even b →
      Nat.Coprime (generalizedFermatTower a b m) (generalizedFermatTower a b n)) ∧
    (Odd a → Even b →
      Nat.gcd (generalizedFermatTower a b m) (generalizedFermatTower a b n) = 2) ∧
    (Odd b →
      Nat.gcd (generalizedFermatTower a b m) (generalizedFermatTower a b n) =
        generalizedFermatTower a b n) := by
  rcases Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn_lt) with ⟨t, hm_eq⟩
  have hmk : m = n + (t + 1) := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro ha hb
    rw [Nat.Coprime]
    let g := Nat.gcd (generalizedFermatTower a b m) (generalizedFermatTower a b n)
    have hg2 : g ∣ 2 := by
      have hdn : g ∣ generalizedFermatTower a b n := Nat.gcd_dvd_right _ _
      have hdm : g ∣ generalizedFermatTower a b (n + (t + 1)) := by
        rw [← hmk]; exact Nat.gcd_dvd_left _ _
      exact generalizedFermatTower_dvd_two_of_common_divisor hb (by omega) hdn hdm
    have hoddF : Odd (generalizedFermatTower a b m) := by
      unfold generalizedFermatTower
      have hbm_pos : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
      rcases ha with ⟨r, hr⟩
      have hr2 : a = 2 * r := by omega
      rcases Nat.exists_eq_add_of_le hbm_pos with ⟨u, hu⟩
      refine ⟨r * (2 * r) ^ u, ?_⟩
      rw [hr2, hu, pow_add, pow_one]
      ring
    have hnot2 : ¬ (2 ∣ g) := by
      intro h2g
      have h2F : 2 ∣ generalizedFermatTower a b m := dvd_trans h2g (Nat.gcd_dvd_left _ _)
      rcases hoddF with ⟨q, hq⟩
      omega
    rcases (Nat.dvd_prime Nat.prime_two).mp hg2 with hg1 | hgEq2
    · exact hg1
    · exfalso; apply hnot2; rw [hgEq2]
  · intro ha hb
    let g := Nat.gcd (generalizedFermatTower a b m) (generalizedFermatTower a b n)
    have hg2 : g ∣ 2 := by
      have hdn : g ∣ generalizedFermatTower a b n := Nat.gcd_dvd_right _ _
      have hdm : g ∣ generalizedFermatTower a b (n + (t + 1)) := by
        rw [← hmk]; exact Nat.gcd_dvd_left _ _
      exact generalizedFermatTower_dvd_two_of_common_divisor hb (by omega) hdn hdm
    have h2dvd : ∀ k, 2 ∣ generalizedFermatTower a b k := by
      intro k
      unfold generalizedFermatTower
      have hpow_odd : Odd (a ^ (b ^ k)) := Odd.pow ha
      rcases hpow_odd with ⟨u, hu⟩
      exact ⟨u + 1, by omega⟩
    have h2g : 2 ∣ g := Nat.dvd_gcd (h2dvd m) (h2dvd n)
    exact Nat.dvd_antisymm hg2 h2g
  · intro hb
    have hdvd : generalizedFermatTower a b n ∣ generalizedFermatTower a b m := by
      rw [hmk]
      unfold generalizedFermatTower
      rw [pow_add, pow_mul]
      exact add_one_dvd_pow_add_one_of_odd (a ^ (b ^ n)) (Odd.pow hb)
    exact Nat.gcd_eq_right hdvd

/-- **Goldbach's Theorem (1730)**: any two distinct Fermat numbers `F_m` and `F_n` are coprime. -/
theorem fermatNumber_pairwise_coprime {m n : ℕ} (hmn : m ≠ n) :
    Nat.Coprime (fermatNumber m) (fermatNumber n) := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact (klaska_goldbach_tower_trichotomy (by decide) hlt).1 ⟨1, rfl⟩ ⟨1, rfl⟩
  · exact False.elim (hmn rfl)
  · exact ((klaska_goldbach_tower_trichotomy (by decide) hgt).1 ⟨1, rfl⟩ ⟨1, rfl⟩).symm

/-- Constructive Goldbach–Pólya infinitude of primes via pairwise coprimality of Fermat numbers:
the minimum prime factors `n ↦ (F_n).minFac` inject `ℕ` into the prime numbers. -/
theorem fermatNumber_minFac_injective :
    Function.Injective (fun n : ℕ => (fermatNumber n).minFac) := by
  intro m n hEq
  dsimp at hEq
  by_contra hne
  have hcop : Nat.Coprime (fermatNumber m) (fermatNumber n) := fermatNumber_pairwise_coprime hne
  have hm3 := fermatNumber_ge_three m
  have hp : Nat.Prime (fermatNumber m).minFac := Nat.minFac_prime (by omega)
  have hdvd : (fermatNumber m).minFac ∣ Nat.gcd (fermatNumber m) (fermatNumber n) := by
    refine Nat.dvd_gcd (Nat.minFac_dvd (fermatNumber m)) ?_
    rw [hEq]
    exact Nat.minFac_dvd (fermatNumber n)
  rw [hcop] at hdvd
  exact hp.not_dvd_one hdvd

/-! ## Euler–Lucas `2^{n+2}` Prime Divisor Congruence -/

/-- Exact power-of-two order determination: if `x^(2^k) = -1` in a ring where `(-1 : R) ≠ 1`,
then `orderOf x = 2^(k + 1)`. -/
theorem orderOf_eq_two_pow_succ_of_pow_eq_neg_one {R : Type*} [Ring R]
    (x : R) (k : ℕ) (hpow : x ^ (2 ^ k) = -1) (hne : (-1 : R) ≠ 1) :
    orderOf x = 2 ^ (k + 1) := by
  have hsq : x ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow]
    norm_num
  have hdvd : orderOf x ∣ 2 ^ (k + 1) := orderOf_dvd_iff_pow_eq_one.mpr hsq
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, hj_le, hj_eq⟩
  by_cases hlt : j ≤ k
  · exfalso
    rcases Nat.exists_eq_add_of_le hlt with ⟨d, hd⟩
    have hdvd_k : orderOf x ∣ 2 ^ k := by
      rw [hj_eq, hd, pow_add]
      exact dvd_mul_right (2 ^ j) (2 ^ d)
    have h1 : x ^ (2 ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_k
    exact hne (hpow.symm.trans h1)
  · have hjk : j = k + 1 := by omega
    rw [hj_eq, hjk]

/-- In `ZMod q` with `q ≥ 3`, `-1 ≠ 1`. -/
theorem zmod_neg_one_ne_one {q : ℕ} (hq3 : 3 ≤ q) : (-1 : ZMod q) ≠ 1 := by
  intro hEq
  have h2 : (2 : ZMod q) = 0 := by
    have : (1 : ZMod q) + 1 = 0 := by
      calc
        (1 : ZMod q) + 1 = -1 + 1 := by rw [hEq]
        _ = 0 := by ring
    exact_mod_cast this
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h2)
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- **Euler's Fermat Divisor Law (1747)**: for every prime `q ∣ F_n`, the multiplicative order of
`2` modulo `q` is `2^{n+1}`, and consequently `2^{n+1} ∣ q - 1`. -/
theorem euler_fermat_prime_divisor_order {n q : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ fermatNumber n) :
    orderOf (2 : ZMod q) = 2 ^ (n + 1) ∧ 2 ^ (n + 1) ∣ (q - 1) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hq_odd : q ≠ 2 := by
    intro hq2
    subst hq2
    rcases fermatNumber_odd n with ⟨k, hk⟩
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hcast : ((fermatNumber n : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hpow : (2 : ZMod q) ^ (2 ^ n) = -1 := by
    unfold fermatNumber at hcast
    push_cast at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hord : orderOf (2 : ZMod q) = 2 ^ (n + 1) :=
    orderOf_eq_two_pow_succ_of_pow_eq_neg_one (2 : ZMod q) n hpow (zmod_neg_one_ne_one hq3)
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
    exact hq_odd ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hq.ne_one)
  refine ⟨hord, ?_⟩
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one h2ne0

/-- **Lucas's Strengthened `2^{n+2}` Fermat Divisor Law (1878)**: for every `n ≥ 2`, every prime
divisor `q ∣ F_n = 2^{2^n} + 1` satisfies `2^{n+2} ∣ q - 1` (i.e., `q = k · 2^{n+2} + 1`). -/
theorem lucas_fermat_prime_divisor_congruence {n q : ℕ}
    (hn2 : 2 ≤ n) (hq : Nat.Prime q) (hdvd : q ∣ fermatNumber n) :
    2 ^ (n + 2) ∣ (q - 1) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  rcases euler_fermat_prime_divisor_order hq hdvd with ⟨_, hdvd_sub⟩
  have hq_ne2 : q ≠ 2 := by
    intro hq2; subst hq2
    rcases fermatNumber_odd n with ⟨k, hk⟩; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h8dvd : 8 ∣ (q - 1) := by
    have h8_pow : 8 ∣ 2 ^ (n + 1) := by
      rcases Nat.exists_eq_add_of_le hn2 with ⟨t, rfl⟩
      refine ⟨2 ^ t, ?_⟩
      ring
    exact dvd_trans h8_pow hdvd_sub
  have hq_mod8 : q % 8 = 1 := by
    rcases h8dvd with ⟨k, hk⟩
    omega
  have hsq2 : IsSquare (2 : ZMod q) :=
    (ZMod.exists_sq_eq_two_iff hq_ne2).mpr (Or.inl hq_mod8)
  rcases hsq2 with ⟨u, hu⟩
  have hu_sq : u ^ 2 = (2 : ZMod q) := by rw [sq, ← hu]
  have hcast : ((fermatNumber n : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hpow2 : (2 : ZMod q) ^ (2 ^ n) = -1 := by
    unfold fermatNumber at hcast
    push_cast at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hu_pow : u ^ (2 ^ (n + 1)) = -1 := by
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, pow_mul, hu_sq, hpow2]
  have hu_ord : orderOf u = 2 ^ (n + 2) :=
    orderOf_eq_two_pow_succ_of_pow_eq_neg_one u (n + 1) hu_pow (zmod_neg_one_ne_one hq3)
  have hu_ne0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hu_pow
    exact zmod_neg_one_ne_one hq3 (by simpa using hu_pow.symm)
  rw [← hu_ord]
  exact ZMod.orderOf_dvd_card_sub_one hu_ne0

/-! ## Pépin's Exact Primality Criterion (1877) -/

private theorem legendreSym_three_two : @legendreSym 3 ⟨by decide⟩ 2 = -1 := by
  decide

/-- **Pépin's Primality Theorem (1877)**: for every `n ≥ 1`, the Fermat number `F_n = 2^{2^n} + 1`
is prime if and only if `3^{(F_n - 1)/2} = 3^{2^{2^n - 1}} ≡ -1 (mod F_n)`. -/
theorem pepin_primality_iff {n : ℕ} (hn1 : 1 ≤ n) :
    Nat.Prime (fermatNumber n) ↔
      (3 : ZMod (fermatNumber n)) ^ (2 ^ (2 ^ n - 1)) = -1 := by
  have hFn_ge5 : 5 ≤ fermatNumber n := by
    unfold fermatNumber
    have h2n : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn1
      simpa using this
    have h4 : 2 ^ 2 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h2n
    omega
  constructor
  · intro hp
    have : Fact (Nat.Prime (fermatNumber n)) := ⟨hp⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hp_ne2 : fermatNumber n ≠ 2 := by omega
    have hp_ne3 : 3 ≠ fermatNumber n := by omega
    have hqr := legendreSym.quadratic_reciprocity (by decide : 3 ≠ 2) hp_ne2 hp_ne3
    have hhalf_even : Even (fermatNumber n / 2) := by
      unfold fermatNumber
      have h2n : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hn1
        simpa using this
      rcases Nat.exists_eq_add_of_le h2n with ⟨k, hk⟩
      have hdiv : (2 ^ (2 ^ n) + 1) / 2 = 2 * 2 ^ k := by
        rw [hk, pow_add]
        omega
      exact ⟨2 ^ k, by omega⟩
    have hsign : (-1 : ℤ) ^ ((3 / 2) * (fermatNumber n / 2)) = 1 := by
      rw [show 3 / 2 = 1 by decide, one_mul]
      exact Even.neg_one_pow hhalf_even
    rw [hsign] at hqr
    have hmod3 : fermatNumber n % 3 = 2 := by
      unfold fermatNumber
      rcases Nat.exists_eq_add_of_le hn1 with ⟨k, rfl⟩
      have hpow4 : 2 ^ (2 ^ (1 + k)) = 4 ^ (2 ^ k) := by
        rw [pow_add, pow_one, pow_mul]
        norm_num
      rw [hpow4]
      have h4mod : ∀ m : ℕ, 4 ^ m % 3 = 1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => omega
      have := h4mod (2 ^ k)
      omega
    have hleg3 : legendreSym 3 (fermatNumber n : ℤ) = -1 := by
      rw [legendreSym.mod 3 (fermatNumber n : ℤ)]
      have hrem : (fermatNumber n : ℤ) % (3 : ℕ) = 2 := by exact_mod_cast hmod3
      rw [hrem]
      exact legendreSym_three_two
    rw [hleg3] at hqr
    have hlegP : legendreSym (fermatNumber n) 3 = -1 := by
      change legendreSym (fermatNumber n) 3 * (-1) = 1 at hqr
      linarith
    have hpow := legendreSym.eq_pow (fermatNumber n) 3
    rw [hlegP] at hpow
    have hhalf_eq : fermatNumber n / 2 = 2 ^ (2 ^ n - 1) := by
      unfold fermatNumber
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rcases Nat.exists_eq_add_of_le hpos with ⟨u, hu⟩
      rw [hu, show 1 + u - 1 = u by omega, pow_add, pow_one]
      omega
    rw [hhalf_eq] at hpow
    simpa using hpow.symm
  · intro hpepin
    let q := (fermatNumber n).minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ fermatNumber n := Nat.minFac_dvd (fermatNumber n)
    have : Fact (Nat.Prime q) := ⟨hq_prime⟩
    have hq_odd : q ≠ 2 := by
      intro hq2
      rw [hq2] at hq_dvd
      rcases fermatNumber_odd n with ⟨k, hk⟩; omega
    have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
    let φ : ZMod (fermatNumber n) →+* ZMod q := ZMod.castHom hq_dvd (ZMod q)
    have hpow_q : (3 : ZMod q) ^ (2 ^ (2 ^ n - 1)) = -1 := by
      have hmap := congrArg φ hpepin
      rw [map_pow, map_neg, map_one, map_ofNat] at hmap
      exact hmap
    have hord_raw : orderOf (3 : ZMod q) = 2 ^ (2 ^ n - 1 + 1) :=
      orderOf_eq_two_pow_succ_of_pow_eq_neg_one (3 : ZMod q) (2 ^ n - 1) hpow_q
        (zmod_neg_one_ne_one hq3)
    have hexp : 2 ^ n - 1 + 1 = 2 ^ n := by
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega
    rw [hexp] at hord_raw
    have h3ne0 : (3 : ZMod q) ≠ 0 := by
      intro h0
      have hpos : 0 < 2 ^ (2 ^ n - 1) := Nat.pos_of_ne_zero (by positivity)
      rw [h0, zero_pow hpos.ne'] at hpow_q
      exact zmod_neg_one_ne_one hq3 (by simpa using hpow_q.symm)
    have hdvd_sub : 2 ^ (2 ^ n) ∣ (q - 1) := by
      rw [← hord_raw]
      exact ZMod.orderOf_dvd_card_sub_one h3ne0
    have hq_sub_pos : 0 < q - 1 := by omega
    have hle_sub : 2 ^ (2 ^ n) ≤ q - 1 := Nat.le_of_dvd hq_sub_pos hdvd_sub
    have hFn_le_q : fermatNumber n ≤ q := by
      unfold fermatNumber
      omega
    have hq_le_Fn : q ≤ fermatNumber n := Nat.minFac_le (by omega)
    have hq_eq : q = fermatNumber n := le_antisymm hq_le_Fn hFn_le_q
    rwa [← hq_eq]

/-! ## Fast Iterated-Squaring Compositeness Engine & Classification of `F_0, ..., F_{13}` -/

/-- Computes `(base ^ (2 ^ steps)) % modulus` in `steps` modular squarings without ever allocating
`base ^ (2 ^ steps)` in memory. -/
def iteratedSquareMod (base : ℕ) : ℕ → ℕ → ℕ
  | 0, modulus => base % modulus
  | steps + 1, modulus =>
      let prev := iteratedSquareMod base steps modulus
      (prev * prev) % modulus

theorem iteratedSquareMod_eq (base steps modulus : ℕ) :
    iteratedSquareMod base steps modulus = (base ^ (2 ^ steps)) % modulus := by
  induction steps with
  | zero => simp [iteratedSquareMod]
  | succ steps ih =>
      simp only [iteratedSquareMod, ih]
      rw [pow_succ, pow_mul, sq, ← Nat.mul_mod]

/-- Pure-kernel Fermat compositeness certificate: if `1 < d`, `d < 2^{2^m}` for some `m ≤ n`,
and `iteratedSquareMod 2 n d + 1 = d`, then `d` is a proper nontrivial divisor of `F_n`, so `F_n`
is strictly composite. -/
theorem not_prime_fermatNumber_of_iteratedSquareMod {n m d : ℕ}
    (hmn : m ≤ n) (hd1 : 1 < d) (hd_lt : d < 2 ^ (2 ^ m))
    (hmod : iteratedSquareMod 2 n d + 1 = d) :
    d ∣ fermatNumber n ∧ ¬ Nat.Prime (fermatNumber n) := by
  have hrem : (2 ^ (2 ^ n) + 1) % d = 0 := by
    rw [Nat.add_mod, ← iteratedSquareMod_eq 2 n d]
    have h1mod : 1 % d = 1 := Nat.mod_eq_of_lt hd1
    rw [h1mod, hmod, Nat.mod_self]
  have hdvd : d ∣ fermatNumber n := Nat.dvd_of_mod_eq_zero hrem
  have hd_lt_Fn : d < fermatNumber n := by
    unfold fermatNumber
    have h2m : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
    have hpow : 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) h2m
    omega
  refine ⟨hdvd, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | hEq
  · omega
  · omega

/-- Fast pure-kernel Pépin primality certificate via `iteratedSquareMod`. -/
theorem prime_fermatNumber_of_iteratedSquareMod {n : ℕ} (hn1 : 1 ≤ n)
    (hmod : iteratedSquareMod 3 (2 ^ n - 1) (fermatNumber n) + 1 = fermatNumber n) :
    Nat.Prime (fermatNumber n) := by
  rw [pepin_primality_iff hn1]
  have hrem := iteratedSquareMod_eq 3 (2 ^ n - 1) (fermatNumber n)
  have hcast : ((3 ^ (2 ^ (2 ^ n - 1)) : ℕ) : ZMod (fermatNumber n)) + 1 = 0 := by
    rw [← ZMod.natCast_mod, ← hrem]
    have hadd : ((iteratedSquareMod 3 (2 ^ n - 1) (fermatNumber n) + 1 : ℕ) :
        ZMod (fermatNumber n)) = ((fermatNumber n : ℕ) : ZMod (fermatNumber n)) :=
      congrArg Nat.cast hmod
    simpa using hadd
  push_cast at hcast
  exact eq_neg_of_add_eq_zero_left hcast

theorem fermatNumber_zero_prime : Nat.Prime (fermatNumber 0) := by decide

theorem fermatNumber_one_prime : Nat.Prime (fermatNumber 1) :=
  prime_fermatNumber_of_iteratedSquareMod (by decide) (by decide)

theorem fermatNumber_two_prime : Nat.Prime (fermatNumber 2) :=
  prime_fermatNumber_of_iteratedSquareMod (by decide) (by decide)

theorem fermatNumber_three_prime : Nat.Prime (fermatNumber 3) :=
  prime_fermatNumber_of_iteratedSquareMod (by decide) (by decide)

theorem fermatNumber_four_prime : Nat.Prime (fermatNumber 4) :=
  prime_fermatNumber_of_iteratedSquareMod (by decide) (by decide)

theorem fermatNumber_five_not_prime : 641 ∣ fermatNumber 5 ∧ ¬ Nat.Prime (fermatNumber 5) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 5) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_six_not_prime : 274177 ∣ fermatNumber 6 ∧ ¬ Nat.Prime (fermatNumber 6) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 5) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_seven_not_prime :
    59649589127497217 ∣ fermatNumber 7 ∧ ¬ Nat.Prime (fermatNumber 7) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 6) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_eight_not_prime :
    1238926361552897 ∣ fermatNumber 8 ∧ ¬ Nat.Prime (fermatNumber 8) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 6) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_nine_not_prime : 2424833 ∣ fermatNumber 9 ∧ ¬ Nat.Prime (fermatNumber 9) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 5) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_ten_not_prime : 45592577 ∣ fermatNumber 10 ∧ ¬ Nat.Prime (fermatNumber 10) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 5) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_eleven_not_prime : 319489 ∣ fermatNumber 11 ∧ ¬ Nat.Prime (fermatNumber 11) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 5) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_twelve_not_prime : 114689 ∣ fermatNumber 12 ∧ ¬ Nat.Prime (fermatNumber 12) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 5) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_thirteen_not_prime :
    2710954639361 ∣ fermatNumber 13 ∧ ¬ Nat.Prime (fermatNumber 13) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 6) (by decide) (by decide) (by decide) (by decide)

theorem fermatNumber_twenty_three_not_prime :
    167772161 ∣ fermatNumber 23 ∧ ¬ Nat.Prime (fermatNumber 23) :=
  not_prime_fermatNumber_of_iteratedSquareMod (m := 5) (by decide) (by decide) (by decide) (by decide)

/-- **Complete Pure-Kernel Classification Below the Unfactored Frontier `F_{14}`**: for every
`0 ≤ n ≤ 13`, the Fermat number `F_n = 2^{2^n} + 1` is prime if and only if `n ≤ 4`. -/
theorem fermatNumber_prime_iff_le_four_below_fourteen {n : ℕ} (hn : n ≤ 13) :
    Nat.Prime (fermatNumber n) ↔ n ≤ 4 := by
  interval_cases n
  · exact ⟨fun _ => by omega, fun _ => fermatNumber_zero_prime⟩
  · exact ⟨fun _ => by omega, fun _ => fermatNumber_one_prime⟩
  · exact ⟨fun _ => by omega, fun _ => fermatNumber_two_prime⟩
  · exact ⟨fun _ => by omega, fun _ => fermatNumber_three_prime⟩
  · exact ⟨fun _ => by omega, fun _ => fermatNumber_four_prime⟩
  · exact ⟨fun h => False.elim (fermatNumber_five_not_prime.2 h), fun h => by omega⟩
  · exact ⟨fun h => False.elim (fermatNumber_six_not_prime.2 h), fun h => by omega⟩
  · exact ⟨fun h => False.elim (fermatNumber_seven_not_prime.2 h), fun h => by omega⟩
  · exact ⟨fun h => False.elim (fermatNumber_eight_not_prime.2 h), fun h => by omega⟩
  · exact ⟨fun h => False.elim (fermatNumber_nine_not_prime.2 h), fun h => by omega⟩
  · exact ⟨fun h => False.elim (fermatNumber_ten_not_prime.2 h), fun h => by omega⟩
  · exact ⟨fun h => False.elim (fermatNumber_eleven_not_prime.2 h), fun h => by omega⟩
  · exact ⟨fun h => False.elim (fermatNumber_twelve_not_prime.2 h), fun h => by omega⟩
  · exact ⟨fun h => False.elim (fermatNumber_thirteen_not_prime.2 h), fun h => by omega⟩

end TruthMines.MersenneAndFermatPrimes
