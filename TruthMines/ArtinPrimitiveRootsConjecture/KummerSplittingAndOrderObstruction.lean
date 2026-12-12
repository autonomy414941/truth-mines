import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Kummer Splitting, Order-Index Criterion, and Obstructions for Artin's Conjecture

Pure-kernel elementary and finite-field foundations for Artin's primitive root conjecture:
1. Exact equivalence between `orderOf (a : ZMod p) = p - 1` and non-splitting at every prime
   divisor `q ∣ p - 1` (`(a : ZMod p) ^ ((p - 1) / q) ≠ 1`), plus the `q`-th power equivalence
   `(a : ZMod p) ^ ((p - 1) / q) = 1 ↔ ∃ x : ZMod p, x ^ q = a` (the local Kummer splitting law).
2. Exact square / `-1` obstruction `S(a) ⊆ {2, 3}`, with explicit characterization of `2 ∈ S(a)`
   and `3 ∈ S(a)`.
3. Exact prime-power descent for `a = b ^ m`: `a` is a primitive root modulo `p` if and only if
   `b` is a primitive root modulo `p` and `Nat.Coprime (p - 1) m`.
4. Exact squarefree Kummer-exponent equivalence: for squarefree `d ∣ p - 1`,
   `(a : ZMod p) ^ ((p - 1) / d) = 1` holds if and only if `(a : ZMod p) ^ ((p - 1) / q) = 1`
   for every prime `q ∣ d`.
-/

namespace TruthMines.ArtinPrimitiveRootsConjecture

/-- The set `S(a)` of primes `p` for which `a : ℤ` is a primitive root modulo `p`. -/
def primitiveRootPrimes (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = p - 1}

lemma zmod_ne_zero_of_orderOf_eq_sub_one {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hord : orderOf (a : ZMod p) = p - 1) : (a : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h0
  rw [h0, orderOf_zero] at hord
  have hp2 : 2 ≤ p := hp.two_le
  omega

lemma pow_sub_one_eq_one_of_ne_zero {a : ℤ} {p : ℕ} (hp : p.Prime)
    (ha : (a : ZMod p) ≠ 0) : (a : ZMod p) ^ (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.pow_card_sub_one_eq_one ha

/-- Exact local Kummer criterion: for a prime `p` and `a : ℤ`, `a` is a primitive root modulo `p`
if and only if `(a : ZMod p) ≠ 0` and `(a : ZMod p) ^ ((p - 1) / q) ≠ 1` for every prime
`q ∣ p - 1`. -/
theorem orderOf_zmod_eq_sub_one_iff_forall_prime_dvd {a : ℤ} {p : ℕ} (hp : p.Prime) :
    orderOf (a : ZMod p) = p - 1 ↔
      (a : ZMod p) ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  constructor
  · intro hord
    refine ⟨zmod_ne_zero_of_orderOf_eq_sub_one hp hord, fun q hq hqdvd hpow => ?_⟩
    have hdvd : orderOf (a : ZMod p) ∣ (p - 1) / q := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd
    have hpos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hq.pos
    have hle : p - 1 ≤ (p - 1) / q := Nat.le_of_dvd hpos hdvd
    have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self (by omega) hq.one_lt
    omega
  · rintro ⟨ha0, hno⟩
    have hpow1 : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
    have hdvd : orderOf (a : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow1
    rcases hdvd with ⟨k, hk⟩
    have hord_pos : 0 < orderOf (a : ZMod p) := by
      rw [orderOf_pos_iff]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, hpow1⟩
    have hk_pos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      simp at hk
      omega
    by_cases hk1 : k = 1
    · subst hk1
      omega
    · have hk_gt1 : 1 < k := by omega
      let q := k.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqk : q ∣ k := Nat.minFac_dvd k
      have hq_dvd_pm1 : q ∣ p - 1 := by
        rw [hk]
        exact dvd_mul_of_dvd_right hqk _
      have hdiv_eq : (p - 1) / q = orderOf (a : ZMod p) * (k / q) := by
        rw [hk, Nat.mul_div_assoc _ hqk]
      have hpow_q : (a : ZMod p) ^ ((p - 1) / q) = 1 := by
        rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
      exact False.elim (hno q hq hq_dvd_pm1 hpow_q)

/-- In `(ZMod p)` for prime `p`, `(a : ZMod p) ≠ 0`, and `q ∣ p - 1`,
`(a : ZMod p) ^ ((p - 1) / q) = 1` holds if and only if `a` is a `q`-th power in `ZMod p`. -/
theorem pow_div_eq_one_iff_exists_pow_eq {a : ℤ} {p q : ℕ} (hp : p.Prime)
    (ha : (a : ZMod p) ≠ 0) (hqdvd : q ∣ p - 1) (hq0 : 0 < q) :
    (a : ZMod p) ^ ((p - 1) / q) = 1 ↔ ∃ x : ZMod p, x ^ q = (a : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hpow
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha
    have hu : u ∈ Subgroup.zpowers g := hg u
    rw [Subgroup.mem_zpowers_iff] at hu
    rcases hu with ⟨k, hk⟩
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hpow_u : u ^ ((p - 1) / q) = 1 := by
      ext
      simpa [u] using hpow
    have hgk : g ^ (k * (((p - 1) / q : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, hk, zpow_natCast]
      exact hpow_u
    have hdvd_z : (orderOf g : ℤ) ∣ k * (((p - 1) / q : ℕ) : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hgk
    rw [hord_g] at hdvd_z
    have hpm1 : ((p - 1 : ℕ) : ℤ) = (q : ℤ) * (((p - 1) / q : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hqdvd).symm
    have hdiv_pos : (0 : ℤ) < (((p - 1) / q : ℕ) : ℤ) := by
      have hp2 : 2 ≤ p := hp.two_le
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hq0
    have hqdvd_k : (q : ℤ) ∣ k := by
      rw [hpm1] at hdvd_z
      exact (Int.mul_dvd_mul_iff_right (ne_of_gt hdiv_pos)).mp hdvd_z
    rcases hqdvd_k with ⟨m, hm⟩
    refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    have hpow_gm : (g ^ m) ^ (q : ℤ) = u := by
      rw [← zpow_mul, mul_comm, ← hm, hk]
    rw [zpow_natCast] at hpow_gm
    have hu_val : ((u : (ZMod p)ˣ) : ZMod p) = (a : ZMod p) := rfl
    rw [← hu_val, ← hpow_gm]
    rfl
  · rintro ⟨x, hx⟩
    by_cases hx0 : x = 0
    · rw [hx0, zero_pow (Nat.ne_zero_of_lt hq0)] at hx
      exact False.elim (ha hx.symm)
    · rw [← hx, ← pow_mul, Nat.mul_div_cancel' hqdvd]
      exact ZMod.pow_card_sub_one_eq_one hx0

/-- Exact `S(a) ⊆ {2, 3}` obstruction whenever `a` is a square or `a = -1`. -/
theorem primitiveRootPrimes_subset_two_three_of_isSquare_or_neg_one {a : ℤ}
    (ha : IsSquare a ∨ a = -1) : primitiveRootPrimes a ⊆ {2, 3} := by
  rintro p ⟨hp, hord⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hne
  have hp3 : 3 < p := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hne
    omega
  have ha0 : (a : ZMod p) ≠ 0 := zmod_ne_zero_of_orderOf_eq_sub_one hp hord
  have h2dvd : 2 ∣ p - 1 := hp.even_sub_one (by omega) |>.two_dvd
  have hno := (orderOf_zmod_eq_sub_one_iff_forall_prime_dvd hp).mp hord |>.2 2 Nat.prime_two h2dvd
  rcases ha with ⟨r, rfl⟩ | rfl
  · apply hno
    rw [pow_div_eq_one_iff_exists_pow_eq hp ha0 h2dvd (by omega)]
    exact ⟨(r : ZMod p), by push_cast; ring⟩
  · apply hno
    have hne_one : ((-1 : ℤ) : ZMod p) ^ 2 = 1 := by norm_num
    have hdvd_two : orderOf ((-1 : ℤ) : ZMod p) ∣ 2 := orderOf_dvd_of_pow_eq_one hne_one
    rw [hord] at hdvd_two
    have : p - 1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd_two
    omega

/-- Characterization of `2 ∈ primitiveRootPrimes a`: `2` is in `S(a)` iff `Odd a`. -/
theorem two_mem_primitiveRootPrimes_iff {a : ℤ} :
    2 ∈ primitiveRootPrimes a ↔ Odd a := by
  constructor
  · rintro ⟨_, hord⟩
    by_contra heven
    rw [Int.not_odd_iff_even] at heven
    rcases heven with ⟨k, rfl⟩
    have h2z : (2 : ZMod 2) = 0 := by decide
    have ha0 : ((k + k : ℤ) : ZMod 2) = 0 := by
      have : ((k + k : ℤ) : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) := by push_cast; ring
      rw [this, h2z, zero_mul]
    rw [ha0, orderOf_zero] at hord
    omega
  · intro hodd
    refine ⟨Nat.prime_two, ?_⟩
    rcases hodd with ⟨k, rfl⟩
    have h2z : (2 : ZMod 2) = 0 := by decide
    have ha1 : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
      have : ((2 * k + 1 : ℤ) : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) + 1 := by push_cast; ring
      rw [this, h2z, zero_mul, zero_add]
    rw [ha1, orderOf_one]

/-- Characterization of `3 ∈ primitiveRootPrimes a`: `3` is in `S(a)` iff `(a : ZMod 3) = 2`. -/
theorem three_mem_primitiveRootPrimes_iff {a : ℤ} :
    3 ∈ primitiveRootPrimes a ↔ (a : ZMod 3) = 2 := by
  constructor
  · rintro ⟨_, hord⟩
    have hval : (a : ZMod 3).val < 3 := ZMod.val_lt _
    interval_cases hv : (a : ZMod 3).val
    · have h0 : (a : ZMod 3) = 0 := ZMod.val_injective 3 (by simpa using hv)
      rw [h0, orderOf_zero] at hord
      omega
    · have h1 : (a : ZMod 3) = 1 := ZMod.val_injective 3 (hv.trans (by decide))
      rw [h1, orderOf_one] at hord
      omega
    · exact ZMod.val_injective 3 (hv.trans (by decide))
  · intro ha2
    refine ⟨Nat.prime_three, ?_⟩
    rw [ha2]
    have hpow1 : (2 : ZMod 3) ^ 1 ≠ 1 := by decide
    have hpow2 : (2 : ZMod 3) ^ 2 = 1 := by decide
    exact orderOf_eq_iff (by omega) |>.mpr ⟨hpow2, fun m hm0 hm2 => by
      have hm1 : m = 1 := by omega
      subst hm1
      exact hpow1⟩

/-- Prime-power descent: for `a = b ^ m` with `m ≥ 1` and prime `p`, `b ^ m` is a primitive root
modulo `p` if and only if `b` is a primitive root modulo `p` and `Nat.Coprime (p - 1) m`. -/
theorem pow_mem_primitiveRootPrimes_iff {b : ℤ} {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    p ∈ primitiveRootPrimes (b ^ m) ↔
      p ∈ primitiveRootPrimes b ∧ Nat.Coprime (p - 1) m := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  simp only [primitiveRootPrimes, Set.mem_ofPred, Int.cast_pow]
  have hord_pow : orderOf ((b : ZMod p) ^ m) = orderOf (b : ZMod p) / Nat.gcd (orderOf (b : ZMod p)) m :=
    orderOf_pow' (b : ZMod p) (Nat.ne_zero_of_lt hm)
  constructor
  · rintro ⟨_, hord⟩
    have hb0 : (b : ZMod p) ≠ 0 := by
      intro hb
      rw [hb, zero_pow (Nat.ne_zero_of_lt hm), orderOf_zero] at hord
      omega
    have hpow1 : (b : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
    have hdvd_pm1 : orderOf (b : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow1
    have hle1 : orderOf (b : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd_pm1
    have hle2 : orderOf (b : ZMod p) / Nat.gcd (orderOf (b : ZMod p)) m ≤ orderOf (b : ZMod p) :=
      Nat.div_le_self _ _
    rw [← hord_pow, hord] at hle2
    have hord_b : orderOf (b : ZMod p) = p - 1 := by omega
    rw [hord_b] at hord_pow
    rw [hord_pow] at hord
    have hgcd_pos : 0 < Nat.gcd (p - 1) m := Nat.gcd_pos_of_pos_right _ hm
    have hgcd_one : Nat.gcd (p - 1) m = 1 := by
      by_contra hne
      have hgt1 : 1 < Nat.gcd (p - 1) m := by omega
      have hlt : (p - 1) / Nat.gcd (p - 1) m < p - 1 := Nat.div_lt_self (by omega) hgt1
      omega
    exact ⟨⟨hp, hord_b⟩, hgcd_one⟩
  · rintro ⟨⟨_, hord_b⟩, hcop⟩
    refine ⟨hp, ?_⟩
    rw [hord_pow, hord_b, hcop.gcd_eq_one, Nat.div_one]

/-- Exact squarefree Kummer-exponent equivalence: for a prime `p`, `(a : ZMod p) ≠ 0`, and
squarefree `d ∣ p - 1`, `(a : ZMod p) ^ ((p - 1) / d) = 1` holds if and only if
`(a : ZMod p) ^ ((p - 1) / q) = 1` holds for every prime `q ∣ d`. -/
theorem pow_div_squarefree_eq_one_iff_forall_prime_dvd {a : ℤ} {p d : ℕ}
    (hp : p.Prime) (ha : (a : ZMod p) ≠ 0) (hd_sf : Squarefree d) (hd_dvd : d ∣ p - 1) :
    (a : ZMod p) ^ ((p - 1) / d) = 1 ↔
      ∀ q : ℕ, q.Prime → q ∣ d → (a : ZMod p) ^ ((p - 1) / q) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hpow q _ hqdvd
    have hd0 : d ≠ 0 := hd_sf.ne_zero
    have hdiv_dvd : (p - 1) / d ∣ (p - 1) / q := by
      rcases hqdvd with ⟨k, hk⟩
      rcases hd_dvd with ⟨m, hm⟩
      have hq0 : q ≠ 0 := by
        intro hq0
        subst hq0
        simp at hk
        exact hd0 hk
      refine ⟨k, ?_⟩
      rw [hk] at hm
      have h1 : (p - 1) / q = k * m := by
        rw [hm, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq0)]
      have h2 : (p - 1) / d = m := by
        rw [← hk] at hm
        rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
      rw [h1, h2, mul_comm]
    rcases hdiv_dvd with ⟨t, ht⟩
    rw [ht, pow_mul, hpow, one_pow]
  · intro hprimes
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hd1 : d = 1
      · subst hd1
        rw [Nat.div_one]
        exact ZMod.pow_card_sub_one_eq_one ha
      · have hd0 : d ≠ 0 := hd_sf.ne_zero
        have hd_gt1 : 1 < d := by omega
        let q := d.minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hqd : q ∣ d := Nat.minFac_dvd d
        rcases hqd with ⟨k, hk⟩
        have hk0 : k ≠ 0 := fun h => by subst h; simp at hk; exact hd0 hk
        have hk_lt : k < d := by
          rw [hk]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hq.one_lt
        have hk_sf : Squarefree k := hd_sf.squarefree_of_dvd ⟨q, by rw [hk, mul_comm]⟩
        have hk_dvd : k ∣ p - 1 := dvd_trans ⟨q, by rw [hk, mul_comm]⟩ hd_dvd
        have hpow_k : (a : ZMod p) ^ ((p - 1) / k) = 1 :=
          ih k hk_lt hk_sf hk_dvd (fun r hr hrk => hprimes r hr (dvd_trans hrk ⟨q, by rw [hk, mul_comm]⟩))
        have hpow_q : (a : ZMod p) ^ ((p - 1) / q) = 1 := hprimes q hq ⟨k, hk⟩
        have hnot_qk : ¬ q ∣ k := by
          intro hqk
          have hq2 : q * q ∣ d := by
            rw [hk]
            exact mul_dvd_mul_left q hqk
          exact hq.not_isUnit (hd_sf q hq2)
        have hcop : Nat.Coprime q k := hq.coprime_iff_not_dvd.mpr hnot_qk
        rcases hd_dvd with ⟨m, hm⟩
        rw [hk] at hm
        have hdiv_d : (p - 1) / d = m := by
          rw [← hk] at hm
          rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
        have hdiv_k : (p - 1) / k = q * m := by
          rw [hm, mul_comm q k, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk0)]
        have hdiv_q : (p - 1) / q = k * m := by
          rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
        rw [hdiv_k] at hpow_k
        rw [hdiv_q] at hpow_q
        have hord_k : orderOf (a : ZMod p) ∣ q * m := orderOf_dvd_of_pow_eq_one hpow_k
        have hord_q : orderOf (a : ZMod p) ∣ k * m := orderOf_dvd_of_pow_eq_one hpow_q
        have hord_gcd : orderOf (a : ZMod p) ∣ Nat.gcd (q * m) (k * m) := Nat.dvd_gcd hord_k hord_q
        rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul] at hord_gcd
        rw [hdiv_d]
        exact orderOf_dvd_iff_pow_eq_one.mp hord_gcd

end TruthMines.ArtinPrimitiveRootsConjecture
