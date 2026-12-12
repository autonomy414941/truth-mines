import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import TruthMines.SophieGermainPrimes.Defs

/-!
# Euler–Lagrange Mersenne Divisibility and Safe-Prime Multiplicative Order Rigidity

Establishes the complete multiplicative-order dichotomy modulo safe primes `q = 2 * p + 1`
together with a self-contained Gauss–Frobenius proof in `AlgebraicClosure (ZMod (2 * p + 1))`
of the quadratic character of `2` modulo `2 * p + 1`:

1. **Safe-Prime Unit Order Dichotomy (`orderOf_zmod_safePrime_dichotomy`)**:
   For any odd Sophie Germain prime `p`, every `a : ZMod (2 * p + 1)` with `a ≠ 0`, `a ≠ 1`,
   and `a ≠ -1` has multiplicative order `p` or `2 * p`, and satisfies `a ^ p = 1 ∨ a ^ p = -1`.
2. **Gauss–Frobenius Eighth-Root Law (`pow_2_eq_in_zmod_safePrime`)**:
   Using `ζ ∈ AlgebraicClosure (ZMod (2 * p + 1))` with `ζ^4 = -1` (so `(ζ + ζ⁻¹)^2 = 2`),
   proves `(2 : ZMod (2 * p + 1)) ^ p = 1` when `p % 4 = 3` and `(2 : ZMod (2 * p + 1)) ^ p = -1`
   when `p % 4 = 1`.
3. **Euler–Lagrange Composite Mersenne Theorem
   (`safePrime_dvd_mersenne_of_mod_4_eq_3`,
    `not_prime_mersenne_of_sophieGermain_mod_4_eq_3`)**:
   Whenever `p > 3` is a Sophie Germain prime with `p % 4 = 3`, `(2 * p + 1) ∣ (2 ^ p - 1)` and
   `2 ^ p - 1` is strictly composite.
4. **Artin Primitive Root Theorem on the `p ≡ 1 (mod 4)` Safe-Prime Family
   (`orderOf_2_eq_2_mul_of_sophieGermain_mod_4_eq_1`)**:
   Whenever `p` is a Sophie Germain prime with `p % 4 = 1`, `2` has full multiplicative order
   `2 * p` in `ZMod (2 * p + 1)` (hence generates `(ZMod (2 * p + 1))ˣ`) and
   `(2 * p + 1) ∣ (2 ^ p + 1)`.
-/

set_option autoImplicit false

namespace TruthMines.SophieGermainPrimes

/-! ## Section 1: Multiplicative Order Dichotomy Modulo Safe Primes -/

/-- Every non-zero element `a : ZMod (2 * p + 1)` for prime `2 * p + 1` satisfies
`a ^ p = 1 ∨ a ^ p = -1`. -/
theorem pow_eq_one_or_neg_one_in_zmod_safePrime {p : ℕ}
    (hsafe : Nat.Prime (2 * p + 1)) {a : ZMod (2 * p + 1)} (ha : a ≠ 0) :
    a ^ p = 1 ∨ a ^ p = -1 := by
  have : Fact (Nat.Prime (2 * p + 1)) := ⟨hsafe⟩
  have hfermat : a ^ (2 * p) = 1 := by
    have hcard := ZMod.pow_card_sub_one_eq_one ha
    simpa using hcard
  have hsq : (a ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm p 2]
    exact hfermat
  exact sq_eq_one_iff.mp hsq

/-- **Safe-Prime Multiplicative Order Dichotomy**:
For any odd Sophie Germain prime `p` (`3 ≤ p`), every `a : ZMod (2 * p + 1)` with
`a ≠ 0`, `a ≠ 1`, and `a ≠ -1` satisfies `orderOf a = p ∨ orderOf a = 2 * p`. -/
theorem orderOf_zmod_safePrime_dichotomy {p : ℕ}
    (hsg : IsSophieGermainPrime p) (_hp_odd : 3 ≤ p)
    {a : ZMod (2 * p + 1)} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham1 : a ≠ -1) :
    orderOf a = p ∨ orderOf a = 2 * p := by
  rcases hsg with ⟨hp, hsafe⟩
  have : Fact (Nat.Prime (2 * p + 1)) := ⟨hsafe⟩
  have hdvd : orderOf a ∣ 2 * p := by
    have h := ZMod.orderOf_dvd_card_sub_one ha0
    simpa using h
  have hnot_one : orderOf a ≠ 1 := fun h1 => ha1 (orderOf_eq_one_iff.mp h1)
  have hnot_two : orderOf a ≠ 2 := by
    intro h2
    have hsq1 : a ^ 2 = 1 := by
      have h := pow_orderOf_eq_one a
      rwa [h2] at h
    rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
    · exact ha1 hpos
    · exact ham1 hneg
  have hdvd_prod : orderOf a ∣ 2 * p := hdvd
  by_cases hpdvd : p ∣ orderOf a
  · rcases hdvd_prod with ⟨k, hk⟩
    rcases hpdvd with ⟨t, ht⟩
    have htk : p * (t * k) = p * 2 := by
      calc p * (t * k) = (p * t) * k := by ring
        _ = orderOf a * k := by rw [← ht]
        _ = 2 * p := hk.symm
        _ = p * 2 := mul_comm 2 p
    have htk_eq : t * k = 2 := Nat.eq_of_mul_eq_mul_left hp.pos htk
    have ht_dvd : t ∣ 2 := ⟨k, htk_eq.symm⟩
    have ht_le : t ≤ 2 := Nat.le_of_dvd (by decide) ht_dvd
    have ht_pos : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd (by decide)
    have ht_cases : t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl
    · left; rw [ht, mul_one]
    · right; rw [ht, mul_comm]
  · exfalso
    have hcop_ord_p : Nat.Coprime (orderOf a) p :=
      (hp.coprime_iff_not_dvd.mpr hpdvd).symm
    have hdvd2 : orderOf a ∣ 2 := hcop_ord_p.dvd_of_dvd_mul_right hdvd_prod
    have hle2 : orderOf a ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hge1 : 1 ≤ orderOf a := Nat.pos_of_dvd_of_pos hdvd2 (by decide)
    omega

/-! ## Section 2: Gauss–Frobenius Eighth-Root Evaluation of `2 ^ p mod (2 * p + 1)` -/

/-- **Gauss–Frobenius Quadratic Character of `2` Modulo a Safe Prime**:
For every odd prime `p` (`3 ≤ p`) such that `q = 2 * p + 1` is prime:
- if `p % 4 = 3`, then `(2 : ZMod (2 * p + 1)) ^ p = 1`;
- if `p % 4 = 1`, then `(2 : ZMod (2 * p + 1)) ^ p = -1`. -/
theorem pow_2_eq_in_zmod_safePrime {p : ℕ}
    (hsg : IsSophieGermainPrime p) (hp_odd : 3 ≤ p) :
    (p % 4 = 3 → (2 : ZMod (2 * p + 1)) ^ p = 1) ∧
    (p % 4 = 1 → (2 : ZMod (2 * p + 1)) ^ p = -1) := by
  rcases hsg with ⟨_, hsafe⟩
  have : Fact (Nat.Prime (2 * p + 1)) := ⟨hsafe⟩
  let K := AlgebraicClosure (ZMod (2 * p + 1))
  let φ : ZMod (2 * p + 1) →+* K := algebraMap (ZMod (2 * p + 1)) K
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  have : CharP K (2 * p + 1) :=
    ⟨fun x => by
      rw [← map_natCast φ, map_eq_zero_iff φ hφ_inj, ZMod.natCast_eq_zero_iff]⟩
  obtain ⟨ζ, hζ4⟩ : ∃ ζ : K, ζ ^ 4 = -1 :=
    IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 4)
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 4 ≠ 0)] at hζ4
    exact one_ne_zero (neg_eq_zero.mp hζ4.symm)
  have hζ8 : ζ ^ 8 = 1 := by
    calc ζ ^ 8 = (ζ ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hζ4]
      _ = 1 := by ring
  let τ : K := ζ + ζ⁻¹
  have hτ_sq : τ ^ 2 = 2 := by
    have h1 : ζ ^ 2 * τ ^ 2 = ζ ^ 2 * 2 := by
      dsimp [τ]
      have hinv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_ne
      calc ζ ^ 2 * (ζ + ζ⁻¹) ^ 2
          = (ζ * (ζ + ζ⁻¹)) ^ 2 := by ring
        _ = (ζ ^ 2 + ζ * ζ⁻¹) ^ 2 := by ring
        _ = (ζ ^ 2 + 1) ^ 2 := by rw [hinv]
        _ = ζ ^ 4 + 2 * ζ ^ 2 + 1 := by ring
        _ = -1 + 2 * ζ ^ 2 + 1 := by rw [hζ4]
        _ = ζ ^ 2 * 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hζ_ne) h1
  have htwo_ne_K : (2 : K) ≠ 0 := by
    intro h20
    have h2z : (2 : ZMod (2 * p + 1)) = 0 := by
      apply hφ_inj
      rw [map_ofNat, map_zero]
      exact h20
    have hdvd : (2 * p + 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * p + 1)).mp (by simpa using h2z)
    have hle : 2 * p + 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hτ_ne : τ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hτ_sq
    exact htwo_ne_K hτ_sq.symm
  have hfrob : τ ^ (2 * p + 1) = ζ ^ (2 * p + 1) + (ζ⁻¹) ^ (2 * p + 1) :=
    map_add (frobenius K (2 * p + 1)) ζ ζ⁻¹
  have hτ_pow_q : τ ^ (2 * p + 1) = (2 : K) ^ p * τ := by
    rw [pow_add, pow_one, pow_mul, hτ_sq]
  constructor
  · intro hp4
    obtain ⟨k, hqk⟩ : ∃ k : ℕ, 2 * p + 1 = 8 * k + 7 := ⟨p / 4, by omega⟩
    have hζq : ζ ^ (2 * p + 1) = ζ⁻¹ := by
      calc ζ ^ (2 * p + 1) = ζ ^ (8 * k + 7) := congrArg (fun n : ℕ => ζ ^ n) hqk
        _ = (ζ ^ 8) ^ k * ζ ^ 7 := by rw [pow_add, pow_mul]
        _ = ζ ^ 7 := by rw [hζ8, one_pow, one_mul]
        _ = ζ⁻¹ := by
            apply mul_left_cancel₀ hζ_ne
            rw [mul_inv_cancel₀ hζ_ne, ← pow_succ']
            exact hζ8
    have hζinv_q : (ζ⁻¹) ^ (2 * p + 1) = ζ := by
      rw [inv_pow, hζq, inv_inv]
    have hEq : (2 : K) ^ p * τ = 1 * τ := by
      calc (2 : K) ^ p * τ = τ ^ (2 * p + 1) := hτ_pow_q.symm
        _ = ζ ^ (2 * p + 1) + (ζ⁻¹) ^ (2 * p + 1) := hfrob
        _ = ζ⁻¹ + ζ := by rw [hζq, hζinv_q]
        _ = 1 * τ := by dsimp [τ]; ring
    have h2p_K : (2 : K) ^ p = 1 := mul_right_cancel₀ hτ_ne hEq
    apply hφ_inj
    rw [map_pow, map_ofNat, map_one]
    exact h2p_K
  · intro hp4
    obtain ⟨k, hqk⟩ : ∃ k : ℕ, 2 * p + 1 = 8 * k + 3 := ⟨p / 4, by omega⟩
    have hζ3 : ζ ^ 3 = -ζ⁻¹ := by
      apply mul_left_cancel₀ hζ_ne
      have hinv : ζ * (-ζ⁻¹) = -1 := by
        calc ζ * (-ζ⁻¹) = -(ζ * ζ⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hζ_ne]
      rw [hinv, ← pow_succ', hζ4]
    have hζq : ζ ^ (2 * p + 1) = -ζ⁻¹ := by
      calc ζ ^ (2 * p + 1) = ζ ^ (8 * k + 3) := congrArg (fun n : ℕ => ζ ^ n) hqk
        _ = (ζ ^ 8) ^ k * ζ ^ 3 := by rw [pow_add, pow_mul]
        _ = -ζ⁻¹ := by rw [hζ8, one_pow, one_mul, hζ3]
    have hζinv_q : (ζ⁻¹) ^ (2 * p + 1) = -ζ := by
      rw [inv_pow, hζq, inv_neg, inv_inv]
    have hEq : (2 : K) ^ p * τ = (-1 : K) * τ := by
      calc (2 : K) ^ p * τ = τ ^ (2 * p + 1) := hτ_pow_q.symm
        _ = ζ ^ (2 * p + 1) + (ζ⁻¹) ^ (2 * p + 1) := hfrob
        _ = -ζ⁻¹ + -ζ := by rw [hζq, hζinv_q]
        _ = (-1 : K) * τ := by dsimp [τ]; ring
    have h2p_K : (2 : K) ^ p = -1 := mul_right_cancel₀ hτ_ne hEq
    apply hφ_inj
    rw [map_pow, map_ofNat, map_neg, map_one]
    exact h2p_K

/-! ## Section 3: Euler–Lagrange Mersenne Theorem and Artin Primitive-Root Corollary -/

/-- **Euler–Lagrange Mersenne Divisibility Theorem**:
For every Sophie Germain prime `p` with `p % 4 = 3`, the safe prime `2 * p + 1` divides the
Mersenne number `2 ^ p - 1`. -/
theorem safePrime_dvd_mersenne_of_mod_4_eq_3 {p : ℕ}
    (hsg : IsSophieGermainPrime p) (hp4 : p % 4 = 3) :
    (2 * p + 1) ∣ (2 ^ p - 1) := by
  have hp3 : 3 ≤ p := by omega
  have hpow1 : (2 : ZMod (2 * p + 1)) ^ p = 1 :=
    (pow_2_eq_in_zmod_safePrime hsg hp3).1 hp4
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  rw [← ZMod.natCast_eq_zero_iff]
  have hadd : ((2 ^ p - 1 : ℕ) : ZMod (2 * p + 1)) + 1 = 1 := by
    have h := congrArg (Nat.cast : ℕ → ZMod (2 * p + 1)) (Nat.sub_add_cancel hpos)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hpow1] at h
    exact h
  exact add_right_cancel (hadd.trans (zero_add 1).symm)

/-- **Euler–Lagrange Composite Mersenne Theorem**:
For every Sophie Germain prime `p > 3` with `p % 4 = 3` (such as `p = 11, 23, 83, 131, 179, …`),
the Mersenne number `2 ^ p - 1` is strictly composite (`¬ Nat.Prime (2 ^ p - 1)`). -/
theorem not_prime_mersenne_of_sophieGermain_mod_4_eq_3 {p : ℕ}
    (hsg : IsSophieGermainPrime p) (hgt : 3 < p) (hp4 : p % 4 = 3) :
    ¬ Nat.Prime (2 ^ p - 1) := by
  intro hm_prime
  have hdvd := safePrime_dvd_mersenne_of_mod_4_eq_3 hsg hp4
  have hlt : 2 * p + 1 < 2 ^ p - 1 := by
    have hp_ge : 7 ≤ p := by
      rcases hsg with ⟨hp, _⟩
      omega
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = d + 7 := ⟨p - 7, by omega⟩
    have hind : ∀ n : ℕ, 2 * (n + 7) + 2 < 2 ^ (n + 7) := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
          have hstep : 2 ^ (n + 1 + 7) = 2 * 2 ^ (n + 7) := by
            rw [show n + 1 + 7 = (n + 7) + 1 by omega, pow_succ']
          omega
    have hbound := hind d
    omega
  rcases (Nat.dvd_prime hm_prime).mp hdvd with h1 | hEq <;> omega

/-- **Artin Primitive-Root Theorem on the `p ≡ 1 (mod 4)` Safe-Prime Family**:
For every Sophie Germain prime `p` with `p % 4 = 1` (such as `p = 5, 29, 41, 53, 89, …`),
`2` has full multiplicative order `2 * p` modulo `2 * p + 1` (so `2` is a primitive root modulo
the safe prime `2 * p + 1`), and `(2 * p + 1) ∣ (2 ^ p + 1)`. -/
theorem orderOf_2_eq_2_mul_of_sophieGermain_mod_4_eq_1 {p : ℕ}
    (hsg : IsSophieGermainPrime p) (hp4 : p % 4 = 1) :
    orderOf (2 : ZMod (2 * p + 1)) = 2 * p ∧ (2 * p + 1) ∣ (2 ^ p + 1) := by
  have hp5 : 5 ≤ p := by
    rcases hsg with ⟨hp, _⟩
    have := hp.two_le
    omega
  have : Fact (Nat.Prime (2 * p + 1)) := ⟨hsg.2⟩
  have hpow_neg1 : (2 : ZMod (2 * p + 1)) ^ p = -1 :=
    (pow_2_eq_in_zmod_safePrime hsg (by omega)).2 hp4
  have hdvd_plus : (2 * p + 1) ∣ (2 ^ p + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hpow_neg1, neg_add_cancel]
  have h2_ne0 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 (2 * p + 1)).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h2_ne1 : (2 : ZMod (2 * p + 1)) ≠ 1 := by
    intro h1
    have h10 : ((1 : ℕ) : ZMod (2 * p + 1)) = 0 := by
      have h21 : ((1 : ℕ) : ZMod (2 * p + 1)) + 1 = 1 := by
        push_cast
        rwa [one_add_one_eq_two]
      exact add_right_cancel (h21.trans (zero_add 1).symm)
    have hd := (ZMod.natCast_eq_zero_iff 1 (2 * p + 1)).mp h10
    have := Nat.le_of_dvd (by decide) hd
    omega
  have h2_nem1 : (2 : ZMod (2 * p + 1)) ≠ -1 := by
    intro hm1
    have hadd : ((3 : ℕ) : ZMod (2 * p + 1)) = 0 := by
      have : (2 : ZMod (2 * p + 1)) + 1 = 0 := by rw [hm1, neg_add_cancel]
      exact_mod_cast this
    have hd := (ZMod.natCast_eq_zero_iff 3 (2 * p + 1)).mp hadd
    have := Nat.le_of_dvd (by decide) hd
    omega
  rcases orderOf_zmod_safePrime_dichotomy hsg (by omega) h2_ne0 h2_ne1 h2_nem1 with hord_p | hord_2p
  · exfalso
    have h1 : (2 : ZMod (2 * p + 1)) ^ p = 1 := by
      have h := pow_orderOf_eq_one (2 : ZMod (2 * p + 1))
      rwa [hord_p] at h
    rw [hpow_neg1] at h1
    have h2z : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by
      have : (1 : ZMod (2 * p + 1)) + 1 = 0 := by
        calc (1 : ZMod (2 * p + 1)) + 1 = -1 + 1 := by rw [h1]
          _ = 0 := neg_add_cancel 1
      exact_mod_cast this
    exact h2_ne0 (by simpa using h2z)
  · exact ⟨hord_2p, hdvd_plus⟩

end TruthMines.SophieGermainPrimes
