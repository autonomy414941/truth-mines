import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Units
import TruthMines.WieferichNumbersAndAbcBounds.WieferichNumberClassification

/-!
# Super-Fermat Rigidity, Mersenne Exclusions, and Quartic / Dyadic-Tower Theorems (`mo-470571`)

For an integer base `a ≥ 2` and modulus `M ≥ 2`, define the **super-Fermat residue**
`superFermatResidue a M := (a ^ (M - 1) - 1) % (M ^ 2)` (matching `J(M)` in MathOverflow Problem
`mo-470571` at `a = 2`), and say `M` is a **super-Fermat / Wieferich pseudoprime** in base `a`
(`IsSuperFermatNumber a M`) when `M^2 ∣ (a ^ (M - 1) - 1)`.

This module proves in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`):
1. **Universal Prime-Factor Rigidity of Super-Fermat Numbers (`isWieferichPrime_of_dvd_superFermat`)**:
   for **every** base `a ≥ 2` and **every** `M ≥ 2` coprime to `a`, if `M^2 ∣ (a ^ (M - 1) - 1)`,
   then **every** odd prime factor `p ∣ M` is a Wieferich prime in base `a`.
2. **All-Mersenne Exclusion (`mersenne_not_superFermat`, `mersennePrime_not_wieferichPrime`)**:
   for every `r ≥ 2`, `(2^r - 1)^2 ∤ (2^(2^r - 2) - 1)`; in particular no Mersenne prime is ever a
   base-`2` Wieferich prime. We also give pure-kernel (`0 native_decide`) proofs of the two known
   base-`2` Wieferich primes `1093` and `3511` (`isWieferichPrime_two_1093`,
   `isWieferichPrime_two_3511`).
3. **Quartic `n^4 + 1` Mod-8 Reduction and Infinite Dyadic-Tower Settlement (`mo-470571`)**:
   - Every odd prime factor `p ∣ (n^4 + 1)` satisfies `8 ∣ (p - 1)` (`p % 8 = 1`), so
     `(n^4 + 1)^2 ∣ (2^(n^4) - 1)` (even for composite `n^4 + 1`) forces **every** odd prime factor
     of `n^4 + 1` to be a base-`2` Wieferich prime `≡ 1 (mod 8)` (excluding both `1093 ≡ 5 (mod 8)`
     and `3511 ≡ 7 (mod 8)`).
   - For every Fermat number `F_r = 2^(2^r) + 1` with `r ≥ 2`, we derive the **exact closed form**
     `superFermatResidue 2 (2^(2^r) + 1) = (2^(2^r) + 1 - 2^(2^r - r)) * (2^(2^r) + 1)`, proving
     that no Fermat number `F_r` (`r ≥ 0`) is ever super-Fermat or Wieferich, and establishing
     both `0 < J(n^2 + 1) < J(n^4 + 1)` (Conjecture 1 of `mo-470571`) and the quadratic-scale bound
     `7 * (n^4 + 1)^2 < 8 * J(n^4 + 1) < 8 * (n^4 + 1)^2` unconditionally along the entire
     infinite even dyadic tower `n = 2^(2^m)` (`m ≥ 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.WieferichNumbersAndAbcBounds

/-! ## Super-Fermat residues and universal prime-factor rigidity -/

/-- The super-Fermat residue `J_a(M) = (a^(M - 1) - 1) mod M^2` (`mo-470571` for `a = 2`). -/
def superFermatResidue (a M : ℕ) : ℕ :=
  (a ^ (M - 1) - 1) % (M ^ 2)

/-- `M ≥ 2` coprime to `a` is a **super-Fermat number** in base `a` if `M^2 ∣ (a^(M - 1) - 1)`. -/
def IsSuperFermatNumber (a M : ℕ) : Prop :=
  2 ≤ M ∧ Nat.Coprime a M ∧ M ^ 2 ∣ a ^ (M - 1) - 1

theorem superFermatResidue_eq_zero_iff {a M : ℕ} (hM : 2 ≤ M) (hcop : Nat.Coprime a M) :
    superFermatResidue a M = 0 ↔ IsSuperFermatNumber a M := by
  unfold superFermatResidue IsSuperFermatNumber
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => ⟨hM, hcop, h⟩, fun h => h.2.2⟩

/-- **Universal Prime-Factor Rigidity of Super-Fermat Numbers** (generalizing Steuerwald–Rotkiewicz
to arbitrary base `a ≥ 2`): if `M^2 ∣ (a^(M - 1) - 1)` with `gcd(a, M) = 1`, then **every** odd
prime factor `p ∣ M` is a Wieferich prime in base `a`. -/
theorem isWieferichPrime_of_dvd_superFermat {a M p : ℕ} (ha : 2 ≤ a)
    (hM : IsSuperFermatNumber a M) (hp : Nat.Prime p) (hodd : Odd p) (hpM : p ∣ M) :
    IsWieferichPrime a p := by
  obtain ⟨hM2, hcop_aM, hMsq_dvd⟩ := hM
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  have hcop_ap : Nat.Coprime a p := hcop_aM.coprime_dvd_right hpM
  have hp2_M1 : p ^ 2 ∣ a ^ (M - 1) - 1 := dvd_trans (pow_dvd_pow_of_dvd hpM 2) hMsq_dvd
  have hp_M1 : p ∣ a ^ (M - 1) - 1 := dvd_trans (dvd_pow_self p (by norm_num)) hp2_M1
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop_ap
  have hu_val : (u : ZMod p) = (a : ZMod p) := ZMod.coe_unitOfCoprime a hcop_ap
  have hu_pow_M1 : u ^ (M - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu_val, Units.val_one]
    have hle : 1 ≤ a ^ (M - 1) := Nat.one_le_pow _ _ (by omega)
    have h0 : ((a ^ (M - 1) - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp_M1
    rwa [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
  have hu_pow_p1 : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu_val, Units.val_one]
    have ha0 : (a : ZMod p) ≠ 0 := by
      rw [← hu_val]
      exact Units.ne_zero u
    exact ZMod.pow_card_sub_one_eq_one ha0
  set d := orderOf u
  have hd_pos : 1 ≤ d := orderOf_pos u
  have hd_M1 : d ∣ M - 1 := orderOf_dvd_of_pow_eq_one hu_pow_M1
  have hd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow_p1
  have hp_ad : p ∣ a ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hle : 1 ≤ a ^ d := Nat.one_le_pow _ _ (by omega)
    have hud : (a : ZMod p) ^ d = 1 := by
      rw [← hu_val, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, hud, sub_self]
  rcases hd_M1 with ⟨k, hk⟩
  rcases hd_p1 with ⟨l, hl⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hnot_pk : ¬ p ∣ k := by
    intro hpk
    have hp_M1_div : p ∣ M - 1 := by
      rw [hk]
      exact dvd_mul_of_dvd_right hpk d
    have hp1 : p ∣ 1 := by
      have hM_eq : M = (M - 1) + 1 := by omega
      rw [hM_eq] at hpM
      exact (Nat.dvd_add_right hp_M1_div).mp hpM
    exact hp.not_dvd_one hp1
  have had_ge : 2 ≤ a ^ d := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ d := Nat.pow_le_pow_right (by omega) hd_pos
  have haM_ge : 2 ≤ a ^ (M - 1) := by
    calc 2 ≤ a ^ 1 := by simp [ha]
      _ ≤ a ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hval_eq : padicValNat p (a ^ (M - 1) - 1) = padicValNat p (a ^ d - 1) := by
    rw [hk, pow_mul, padicValNat_pow_sub_one_odd hp hodd had_ge hp_ad hk_pos,
      padicValNat.eq_zero_of_not_dvd hnot_pk, add_zero]
  have hval_ge2 : 2 ≤ padicValNat p (a ^ d - 1) := by
    rw [← hval_eq]
    exact (padicValNat_dvd_iff_le (by omega)).mp hp2_M1
  have hp2_ad : p ^ 2 ∣ a ^ d - 1 := (padicValNat_dvd_iff_le (by omega)).mpr hval_ge2
  have had_p1 : a ^ d - 1 ∣ a ^ (p - 1) - 1 := by
    rw [hl, pow_mul, ← geom_sum_mul_sub_one (a ^ d) l (by omega)]
    exact dvd_mul_left _ _
  exact ⟨hp, hodd, hcop_ap, dvd_trans hp2_ad had_p1⟩

/-! ## All-Mersenne Exclusion and Pure-Kernel Known Wieferich Primes (`1093`, `3511`) -/

private lemma two_pow_sub_one_dvd_imp_dvd {r m : ℕ} (hr : 1 ≤ r)
    (hdvd : (2 ^ r - 1) ∣ (2 ^ m - 1)) : r ∣ m := by
  have hdiv : r * (m / r) + m % r = m := Nat.div_add_mod m r
  set q := m / r
  set rem := m % r
  have hrem_lt : rem < r := Nat.mod_lt m hr
  have hsplit : 2 ^ m - 1 = 2 ^ rem * ((2 ^ r) ^ q - 1) + (2 ^ rem - 1) := by
    conv_lhs => rw [← hdiv, pow_add, pow_mul]
    have h1 : 1 ≤ (2 ^ r) ^ q := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))
    have h2 : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 1 ≤ (2 ^ r) ^ q * 2 ^ rem := Nat.mul_pos h1 h2
    zify [h1, h2, h3]
    ring
  have hdvd_first : (2 ^ r - 1) ∣ 2 ^ rem * ((2 ^ r) ^ q - 1) := by
    refine dvd_mul_of_dvd_right ?_ _
    rw [← geom_sum_mul_sub_one (2 ^ r) q (Nat.one_le_pow _ _ (by norm_num))]
    exact dvd_mul_left _ _
  rw [hsplit] at hdvd
  have hdvd_rem : (2 ^ r - 1) ∣ (2 ^ rem - 1) := (Nat.dvd_add_right hdvd_first).mp hdvd
  by_cases hrem0 : rem = 0
  · exact Nat.dvd_of_mod_eq_zero hrem0
  · have hrem_pos : 0 < 2 ^ rem - 1 := by
      have hge2 : 2 ≤ 2 ^ rem := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ rem := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpow_lt : 2 ^ rem < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) hrem_lt
    have hsub_lt : 2 ^ rem - 1 < 2 ^ r - 1 := by omega
    exact False.elim (Nat.not_dvd_of_pos_of_lt hrem_pos hsub_lt hdvd_rem)

private lemma add_one_pow_sub_one_mod_sq (M s : ℕ) :
    ∃ t : ℕ, (M + 1) ^ s - 1 = s * M + t * M ^ 2 := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨s + t * (M + 1), ?_⟩
    have hge1 : 1 ≤ (M + 1) ^ s := Nat.one_le_pow _ _ (by omega)
    have hstep : (M + 1) ^ (s + 1) - 1 = ((M + 1) ^ s - 1) * (M + 1) + M := by
      rw [pow_succ]
      have hge2 : 1 ≤ (M + 1) ^ s * (M + 1) := Nat.mul_pos hge1 (by omega)
      zify [hge1, hge2]
      ring
    rw [hstep, ht]
    ring

/-- **All-Mersenne Super-Fermat Exclusion**: for every `r ≥ 2`, the Mersenne number `M = 2^r - 1`
(prime or composite) never satisfies `M^2 ∣ (2^(M - 1) - 1)`. -/
theorem mersenne_not_superFermat {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsSuperFermatNumber 2 (2 ^ r - 1) := by
  intro ⟨_, _, hdvd⟩
  set M := 2 ^ r - 1
  have hr_pow : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hM_ge : 3 ≤ M := by omega
  have hM_dvd : M ∣ 2 ^ (M - 1) - 1 := dvd_trans (dvd_pow_self M (by norm_num)) hdvd
  have hr_dvd : r ∣ M - 1 := two_pow_sub_one_dvd_imp_dvd (by omega) hM_dvd
  rcases hr_dvd with ⟨s, hs⟩
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, mul_zero] at hs
    omega
  have hs_lt_M : s < M := by
    have h2s : 2 * s ≤ r * s := Nat.mul_le_mul_right s hr
    omega
  have hM1_eq : M + 1 = 2 ^ r := by omega
  obtain ⟨t, ht⟩ := add_one_pow_sub_one_mod_sq M s
  have hexp : 2 ^ (M - 1) - 1 = s * M + t * M ^ 2 := by
    rw [hs, pow_mul, ← hM1_eq, ht]
  rw [hexp] at hdvd
  have hM2_sM : M ^ 2 ∣ s * M := (Nat.dvd_add_left ⟨t, by ring⟩).mp hdvd
  rw [sq] at hM2_sM
  have hM_dvd_s : M ∣ s := Nat.dvd_of_mul_dvd_mul_right (by omega) hM2_sM
  exact Nat.not_dvd_of_pos_of_lt hs_pos hs_lt_M hM_dvd_s

/-- **No Mersenne Prime Is a Base-`2` Wieferich Prime**: for every `r ≥ 2`, `2^r - 1` is not a
base-`2` Wieferich prime. -/
theorem mersennePrime_not_wieferichPrime {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsWieferichPrime 2 (2 ^ r - 1) := by
  intro ⟨hp, _, hcop, hdvd⟩
  exact mersenne_not_superFermat hr ⟨hp.two_le, hcop, hdvd⟩

/-- Pure-kernel (`0 native_decide`) certification that `1093` is a base-`2` Wieferich prime. -/
theorem isWieferichPrime_two_1093 : IsWieferichPrime 2 1093 := by
  refine ⟨by norm_num, ⟨546, by ring⟩, by norm_num, ?_⟩
  have h91 : (2 ^ 91) % (1093 ^ 2) = 823592 := by norm_num
  have h273 : (2 ^ (91 * 3)) % (1093 ^ 2) = 371057 := by
    rw [pow_mul, Nat.pow_mod, h91]
    norm_num
  have h1092 : (2 : ℕ) ^ 1092 % (1093 ^ 2) = 1 := by
    rw [show (1092 : ℕ) = (91 * 3) * 4 by norm_num, pow_mul, Nat.pow_mod, h273]
    norm_num
  have hdiv := Nat.div_add_mod (2 ^ 1092) (1093 ^ 2)
  exact ⟨2 ^ 1092 / 1093 ^ 2, by omega⟩

/-- Pure-kernel (`0 native_decide`) certification that `3511` is a base-`2` Wieferich prime. -/
theorem isWieferichPrime_two_3511 : IsWieferichPrime 2 3511 := by
  refine ⟨by norm_num, ⟨1755, by ring⟩, by norm_num, ?_⟩
  have h65 : (2 ^ 65) % (3511 ^ 2) = 6493804 := by norm_num
  have h585 : (2 ^ (65 * 9)) % (3511 ^ 2) = 994369 := by
    rw [pow_mul, Nat.pow_mod, h65]
    norm_num
  have h3510 : (2 : ℕ) ^ 3510 % (3511 ^ 2) = 1 := by
    rw [show (3510 : ℕ) = (65 * 9) * 6 by norm_num, pow_mul, Nat.pow_mod, h585]
    norm_num
  have hdiv := Nat.div_add_mod (2 ^ 3510) (3511 ^ 2)
  exact ⟨2 ^ 3510 / 3511 ^ 2, by omega⟩

/-! ## Quartic `n^4 + 1` Mod-8 Rigidity and Infinite Dyadic-Tower Settlement (`mo-470571`) -/

/-- Every odd prime factor `p` of `n^4 + 1` satisfies `8 ∣ (p - 1)` (`p % 8 = 1`). -/
theorem quartic_add_one_prime_factor_mod_eight {n p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hdvd : p ∣ n ^ 4 + 1) : 8 ∣ p - 1 ∧ p % 8 = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp3 : 3 ≤ p := prime_ge_three_of_odd hp hodd
  have hcast0 : ((n ^ 4 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hcast0
  have hn4 : (n : ZMod p) ^ 4 = -1 := eq_neg_of_add_eq_zero_left hcast0
  have hn0 : (n : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hn4
    norm_num at hn4
  let u : (ZMod p)ˣ := Units.mk0 (n : ZMod p) hn0
  have hu4_val : ((u ^ 4 : (ZMod p)ˣ) : ZMod p) = -1 := by
    rw [Units.val_pow_eq_pow_val]
    exact hn4
  have hu4_ne : u ^ 4 ≠ 1 := by
    intro h1
    have hval := congrArg Units.val h1
    rw [hu4_val, Units.val_one] at hval
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      have hsum : (-1 : ZMod p) + 1 = 1 + 1 := congrArg (· + 1) hval
      simpa [ (by norm_num : (1 : ZMod p) + 1 = ((2 : ℕ) : ZMod p)) ] using hsum.symm
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
    omega
  have hu8_eq : u ^ 8 = 1 := by
    apply Units.ext
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, Units.val_pow_eq_pow_val, hu4_val]
    norm_num
  have hd8 : orderOf u ∣ 8 := orderOf_dvd_of_pow_eq_one hu8_eq
  have hnot_d4 : ¬ orderOf u ∣ 4 := by
    intro hd4
    exact hu4_ne (orderOf_dvd_iff_pow_eq_one.mp hd4)
  have hord_eq : orderOf u = 8 := by
    have hle : orderOf u ≤ 8 := Nat.le_of_dvd (by norm_num) hd8
    have hpos : 1 ≤ orderOf u := orderOf_pos u
    interval_cases h : orderOf u <;> omega
  have hu_p1 : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact ZMod.pow_card_sub_one_eq_one hn0
  have h8_dvd : 8 ∣ p - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hu_p1
  refine ⟨h8_dvd, ?_⟩
  rcases h8_dvd with ⟨k, hk⟩
  omega

/-- **Quartic `n^4 + 1` Super-Fermat Reduction (`mo-470571`)**: for every `n ≥ 1`, if
`(n^4 + 1)^2 ∣ (2^(n^4) - 1)`, then every odd prime factor `p ∣ (n^4 + 1)` is a base-`2`
Wieferich prime satisfying `p % 8 = 1` (ruling out `1093 % 8 = 5` and `3511 % 8 = 7`). -/
theorem quartic_add_one_superFermat_imp_mod_eight_wieferich {n p : ℕ} (hn : 1 ≤ n)
    (hodd_n4 : Odd (n ^ 4 + 1)) (hdvd_sf : (n ^ 4 + 1) ^ 2 ∣ 2 ^ (n ^ 4) - 1)
    (hp : Nat.Prime p) (hp_dvd : p ∣ n ^ 4 + 1) :
    IsWieferichPrime 2 p ∧ p % 8 = 1 := by
  have hodd_p : Odd p := odd_of_dvd_odd hodd_n4 hp_dvd
  have hcop : Nat.Coprime 2 (n ^ 4 + 1) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rcases hodd_n4 with ⟨k, hk⟩; omega)
  have hM2 : 2 ≤ n ^ 4 + 1 := by
    have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
    omega
  have hsf : IsSuperFermatNumber 2 (n ^ 4 + 1) := ⟨hM2, hcop, by simpa using hdvd_sf⟩
  exact ⟨isWieferichPrime_of_dvd_superFermat (by norm_num) hsf hp hodd_p hp_dvd,
    (quartic_add_one_prime_factor_mod_eight hp hodd_p hp_dvd).2⟩

private lemma sq_sub_two_pow_sub_one_int (F : ℤ) (s : ℕ) :
    ∃ t : ℤ, (F ^ 2 - 2 * F + 1) ^ s - 1 = -2 * (s : ℤ) * F + t * F ^ 2 := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨1 + 4 * (s : ℤ) - 2 * (s : ℤ) * F + t * (F ^ 2 - 2 * F + 1), ?_⟩
    have hstep : (F ^ 2 - 2 * F + 1) ^ (s + 1) - 1 =
        ((F ^ 2 - 2 * F + 1) ^ s - 1) * (F ^ 2 - 2 * F + 1) + (F ^ 2 - 2 * F) := by
      rw [pow_succ]
      ring
    rw [hstep, ht]
    push_cast
    ring

private lemma nat_mod_eq_of_int_linear {A B R : ℕ} (hRB : R < B)
    (hlin : ∃ k : ℤ, (A : ℤ) = (R : ℤ) + (B : ℤ) * k) : A % B = R := by
  rcases hlin with ⟨k, hk⟩
  have hmod_int : ((A % B : ℕ) : ℤ) = (R : ℤ) := by
    rw [Int.natCast_emod, hk, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hRB)]
  exact Int.ofNat.inj hmod_int

private lemma add_one_le_two_pow : ∀ r : ℕ, r + 1 ≤ 2 ^ r
  | 0 => by norm_num
  | r + 1 => by
    have ih := add_one_le_two_pow r
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    rw [pow_succ]
    omega

/-- **Exact Closed Form for Fermat-Number Super-Fermat Residues**: for every `r ≥ 2`, setting
`F_r = 2^(2^r) + 1`,
`superFermatResidue 2 (2^(2^r) + 1) = (2^(2^r) + 1 - 2^(2^r - r)) * (2^(2^r) + 1)`. -/
theorem fermatNumber_superFermatResidue_exact {r : ℕ} (hr : 2 ≤ r) :
    superFermatResidue 2 (2 ^ (2 ^ r) + 1) =
      (2 ^ (2 ^ r) + 1 - 2 ^ (2 ^ r - r)) * (2 ^ (2 ^ r) + 1) := by
  unfold superFermatResidue
  set L := 2 ^ r
  set F := 2 ^ L + 1
  have hr_le : r + 1 ≤ L := by
    obtain ⟨d, rfl⟩ : ∃ d, r = d + 2 := ⟨r - 2, by omega⟩
    have h1 := add_one_le_two_pow d
    have hpow : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
    dsimp [L]
    omega
  set s := 2 ^ (L - r - 1)
  set Q := 2 ^ (L - r)
  have hQ_eq : Q = 2 * s := by
    change 2 ^ (L - r) = 2 * 2 ^ (L - r - 1)
    have hexp : L - r = (L - r - 1) + 1 := by omega
    nth_rw 1 [hexp]
    rw [pow_succ']
  have hL_eq : L = (r + 1) + (L - r - 1) := by omega
  have h2L_mul : 2 * L * s = 2 ^ L := by
    dsimp [s]
    have h2L : 2 * L = 2 ^ (r + 1) := by
      dsimp [L]
      rw [pow_succ']
    rw [h2L, ← pow_add, ← hL_eq]
  have hQ_lt_F : Q < F := by
    dsimp [Q, F]
    have hlt : L - r < L := by omega
    have hpow_lt : 2 ^ (L - r) < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow _ _ (by norm_num)
  set R := (F - Q) * F
  have hR_lt : R < F ^ 2 := by
    dsimp [R]
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by dsimp [F]; omega)
  apply nat_mod_eq_of_int_linear hR_lt
  have hF1 : F - 1 = 2 ^ L := rfl
  rw [hF1, ← h2L_mul, pow_mul]
  have hbase_int : ((2 ^ (2 * L) : ℕ) : ℤ) = (F : ℤ) ^ 2 - 2 * (F : ℤ) + 1 := by
    have h2L_sq : 2 ^ (2 * L) = (2 ^ L) ^ 2 := by rw [mul_comm 2 L, pow_mul]
    rw [h2L_sq]
    have hFL : (2 ^ L : ℤ) = (F : ℤ) - 1 := by
      dsimp [F]
      ring
    push_cast
    rw [hFL]
    ring
  have hpow_ge1 : 1 ≤ (2 ^ (2 * L)) ^ s :=
    Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))
  rw [Nat.cast_sub hpow_ge1, Nat.cast_pow, Nat.cast_one, hbase_int]
  obtain ⟨t, ht⟩ := sq_sub_two_pow_sub_one_int (F : ℤ) s
  rw [ht]
  refine ⟨t - 1, ?_⟩
  have hR_int : (R : ℤ) = ((F : ℤ) - (Q : ℤ)) * (F : ℤ) := by
    rw [show R = (F - Q) * F from rfl, Nat.cast_mul, Nat.cast_sub (le_of_lt hQ_lt_F)]
  rw [hR_int, hQ_eq]
  push_cast
  ring

/-- **All Fermat Numbers `F_r = 2^(2^r) + 1` (`r ≥ 0`) Are Non-Super-Fermat and Non-Wieferich**:
`superFermatResidue 2 (2^(2^r) + 1) > 0` for every `r : ℕ`. -/
theorem fermatNumber_superFermatResidue_pos (r : ℕ) :
    0 < superFermatResidue 2 (2 ^ (2 ^ r) + 1) := by
  by_cases hr : r < 2
  · interval_cases r <;> norm_num [superFermatResidue]
  · push Not at hr
    rw [fermatNumber_superFermatResidue_exact hr]
    have hlt : 2 ^ r - r < 2 ^ r := by
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      omega
    have hpow_lt : 2 ^ (2 ^ r - r) < 2 ^ (2 ^ r) := Nat.pow_lt_pow_right (by norm_num) hlt
    exact Nat.mul_pos (by omega) (by positivity)

theorem fermatPrime_not_wieferichPrime (r : ℕ) :
    ¬ IsWieferichPrime 2 (2 ^ (2 ^ r) + 1) := by
  intro ⟨hp, _, hcop, hdvd⟩
  have hpos := fermatNumber_superFermatResidue_pos r
  have hzero : superFermatResidue 2 (2 ^ (2 ^ r) + 1) = 0 :=
    (superFermatResidue_eq_zero_iff hp.two_le hcop).mpr ⟨hp.two_le, hcop, hdvd⟩
  omega

/-- **Unconditional Proof of `mo-470571` Conjecture 1 and Quadratic-Scale Growth Along the
Infinite Even Dyadic Tower `n = 2^(2^m)` (`m ≥ 1`)**:
for every `m ≥ 1` and `n = 2^(2^m)`, `Even n`,
`0 < superFermatResidue 2 (n^2 + 1) < superFermatResidue 2 (n^4 + 1)`, and
`7 * (n^4 + 1)^2 < 8 * superFermatResidue 2 (n^4 + 1) ∧
 superFermatResidue 2 (n^4 + 1) < (n^4 + 1)^2`. -/
theorem dyadic_quartic_conjecture_one_and_scale {m : ℕ} (hm : 1 ≤ m) :
    let n := 2 ^ (2 ^ m)
    Even n ∧
    0 < superFermatResidue 2 (n ^ 2 + 1) ∧
    superFermatResidue 2 (n ^ 2 + 1) < superFermatResidue 2 (n ^ 4 + 1) ∧
    7 * (n ^ 4 + 1) ^ 2 < 8 * superFermatResidue 2 (n ^ 4 + 1) ∧
    superFermatResidue 2 (n ^ 4 + 1) < (n ^ 4 + 1) ^ 2 := by
  intro n
  have hkm : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have heven : Even n := by
    dsimp [n]
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ m = t + 1 := ⟨2 ^ m - 1, by omega⟩
    rw [ht, pow_succ']
    exact even_two_mul _
  have hn2_eq : n ^ 2 + 1 = 2 ^ (2 ^ (m + 1)) + 1 := by
    dsimp [n]
    rw [← pow_mul, mul_comm (2 ^ m) 2, ← pow_succ']
  have hn4_eq : n ^ 4 + 1 = 2 ^ (2 ^ (m + 2)) + 1 := by
    dsimp [n]
    have h4 : 2 ^ m * 4 = 2 ^ (m + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    rw [← pow_mul, h4]
  have hpos2 : 0 < superFermatResidue 2 (n ^ 2 + 1) := by
    rw [hn2_eq]
    exact fermatNumber_superFermatResidue_pos (m + 1)
  have hj2_lt_sq : superFermatResidue 2 (n ^ 2 + 1) < (n ^ 2 + 1) ^ 2 := by
    unfold superFermatResidue
    exact Nat.mod_lt _ (by positivity)
  have hm2 : 3 ≤ m + 2 := by omega
  set L4 := 2 ^ (m + 2)
  set F4 := 2 ^ L4 + 1
  set Q4 := 2 ^ (L4 - (m + 2))
  have hj4_exact : superFermatResidue 2 (n ^ 4 + 1) = (F4 - Q4) * F4 := by
    rw [hn4_eq]
    exact fermatNumber_superFermatResidue_exact (by omega : 2 ≤ m + 2)
  have h8Q4 : 8 * Q4 ≤ 2 ^ L4 := by
    dsimp [Q4]
    have h8 : 8 * 2 ^ (L4 - (m + 2)) = 2 ^ (3 + (L4 - (m + 2))) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    rw [h8]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hL4_ge : m + 2 < L4 := by
      dsimp [L4]
      have h1 := add_one_le_two_pow (m + 1)
      rw [pow_succ]
      have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    omega
  have hQ4_pos : 1 ≤ Q4 := Nat.one_le_pow _ _ (by norm_num)
  have hQ4_lt_F4 : Q4 < F4 := by dsimp [F4]; omega
  have h78 : 7 * (n ^ 4 + 1) ^ 2 < 8 * superFermatResidue 2 (n ^ 4 + 1) := by
    rw [hj4_exact, hn4_eq]
    have hF4_def : F4 = 2 ^ L4 + 1 := rfl
    zify [le_of_lt hQ4_lt_F4]
    have h8Q_int : 8 * (Q4 : ℤ) < (F4 : ℤ) := by omega
    have hF4_pos : (0 : ℤ) < (F4 : ℤ) := by positivity
    nlinarith
  have hj4_lt_sq : superFermatResidue 2 (n ^ 4 + 1) < (n ^ 4 + 1) ^ 2 := by
    unfold superFermatResidue
    exact Nat.mod_lt _ (by positivity)
  have hn_ge4 : 4 ≤ n := by
    dsimp [n]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by norm_num) hkm
  have hsq2_le_78 : 8 * (n ^ 2 + 1) ^ 2 ≤ 7 * (n ^ 4 + 1) ^ 2 := by
    have hn2_ge16 : 16 ≤ n ^ 2 := by nlinarith
    have hn4_sq : n ^ 4 = (n ^ 2) ^ 2 := by ring
    rw [hn4_sq]
    nlinarith
  have hj2_lt_j4 : superFermatResidue 2 (n ^ 2 + 1) < superFermatResidue 2 (n ^ 4 + 1) := by
    nlinarith
  exact ⟨heven, hpos2, hj2_lt_j4, h78, hj4_lt_sq⟩

end TruthMines.WieferichNumbersAndAbcBounds
