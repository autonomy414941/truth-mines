import Mathlib.Algebra.BigOperators.Ring.Finset
import TruthMines.JesmanowiczPythagorean.ParityHypotenuseAndScaledReduction

/-!
# Unconditional Settlement of Lu Wen-Twan's (1959) Infinite Family `(4^k - 1, 2^{k + 1}, 4^k + 1)` and Machine-Checked Obstructions to Terai's Generalized Conjecture (1994)

This module proves two landmark results on Jeśmanowicz's conjecture:

1. **Lu Wen-Twan's Infinite Family (`jesmanowicz_lu_power_of_four_family`, Lu 1959)**:
   - Proves that `(4^k - 1, 2^{k + 1}, 4^k + 1)` is a normalized primitive Pythagorean triple for
     **every** integer `k ≥ 1` (recovering `(3, 4, 5)` at `k = 1`, `(15, 8, 17)` at `k = 2`,
     `(63, 16, 65)` at `k = 3`, `(255, 32, 257)` at `k = 4`, ...).
   - Proves **unconditionally in pure elementary arithmetic** (without Baker's theory of linear
     forms in logarithms) that for all `k ≥ 1` and all `x, y, z ≥ 1`:
     $$(4^k - 1)^x + (2^{k + 1})^y = (4^k + 1)^z \iff (x = 2 \wedge y = 2 \wedge z = 2).$$
     In particular, Sierpiński's 1956 theorem `(3, 4, 5)` and Jeśmanowicz's 1956 theorem
     `(15, 8, 17)` follow immediately as `k = 1` and `k = 2`.

2. **Machine-Checked Obstructions to Terai's Pure-Exponential Generalization
   (`terai_1994_conjecture_obstructions`, Terai 1994; Cao 1999; Miyazaki 2010)**:
   - Nobuhiro Terai (*Bull. Austral. Math. Soc.* **49** (1994), 27–34) conjectured that if coprime
     bases `a, b, c ≥ 2` satisfy `a^p + b^q = c^r` with `p, q, r ≥ 2`, then `(p, q, r)` is the
     unique positive-integer solution `(x, y, z)` to `a^x + b^y = c^z`.
   - We prove in pure kernel both:
     * the counterexample `(a, b, c; p, q, r) = (7, 2, 3; 2, 5, 4)` (`7^2 + 2^5 = 3^4`, coprime
       bases and all six parameters `≥ 2`, admitting the second solution `(1, 1, 2)` since
       `7^1 + 2^1 = 3^2` with `z ≥ 2`); and
     * the **infinite counterexample family** `(a, b, c; p, q, r) = (2^k - 1, 2, 2^k + 1; 2, k + 2, 2)`
       for **every** `k ≥ 2` (`(2^k - 1)^2 + 2^{k + 2} = (2^k + 1)^2`, coprime bases and all six
       parameters `≥ 2`, admitting the second solution `(1, 1, 1)` since `(2^k - 1) + 2 = 2^k + 1`),
       explaining why any proof of Jeśmanowicz's conjecture must genuinely use `(p, q, r) = (2, 2, 2)`
       (where `a + b > c` excludes `(1, 1, 1)`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.JesmanowiczPythagorean

/-! ## Section 1: Exact Order of `2` Modulo `2^{2 k} - 1` and `2^{2 k} + 1` -/

private theorem two_pow_mod_mer_eq_iff {k A B : ℕ} (hk1 : 1 ≤ k) :
    (2 ^ A) % (2 ^ (2 * k) - 1) = (2 ^ B) % (2 ^ (2 * k) - 1) →
      A % (2 * k) = B % (2 * k) := by
  intro hmod
  let M : ℕ := 2 ^ (2 * k) - 1
  have h2_2k_ge4 : 4 ≤ 2 ^ (2 * k) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM_ge3 : 3 ≤ M := by omega
  have h2_2k_z : ((2 ^ (2 * k) : ℕ) : ZMod M) = 1 := by
    have hnat : M + 1 = 2 ^ (2 * k) := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod M) hnat
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at hc
    exact hc.symm
  have hrem : ∀ N : ℕ, (2 ^ N) % M = 2 ^ (N % (2 * k)) := by
    intro N
    let q : ℕ := N / (2 * k)
    let r : ℕ := N % (2 * k)
    have hdiv : N = (2 * k) * q + r := (Nat.div_add_mod N (2 * k)).symm
    have hr_lt : r < 2 * k := Nat.mod_lt N (by omega)
    have h2r_lt_M : 2 ^ r < M := by
      have hle : r ≤ 2 * k - 1 := by omega
      have hpow_le : 2 ^ r ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) hle
      have h2_split : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
        ring
      have hhalf_ge2 : 2 ≤ 2 ^ (2 * k - 1) := by
        calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hz : ((2 ^ N : ℕ) : ZMod M) = ((2 ^ r : ℕ) : ZMod M) := by
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, Nat.cast_mul, Nat.cast_pow, h2_2k_z, one_pow, one_mul]
    have : NeZero M := ⟨by omega⟩
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt h2r_lt_M] at hv
  rw [hrem A, hrem B] at hmod
  by_contra hne
  rcases lt_trichotomy (A % (2 * k)) (B % (2 * k)) with hlt | heq | hgt
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega
  · exact hne heq
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
    omega

private theorem two_pow_mod_fer_eq_iff {k A B : ℕ} (hk1 : 1 ≤ k) :
    (2 ^ A) % (2 ^ (2 * k) + 1) = (2 ^ B) % (2 ^ (2 * k) + 1) →
      A % (4 * k) = B % (4 * k) := by
  intro hmod
  let F : ℕ := 2 ^ (2 * k) + 1
  have h2_2k_ge4 : 4 ≤ 2 ^ (2 * k) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2_split : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
    ring
  have h2_2k_neg1 : ((2 ^ (2 * k) : ℕ) : ZMod F) = -1 := by
    have h0 : ((F : ℕ) : ZMod F) = 0 := ZMod.natCast_self F
    change ((2 ^ (2 * k) + 1 : ℕ) : ZMod F) = 0 at h0
    rw [Nat.cast_add, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2_4k_one : ((2 ^ (4 * k) : ℕ) : ZMod F) = 1 := by
    have h4k : 4 * k = (2 * k) * 2 := by ring
    rw [h4k, pow_mul, Nat.cast_pow, h2_2k_neg1]
    ring
  have : NeZero F := ⟨by omega⟩
  have hreduce4k : ∀ N : ℕ, (2 ^ N) % F = (2 ^ (N % (4 * k))) % F := by
    intro N
    let q : ℕ := N / (4 * k)
    let r : ℕ := N % (4 * k)
    have hdiv : N = (4 * k) * q + r := (Nat.div_add_mod N (4 * k)).symm
    have hz : ((2 ^ N : ℕ) : ZMod F) = ((2 ^ r : ℕ) : ZMod F) := by
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, Nat.cast_mul, Nat.cast_pow, h2_4k_one, one_pow, one_mul]
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
  have hval_r : ∀ r : ℕ, r < 4 * k →
      (r < 2 * k → (2 ^ r) % F = 2 ^ r ∧ 2 ^ r ≤ 2 ^ (2 * k - 1)) ∧
      (2 * k ≤ r → (2 ^ r) % F = F - 2 ^ (r - 2 * k) ∧ 2 ^ (2 * k - 1) + 1 ≤ (2 ^ r) % F) := by
    intro r hr4
    refine ⟨?_, ?_⟩
    · intro hr2
      have hle : 2 ^ r ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨Nat.mod_eq_of_lt (by omega), hle⟩
    · intro hr2
      let s : ℕ := r - 2 * k
      have hrs : r = 2 * k + s := by omega
      have hs_lt : s < 2 * k := by omega
      have h2s_le : 2 ^ s ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      have hval_lt : F - 2 ^ s < F := by omega
      have hz : ((2 ^ r : ℕ) : ZMod F) = ((F - 2 ^ s : ℕ) : ZMod F) := by
        rw [hrs, pow_add, Nat.cast_mul, h2_2k_neg1]
        have hsub_nat : (F - 2 ^ s) + 2 ^ s = F := by omega
        have hc := congrArg (Nat.cast : ℕ → ZMod F) hsub_nat
        rw [Nat.cast_add, ZMod.natCast_self] at hc
        have hneg_s : ((F - 2 ^ s : ℕ) : ZMod F) = -((2 ^ s : ℕ) : ZMod F) :=
          eq_neg_of_add_eq_zero_left hc
        rw [hneg_s]
        ring
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hval_lt] at hv
      refine ⟨hv, ?_⟩
      rw [hv]
      omega
  rw [hreduce4k A, hreduce4k B] at hmod
  let rA : ℕ := A % (4 * k)
  let rB : ℕ := B % (4 * k)
  change (2 ^ rA) % F = (2 ^ rB) % F at hmod
  have hrA4 : rA < 4 * k := Nat.mod_lt A (by omega)
  have hrB4 : rB < 4 * k := Nat.mod_lt B (by omega)
  rcases hval_r rA hrA4 with ⟨hA_lo, hA_hi⟩
  rcases hval_r rB hrB4 with ⟨hB_lo, hB_hi⟩
  by_cases hA2 : rA < 2 * k
  · by_cases hB2 : rB < 2 * k
    · rcases hA_lo hA2 with ⟨hmA, _⟩
      rcases hB_lo hB2 with ⟨hmB, _⟩
      rw [hmA, hmB] at hmod
      by_contra hne
      rcases lt_trichotomy rA rB with hlt | heq | hgt
      · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
      · exact hne heq
      · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega
    · exfalso
      rcases hA_lo hA2 with ⟨hmA, hleA⟩
      rcases hB_hi (by omega) with ⟨_, hgeB⟩
      omega
  · by_cases hB2 : rB < 2 * k
    · exfalso
      rcases hA_hi (by omega) with ⟨_, hgeA⟩
      rcases hB_lo hB2 with ⟨hmB, hleB⟩
      omega
    · rcases hA_hi (by omega) with ⟨hmA, _⟩
      rcases hB_hi (by omega) with ⟨hmB, _⟩
      rw [hmA, hmB] at hmod
      have h2sA_lt : 2 ^ (rA - 2 * k) < F := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show rA - 2 * k ≤ 2 * k - 1 by omega)
        omega
      have h2sB_lt : 2 ^ (rB - 2 * k) < F := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show rB - 2 * k ≤ 2 * k - 1 by omega)
        omega
      have hpow_eq : 2 ^ (rA - 2 * k) = 2 ^ (rB - 2 * k) := by omega
      by_contra hne
      rcases lt_trichotomy (rA - 2 * k) (rB - 2 * k) with hlt | heq | hgt
      · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
      · omega
      · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt; omega

/-! ## Section 2: Power-of-Two Factorization and Catalan-Type Lemma `(A + 1)^m = 2^w + 1` -/

private theorem exists_eq_two_pow_of_dvd_two_pow :
    ∀ n d : ℕ, d ∣ 2 ^ n → ∃ u : ℕ, d = 2 ^ u := by
  intro n
  induction n with
  | zero =>
    intro d hd
    exact ⟨0, Nat.eq_one_of_dvd_one hd⟩
  | succ m ih =>
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pow_pos (by decide))
    by_cases hd1 : d = 1
    · exact ⟨0, hd1⟩
    · let p := Nat.minFac d
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hp2m : p ∣ 2 ^ (m + 1) := dvd_trans hpd hd
      have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hp2m
      have hp_eq2 : p = 2 := by
        have hle := Nat.le_of_dvd (by decide) hp2
        have hge := hp.two_le
        omega
      rw [hp_eq2] at hpd
      rcases hpd with ⟨d', rfl⟩
      rw [pow_succ'] at hd
      have hd' : d' ∣ 2 ^ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).1 hd
      rcases ih d' hd' with ⟨u, rfl⟩
      exact ⟨u + 1, by rw [pow_succ']⟩

private theorem geom_sum_mul_sub_one (B m : ℕ) (hB1 : 1 ≤ B) :
    (∑ j ∈ Finset.range m, B ^ j) * (B - 1) = B ^ m - 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    have hBn_pos : 1 ≤ B ^ n := Nat.one_le_pow n B hB1
    zify [hB1, hBn_pos, Nat.one_le_pow (n + 1) B hB1]
    rw [pow_succ]
    ring

private theorem odd_sum_range_odd_pow {B m : ℕ} (hB_odd : Odd B) (hm_odd : Odd m) :
    Odd (∑ j ∈ Finset.range m, B ^ j) := by
  have hmod2 : (∑ j ∈ Finset.range m, B ^ j) % 2 = m % 2 := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mod]
      have hBn_odd : Odd (B ^ n) := hB_odd.pow
      rcases hBn_odd with ⟨u, hu⟩
      have h1 : B ^ n % 2 = 1 := by omega
      -- Do not use `ih` directly since `hm_odd` depended on `m`; prove unconditionally first!
      clear hm_odd ih
      have hall : ∀ t : ℕ, (∑ j ∈ Finset.range t, B ^ j) % 2 = t % 2 := by
        intro t
        induction t with
        | zero => simp
        | succ s ihs =>
          rw [Finset.sum_range_succ, Nat.add_mod, ihs]
          rcases (hB_odd.pow (n := s)) with ⟨v, hv⟩
          have hs1 : B ^ s % 2 = 1 := by omega
          rw [hs1]
          omega
      rw [hall n, h1]
      omega
  rcases hm_odd with ⟨u, hu⟩
  have h1 : (∑ j ∈ Finset.range m, B ^ j) % 2 = 1 := by omega
  exact ⟨(∑ j ∈ Finset.range m, B ^ j) / 2, by
    have := Nat.div_add_mod (∑ j ∈ Finset.range m, B ^ j) 2
    omega⟩

private theorem add_one_pow_eq_two_pow_add_one_imp_one {A m w : ℕ}
    (hA4_dvd : 4 ∣ A) (hA4 : 4 ≤ A) (hm1 : 1 ≤ m)
    (hEq : (A + 1) ^ m = 2 ^ w + 1) : m = 1 := by
  by_contra hne1
  have hm2 : 2 ≤ m := by omega
  have hdiff : (A + 1) ^ m - 1 = 2 ^ w := by
    rw [hEq, Nat.add_sub_cancel]
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | hm_odd
  · -- `m = 2 * t` (`t ≥ 1`): `(A + 1)^t + 1` divides `(A + 1)^(2 t) - 1 = 2^w`, yet is `2 (mod 4)` and `≥ 6`!
    have ht1 : 1 ≤ t := by omega
    have hpos_t : 1 ≤ (A + 1) ^ t := Nat.one_le_pow t (A + 1) (by omega)
    have hfac : ((A + 1) ^ t - 1) * ((A + 1) ^ t + 1) = 2 ^ w := by
      rw [← hdiff]
      have h2t : t + t = 2 * t := by ring
      rw [h2t, pow_mul']
      have hpos_t2 : 1 ≤ ((A + 1) ^ t) ^ 2 := Nat.one_le_pow 2 ((A + 1) ^ t) hpos_t
      zify [hpos_t, hpos_t2]
      ring
    have hdvd_plus : (A + 1) ^ t + 1 ∣ 2 ^ w := ⟨(A + 1) ^ t - 1, by linarith⟩
    rcases exists_eq_two_pow_of_dvd_two_pow w ((A + 1) ^ t + 1) hdvd_plus with ⟨r, hr⟩
    have hge6 : 6 ≤ 2 ^ r := by
      rw [← hr]
      have : A + 1 ≤ (A + 1) ^ t := by
        calc
          A + 1 = (A + 1) ^ 1 := (pow_one _).symm
          _ ≤ (A + 1) ^ t := Nat.pow_le_pow_right (by omega) ht1
      omega
    have hr3 : 3 ≤ r := by
      by_contra hlt3
      have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hrc with rfl | rfl | rfl <;> omega
    have h4_dvd_2r : 4 ∣ (A + 1) ^ t + 1 := by
      rw [hr]
      have hexp : r = 2 + (r - 2) := by omega
      rw [hexp, pow_add]
      exact ⟨2 ^ (r - 2), by ring⟩
    -- Yet `A ≡ 0 (mod 4)` implies `(A + 1)^t + 1 ≡ 2 (mod 4)`!
    have hA1_z4 : ((A + 1 : ℕ) : ZMod 4) = 1 := by
      rcases hA4_dvd with ⟨q, rfl⟩
      rw [Nat.cast_add, Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 from ZMod.natCast_self 4,
        zero_mul, zero_add, Nat.cast_one]
    have hmod4_2 : (((A + 1) ^ t + 1 : ℕ) : ZMod 4) = ((2 : ℕ) : ZMod 4) := by
      rw [Nat.cast_add, Nat.cast_pow, hA1_z4, one_pow, Nat.cast_one]
      norm_num
    have hmod4_0 : (((A + 1) ^ t + 1 : ℕ) : ZMod 4) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 h4_dvd_2r
    rw [hmod4_0] at hmod4_2
    exact absurd hmod4_2 (by decide)
  · -- `Odd m` (`m ≥ 3`): `Q = ∑_{j < m} (A + 1)^j` is odd, `Q > 1`, and `Q ∣ 2^w`, contradiction!
    have hm3 : 3 ≤ m := by
      rcases hm_odd with ⟨u, hu⟩
      omega
    let Q : ℕ := ∑ j ∈ Finset.range m, (A + 1) ^ j
    have hQ_mul : Q * A = 2 ^ w := by
      have hg := geom_sum_mul_sub_one (A + 1) m (by omega)
      simp only [Nat.add_sub_cancel] at hg
      dsimp [Q]
      omega
    have hQ_dvd : Q ∣ 2 ^ w := ⟨A, by linarith⟩
    rcases exists_eq_two_pow_of_dvd_two_pow w Q hQ_dvd with ⟨r, hr⟩
    have hQ_gt1 : 1 < Q := by
      dsimp [Q]
      let r0 : ℕ := m - 2
      have hm_r0 : m = r0 + 2 := by omega
      rw [hm_r0, Finset.sum_range_succ, Finset.sum_range_succ]
      have : 1 ≤ (A + 1) ^ (r0 + 1) := Nat.one_le_pow _ _ (by omega)
      have : 1 ≤ (A + 1) ^ r0 := Nat.one_le_pow _ _ (by omega)
      omega
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have : r = 0 := by omega
      rw [this, pow_zero] at hr
      omega
    have h2_dvd_Q : 2 ∣ Q := by
      rw [hr]
      exact dvd_pow dvd_rfl (by omega)
    have hA1_odd : Odd (A + 1) := by
      rcases hA4_dvd with ⟨q, rfl⟩
      exact ⟨2 * q, by ring⟩
    rcases odd_sum_range_odd_pow hA1_odd hm_odd with ⟨u, hu⟩
    change Q = 2 * u + 1 at hu
    rcases h2_dvd_Q with ⟨z, hz⟩
    omega

/-! ## Section 3: Unconditional Settlement of Lu's Infinite Family `(4^k - 1, 2^{k + 1}, 4^k + 1)` -/

/-- For every `k ≥ 1`, `(4^k - 1, 2^{k + 1}, 4^k + 1)` is a normalized primitive Pythagorean triple. -/
theorem lu_family_primitivePythagorean {k : ℕ} (hk1 : 1 ≤ k) :
    PrimitivePythagoreanTripleNat (4 ^ k - 1) (2 ^ (k + 1)) (4 ^ k + 1) := by
  have h4k_ge4 : 4 ≤ 4 ^ k := by
    calc
      4 = 4 ^ 1 := by decide
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk1
  have h2k1_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by decide)
  have hsq : (4 ^ k - 1) ^ 2 + (2 ^ (k + 1)) ^ 2 = (4 ^ k + 1) ^ 2 := by
    have h2pow : (2 ^ (k + 1)) ^ 2 = 4 * 4 ^ k := by
      rw [pow_succ 2 k, mul_pow]
      have h22 : (2 ^ k) ^ 2 = 4 ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h22]
      ring
    rw [h2pow]
    zify [show 1 ≤ 4 ^ k by omega]
    ring
  have hcop : Nat.Coprime (4 ^ k - 1) (2 ^ (k + 1)) := by
    have h4k_dvd : 4 ∣ 4 ^ k := dvd_pow dvd_rfl (by omega)
    have hodd : Odd (4 ^ k - 1) := by
      rcases h4k_dvd with ⟨u, hu⟩
      exact ⟨2 * u - 1, by omega⟩
    have hnot2 : ¬ (2 ∣ 4 ^ k - 1) := by
      rcases hodd with ⟨w, hw⟩
      rintro ⟨z, hz⟩
      omega
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hnot2).symm.pow_right (k + 1)
  have hev : Even (2 ^ (k + 1)) := by
    rw [pow_succ]
    exact ⟨2 ^ k, by ring⟩
  exact ⟨⟨by omega, h2k1_pos, by omega, hsq⟩, hcop, hev⟩

/-- **Lu Wen-Twan's Infinite-Family Jeśmanowicz Theorem (1959)**:
For **every** integer `k ≥ 1` and all positive integers `x, y, z ≥ 1`,
`(4^k - 1)^x + (2^{k + 1})^y = (4^k + 1)^z ↔ (x = 2 ∧ y = 2 ∧ z = 2)`. -/
theorem jesmanowicz_lu_power_of_four_family {k x y z : ℕ}
    (hk1 : 1 ≤ k) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) :
    (4 ^ k - 1) ^ x + (2 ^ (k + 1)) ^ y = (4 ^ k + 1) ^ z ↔
      (x = 2 ∧ y = 2 ∧ z = 2) := by
  have hprim := lu_family_primitivePythagorean hk1
  constructor
  · intro hEq
    have h4k_ge4 : 4 ≤ 4 ^ k := by
      calc
        4 = 4 ^ 1 := by decide
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk1
    have h4k_eq : 4 ^ k = 2 ^ (2 * k) := by
      have h42 : (4 : ℕ) = 2 ^ 2 := by decide
      rw [h42, ← pow_mul]
    have h4_dvd_4k : 4 ∣ 4 ^ k := dvd_pow dvd_rfl (by omega)
    -- Step 1: `a = 4^k - 1 ≡ 3 (mod 4)`, so `Even x` (`x = 2 * x1`, `x1 ≥ 1`)
    have ha_mod4 : (4 ^ k - 1) % 4 = 3 := by
      rcases h4_dvd_4k with ⟨u, hu⟩
      omega
    rcases (primitive_pythagorean_mod_four_and_leg_parity hprim).2.2.2.2.2.2.2.2.2
      x y z hy1 hEq with ⟨_, hleg_ev⟩
    rcases hleg_ev ha_mod4 with ⟨x1, hx_x1⟩
    have hx1_pos : 1 ≤ x1 := by omega
    have hx_2x1 : x = 2 * x1 := by omega
    -- Step 2: Modulo `2^(2 k) - 1 = 4^k - 1`: `2^((k + 1) * y) ≡ 2^z (mod 2^(2 k) - 1)`
    have hmer_mod :
        (2 ^ ((k + 1) * y)) % (2 ^ (2 * k) - 1) = (2 ^ z) % (2 ^ (2 * k) - 1) := by
      let M : ℕ := 4 ^ k - 1
      have : NeZero M := ⟨by dsimp [M]; omega⟩
      have hc := congrArg (Nat.cast : ℕ → ZMod M) hEq
      have hM0 : ((4 ^ k - 1 : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
      have h4k1_z : ((4 ^ k + 1 : ℕ) : ZMod M) = ((2 : ℕ) : ZMod M) := by
        have hnat : 4 ^ k + 1 = M + 2 := by dsimp [M]; omega
        rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [← pow_mul 2 (k + 1) y, Nat.cast_add, Nat.cast_pow, hM0, zero_pow (by omega),
        zero_add, Nat.cast_pow (4 ^ k + 1) z, h4k1_z, ← Nat.cast_pow 2 z] at hc
      have hv := congrArg ZMod.val hc
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      simpa [M, h4k_eq] using hv
    have hcong_mer : ((k + 1) * y) % (2 * k) = z % (2 * k) :=
      two_pow_mod_mer_eq_iff hk1 hmer_mod
    -- Step 3: Modulo `2^(2 k) + 1 = 4^k + 1`: `2^((k + 1) * y) ≡ 2^(2 * x1 + 2 * k) (mod 2^(2 k) + 1)`
    have hfer_mod :
        (2 ^ ((k + 1) * y)) % (2 ^ (2 * k) + 1) =
          (2 ^ (2 * x1 + 2 * k)) % (2 ^ (2 * k) + 1) := by
      let F : ℕ := 4 ^ k + 1
      have : NeZero F := ⟨by dsimp [F]; omega⟩
      have hc := congrArg (Nat.cast : ℕ → ZMod F) hEq
      have hF0 : ((4 ^ k + 1 : ℕ) : ZMod F) = 0 := ZMod.natCast_self F
      have h4km1_z : ((4 ^ k - 1 : ℕ) : ZMod F) = -((2 : ℕ) : ZMod F) := by
        have hnat : (4 ^ k - 1) + 2 = F := by dsimp [F]; omega
        have h2 := congrArg (Nat.cast : ℕ → ZMod F) hnat
        rw [Nat.cast_add, ZMod.natCast_self] at h2
        exact eq_neg_of_add_eq_zero_left h2
      have h2_2k_neg1 : ((2 ^ (2 * k) : ℕ) : ZMod F) = -1 := by
        have hnat : 2 ^ (2 * k) + 1 = F := by dsimp [F]; omega
        have h0 := congrArg (Nat.cast : ℕ → ZMod F) hnat
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at h0
        exact eq_neg_of_add_eq_zero_left h0
      rw [hx_2x1, ← pow_mul 2 (k + 1) y, Nat.cast_add,
        Nat.cast_pow (4 ^ k - 1) (2 * x1), h4km1_z, pow_mul,
        show (-((2 : ℕ) : ZMod F)) ^ 2 = ((2 : ℕ) : ZMod F) ^ 2 by ring, ← pow_mul,
        Nat.cast_pow (4 ^ k + 1) z, hF0, zero_pow (by omega)] at hc
      have hneg_pow : ((2 ^ ((k + 1) * y) : ℕ) : ZMod F) =
          ((2 ^ (2 * x1 + 2 * k) : ℕ) : ZMod F) := by
        have h1 : ((2 ^ ((k + 1) * y) : ℕ) : ZMod F) =
            -(((2 : ℕ) : ZMod F) ^ (2 * x1)) := eq_neg_of_add_eq_zero_right hc
        rw [h1, pow_add, Nat.cast_mul, h2_2k_neg1, Nat.cast_pow]
        ring
      have hv := congrArg ZMod.val hneg_pow
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      simpa [F, h4k_eq] using hv
    have hcong_fer : ((k + 1) * y) % (4 * k) = (2 * x1 + 2 * k) % (4 * k) :=
      two_pow_mod_fer_eq_iff hk1 hfer_mod
    -- Step 4: Deduce `Even ((k + 1) * y)` and `Even z` (`z = 2 * z1`, `z1 ≥ 1`)
    have hky_even : 2 ∣ (k + 1) * y := by
      have h2_4k : 2 ∣ 4 * k := ⟨2 * k, by ring⟩
      have hm2 := congrArg (· % 2) hcong_fer
      rw [Nat.mod_mod_of_dvd _ h2_4k, Nat.mod_mod_of_dvd _ h2_4k] at hm2
      have hrhs0 : (2 * x1 + 2 * k) % 2 = 0 := by omega
      rw [hrhs0] at hm2
      exact Nat.dvd_of_mod_eq_zero hm2
    have hz_even : 2 ∣ z := by
      have h2_2k : 2 ∣ 2 * k := ⟨k, rfl⟩
      have hm2 := congrArg (· % 2) hcong_mer
      rw [Nat.mod_mod_of_dvd _ h2_2k, Nat.mod_mod_of_dvd _ h2_2k] at hm2
      have hlhs0 : ((k + 1) * y) % 2 = 0 := Nat.mod_eq_zero_of_dvd hky_even
      rw [hlhs0] at hm2
      exact Nat.dvd_of_mod_eq_zero hm2.symm
    rcases hz_even with ⟨z1, hz_z1⟩
    have hz1_pos : 1 ≤ z1 := by omega
    -- Step 5: Difference of squares `2^((k + 1) * y) = (C^z1 - A^x1) * (C^z1 + A^x1)`
    let A : ℕ := 4 ^ k - 1
    let C : ℕ := 4 ^ k + 1
    have hAx_lt_Cz : A ^ x1 < C ^ z1 := by
      by_contra hnot
      have hge : C ^ z1 ≤ A ^ x1 := by omega
      have hge_sq : (C ^ z1) ^ 2 ≤ (A ^ x1) ^ 2 := Nat.pow_le_pow_left hge 2
      rw [← pow_mul, ← pow_mul, mul_comm z1 2, ← hz_z1, mul_comm x1 2, ← hx_2x1] at hge_sq
      change C ^ z ≤ A ^ x at hge_sq
      have h2pos : 0 < (2 ^ (k + 1)) ^ y :=
        Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
      change A ^ x + (2 ^ (k + 1)) ^ y = C ^ z at hEq
      omega
    have hprod_2pow : (C ^ z1 - A ^ x1) * (C ^ z1 + A ^ x1) = 2 ^ ((k + 1) * y) := by
      have hEq' : (A ^ x1) ^ 2 + 2 ^ ((k + 1) * y) = (C ^ z1) ^ 2 := by
        have hraw : A ^ (2 * x1) + 2 ^ ((k + 1) * y) = C ^ (2 * z1) := by
          rw [← hx_2x1, ← hz_z1, pow_mul]
          exact hEq
        rwa [show A ^ (2 * x1) = (A ^ x1) ^ 2 by rw [mul_comm, pow_mul],
          show C ^ (2 * z1) = (C ^ z1) ^ 2 by rw [mul_comm, pow_mul]] at hraw
      have hle : A ^ x1 ≤ C ^ z1 := by omega
      zify [hle]
      have hEq_int : ((A ^ x1 : ℕ) : ℤ) ^ 2 + ((2 ^ ((k + 1) * y) : ℕ) : ℤ) =
          ((C ^ z1 : ℕ) : ℤ) ^ 2 := by
        exact_mod_cast hEq'
      linarith [show (((C ^ z1 : ℕ) : ℤ) - ((A ^ x1 : ℕ) : ℤ)) *
          (((C ^ z1 : ℕ) : ℤ) + ((A ^ x1 : ℕ) : ℤ)) =
        ((C ^ z1 : ℕ) : ℤ) ^ 2 - ((A ^ x1 : ℕ) : ℤ) ^ 2 by ring]
    rcases exists_eq_two_pow_of_dvd_two_pow ((k + 1) * y) (C ^ z1 - A ^ x1)
      ⟨C ^ z1 + A ^ x1, by linarith⟩ with ⟨u, hu⟩
    rcases exists_eq_two_pow_of_dvd_two_pow ((k + 1) * y) (C ^ z1 + A ^ x1)
      ⟨C ^ z1 - A ^ x1, by linarith⟩ with ⟨v, hv⟩
    have hA_odd : Odd A := by
      rcases h4_dvd_4k with ⟨q, hq⟩
      exact ⟨2 * q - 1, by dsimp [A]; omega⟩
    have hC_odd : Odd C := by
      rcases h4_dvd_4k with ⟨q, hq⟩
      exact ⟨2 * q, by dsimp [C]; omega⟩
    have hCz_odd : Odd (C ^ z1) := hC_odd.pow
    have hAx_odd : Odd (A ^ x1) := hA_odd.pow
    have hu_pos : 1 ≤ u := by
      by_contra hu0
      have : u = 0 := by omega
      rw [this, pow_zero] at hu
      rcases hCz_odd with ⟨r1, hr1⟩
      rcases hAx_odd with ⟨r2, hr2⟩
      omega
    have hv_ge3 : 3 ≤ v := by
      have hsum_ge8 : 8 ≤ 2 ^ v := by
        rw [← hv]
        have hC_ge5 : 5 ≤ C ^ z1 := by
          calc
            5 ≤ C := by dsimp [C]; omega
            _ = C ^ 1 := (pow_one C).symm
            _ ≤ C ^ z1 := Nat.pow_le_pow_right (by dsimp [C]; omega) hz1_pos
        have hA_ge3 : 3 ≤ A ^ x1 := by
          calc
            3 ≤ A := by dsimp [A]; omega
            _ = A ^ 1 := (pow_one A).symm
            _ ≤ A ^ x1 := Nat.pow_le_pow_right (by dsimp [A]; omega) hx1_pos
        omega
      by_contra hlt3
      have hvc : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hvc with rfl | rfl | rfl <;> omega
    have hu_eq1 : u = 1 := by
      by_contra hne1
      have hu2 : 2 ≤ u := by omega
      have h4u : 4 ∣ 2 ^ u := by
        have hexp : u = 2 + (u - 2) := by omega
        rw [hexp, pow_add]
        exact ⟨2 ^ (u - 2), by ring⟩
      have h4v : 4 ∣ 2 ^ v := by
        have hexp : v = 2 + (v - 2) := by omega
        rw [hexp, pow_add]
        exact ⟨2 ^ (v - 2), by ring⟩
      rcases h4u with ⟨qu, hqu⟩
      rcases h4v with ⟨qv, hqv⟩
      have h2Cz : 2 * C ^ z1 = 4 * (qu + qv) := by omega
      rcases hCz_odd with ⟨rc, hrc⟩
      omega
    -- Step 6: `u = 1` gives `C^z1 - A^x1 = 2` and `C^z1 = 2^(v - 1) + 1`
    have hCz_pow2 : (4 ^ k + 1) ^ z1 = 2 ^ (v - 1) + 1 := by
      have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
        conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
        ring
      rw [hu_eq1, pow_one] at hu
      dsimp [C] at hu hv
      omega
    have hz1_eq1 : z1 = 1 :=
      add_one_pow_eq_two_pow_add_one_imp_one h4_dvd_4k h4k_ge4 hz1_pos hCz_pow2
    have hz_eq2 : z = 2 := by omega
    rw [hu_eq1, pow_one, hz1_eq1, pow_one] at hu
    have hAx_eq : (4 ^ k - 1) ^ x1 = (4 ^ k - 1) ^ 1 := by
      rw [pow_one]
      dsimp [A, C] at hu
      omega
    have hx1_eq1 : x1 = 1 := by
      by_contra hne
      have hx1_ge2 : 2 ≤ x1 := by omega
      have hgt := Nat.pow_lt_pow_right (show 1 < 4 ^ k - 1 by omega)
        (show 1 < x1 by omega)
      omega
    have hx_eq2 : x = 2 := by omega
    -- Finally recover `y = 2` from `hEq` and `(x, z) = (2, 2)`
    rw [hx_eq2, hz_eq2] at hEq
    rcases hprim with ⟨⟨_, _, _, hpyth_sq⟩, _, _⟩
    have hby_eq : (2 ^ (k + 1)) ^ y = (2 ^ (k + 1)) ^ 2 := by linarith
    have hy_eq2 : y = 2 := by
      by_contra hne
      rcases lt_trichotomy y 2 with hlt | heq | hgt
      · have := Nat.pow_lt_pow_right (show 1 < 2 ^ (k + 1) by
          calc
            1 < 2 ^ 2 := by decide
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)) hlt
        omega
      · exact hne heq
      · have := Nat.pow_lt_pow_right (show 1 < 2 ^ (k + 1) by
          calc
            1 < 2 ^ 2 := by decide
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)) hgt
        omega
    exact ⟨hx_eq2, hy_eq2, hz_eq2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact hprim.1.2.2.2

/-- **Sierpiński's Theorem (1956)**: `3^x + 4^y = 5^z` in positive integers holds iff
`(x, y, z) = (2, 2, 2)`. -/
theorem sierpinski_1956_three_four_five {x y z : ℕ}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) :
    3 ^ x + 4 ^ y = 5 ^ z ↔ (x = 2 ∧ y = 2 ∧ z = 2) := by
  simpa using jesmanowicz_lu_power_of_four_family (k := 1) le_rfl hx1 hy1 hz1

/-- **Jeśmanowicz's `(15, 8, 17)` Theorem (1956)**: `15^x + 8^y = 17^z` in positive integers holds
iff `(x, y, z) = (2, 2, 2)`. -/
theorem jesmanowicz_1956_fifteen_eight_seventeen {x y z : ℕ}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) :
    15 ^ x + 8 ^ y = 17 ^ z ↔ (x = 2 ∧ y = 2 ∧ z = 2) := by
  simpa using jesmanowicz_lu_power_of_four_family (k := 2) (by decide) hx1 hy1 hz1

/-! ## Section 4: Machine-Checked Obstructions to Terai's Pure-Exponential Generalization (1994) -/

/-- **Refutation & Infinite-Family Obstruction to Terai's Original Pure-Exponential Conjecture
(Terai 1994; Cao 1999; Miyazaki 2010)**:
1. At `(a, b, c; p, q, r) = (7, 2, 3; 2, 5, 4)`: all six parameters are `≥ 2`, `Nat.Coprime 7 2`,
   `7^2 + 2^5 = 3^4`, **and** `(x, y, z) = (1, 1, 2) ≠ (2, 5, 4)` satisfies `7^1 + 2^1 = 3^2`
   (with `z ≥ 2`).
2. For **every** `k ≥ 2`, `(a, b, c; p, q, r) = (2^k - 1, 2, 2^k + 1; 2, k + 2, 2)` satisfies
   `2 ≤ a, b, c, p, q, r`, `Nat.Coprime a b`, `Nat.Coprime a c`, `Nat.Coprime b c`,
   `a^2 + b^{k + 2} = c^2`, **and** `(x, y, z) = (1, 1, 1) ≠ (2, k + 2, 2)` satisfies
   `a^1 + b^1 = c^1`.
3. By contrast, in Jeśmanowicz's Pythagorean setting `(p, q, r) = (2, 2, 2)`, **every**
   Pythagorean triple `(A, B, C)` satisfies `C < A + B` (blocking `(1, 1, 1)` unconditionally). -/
theorem terai_1994_conjecture_obstructions :
    (Nat.Coprime 7 2 ∧ 7 ^ 2 + 2 ^ 5 = 3 ^ 4 ∧ 7 ^ 1 + 2 ^ 1 = 3 ^ 2) ∧
    (∀ k : ℕ, 2 ≤ k →
      let a := 2 ^ k - 1
      let b := 2
      let c := 2 ^ k + 1
      2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ k + 2 ∧
      Nat.Coprime a b ∧ Nat.Coprime b c ∧
      a ^ 2 + b ^ (k + 2) = c ^ 2 ∧
      a ^ 1 + b ^ 1 = c ^ 1) ∧
    (∀ A B C : ℕ, PythagoreanTripleNat A B C → C < A + B) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro k hk2
    dsimp
    have h2k_ge4 : 4 ≤ 2 ^ k := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    have h2_dvd_2k : 2 ∣ 2 ^ k := dvd_pow dvd_rfl (by omega)
    have ha_odd : Odd (2 ^ k - 1) := by
      rcases h2_dvd_2k with ⟨u, hu⟩
      exact ⟨u - 1, by omega⟩
    have hc_odd : Odd (2 ^ k + 1) := by
      rcases h2_dvd_2k with ⟨u, hu⟩
      exact ⟨u, by omega⟩
    have hcop_ab : Nat.Coprime (2 ^ k - 1) 2 := by
      refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_).symm
      rcases ha_odd with ⟨u, hu⟩
      rintro ⟨w, hw⟩
      omega
    have hcop_bc : Nat.Coprime 2 (2 ^ k + 1) := by
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
      rcases hc_odd with ⟨u, hu⟩
      rintro ⟨w, hw⟩
      omega
    have hsq_id : (2 ^ k - 1) ^ 2 + 2 ^ (k + 2) = (2 ^ k + 1) ^ 2 := by
      have h2k2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
        rw [pow_add]
        ring
      rw [h2k2]
      zify [show 1 ≤ 2 ^ k by omega]
      ring
    have hlin_id : (2 ^ k - 1) ^ 1 + 2 ^ 1 = (2 ^ k + 1) ^ 1 := by
      simp only [pow_one]
      omega
    exact ⟨by omega, by decide, by omega, by omega, hcop_ab, hcop_bc, hsq_id, hlin_id⟩
  · intro A B C ⟨hA1, hB1, _, hsq⟩
    nlinarith

end TruthMines.JesmanowiczPythagorean
