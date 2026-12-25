module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TruthMines.Results.PermRootParity.MainTheorems

@[expose] public section

/-!
# Exact Classification of Universally Sufficient Values of `c` for `signedRootCount`

This module settles `SignedRootSufficiencyExactSet`, proving that for every `c ≥ 2`:

1. **Canonical Product Zero Classification (`signedRootCount_mul_pred_eq_zero_iff`)**:
   `signedRootCount (c * (c - 1)) c = 0 ↔ c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`.
2. **Exact Set of Universally Sufficient Values (`forall_dvd_signedRootCount_eq_zero_iff`)**:
   `(∀ k : ℕ, 0 < k → c * (c - 1) ∣ k → signedRootCount k c = 0) ↔ c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`.

## Proof overview

Let `k = c * (c - 1)` (`c ≥ 2`) and let `q = leastNonDiv k hk ≥ 3` be the smallest positive integer
not dividing `k`.
1. Because every `1 ≤ d < q` divides `k` and `2 * q > q + 1`, the complementary factorization
   `signedRootEGF k = (1 + X) * exp(missingDivLog k)` evaluates at degrees `r = q` and `r = q + 1`
   to `(-1)^q / D` with `D ∈ {q, q * (q + 1)}`. Hence `(signedRootCount k r).natAbs * D = r!`, which
   forces `signedRootCount k r ≠ 0` and `ν_p(signedRootCount k r) - ν_p(r!) ≤ 0` for **every**
   prime `p`.
2. Minimality of `q` forces `q = p₀ ^ ν_{p₀}(q)` to be a prime power (`p₀ = q.minFac`), so for any
   `x : ℕ`, at least one of `x` and `x + 1` is coprime to `q`.
3. Using the polynomial identities
   `(c - q) * (c + q - 1) + q * (q - 1) = c * (c - 1)` and
   `(c - 1 - q) * (c + q) + q * (q + 1) = c * (c - 1)` together with parity non-divisors
   `m - 1 ∤ c * (c - 1)` for `c ≥ 16`, we prove that whenever `c ∉ {2, 3, 4, 5, 6, 7, 9, 10}`
   (`c ∉ {8, 11}` handled alongside `c ∈ {12, 13, 14, 15}`), at least one of `M = c - q` or
   `M = c - 1 - q` is positive and fails to divide `k`.
4. Extracting a prime `p` with `q₁ = p ^ (ν_p(k) + 1) ∣ M` yields `c = R * q₁ + r` (`R ≥ 1`,
   `r ∈ {q, q + 1}`, `r < q₁`), and `padicValInt_signedRootCount_eq_of_rem` immediately certifies
   `signedRootCount (c * (c - 1)) c ≠ 0`.
-/

set_option autoImplicit false

namespace TruthMines.Results.PermRootParity

open scoped BigOperators
open PowerSeries

/-! ### Section 1: Exact EGF evaluation at `q` and `q + 1` below `2 * q` -/

private lemma coeff_missingDivLog_of_lt {k q m : ℕ}
    (hlow : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ k) (hm : m < q) :
    PowerSeries.coeff m (missingDivLog k) = 0 := by
  rw [missingDivLog, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  · have hdvd : m ∣ k := hlow m hpos hm
    simp [hdvd]

private lemma coeff_missingDivLog_pow_of_lt_mul {k q : ℕ}
    (hlow : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ k) :
    ∀ (d m : ℕ), m < d * q → PowerSeries.coeff m ((missingDivLog k) ^ d) = 0
  | 0, m, hm => by simp at hm
  | d + 1, m, hm => by
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      have hmul_eq : (d + 1) * q = d * q + q := Nat.succ_mul d q
      by_cases h1 : p.1 < d * q
      · rw [coeff_missingDivLog_pow_of_lt_mul hlow d p.1 h1, zero_mul]
      · have h2 : p.2 < q := by omega
        rw [coeff_missingDivLog_of_lt hlow h2, mul_zero]

private lemma coeff_exp_missingDivLog_of_le_add_one {k q n : ℕ} (hq : 3 ≤ q)
    (hlow : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ k) (hn1 : 1 ≤ n) (hnq : n ≤ q + 1) :
    PowerSeries.coeff n (PowerSeries.subst (missingDivLog k) (PowerSeries.exp ℚ)) =
      PowerSeries.coeff n (missingDivLog k) := by
  have hM : PowerSeries.HasSubst (missingDivLog k) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_missingDivLog k)
  rw [PowerSeries.coeff_subst' hM]
  rw [finsum_eq_single _ 1]
  · simp [PowerSeries.coeff_exp, Nat.factorial_one]
  · intro d hd1
    rcases eq_or_ne d 0 with rfl | hd0
    · have hn0 : n ≠ 0 := by omega
      simp [PowerSeries.coeff_one, hn0]
    · have hd2 : 2 ≤ d := by omega
      have hlt : n < d * q := by
        have h2q : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd2
        omega
      rw [coeff_missingDivLog_pow_of_lt_mul hlow d n hlt, smul_zero]

private lemma ne_zero_and_val_diff_nonpos_of_coeff_eq {k r q D : ℕ} (hD : 0 < D)
    (hcoeff : PowerSeries.coeff r (signedRootEGF k) = (-1 : ℚ) ^ q / (D : ℚ)) :
    signedRootCount k r ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime],
        (padicValInt p (signedRootCount k r) : ℤ) -
          (padicValNat p (Nat.factorial r) : ℤ) ≤ 0 := by
  rw [coeff_signedRootEGF] at hcoeff
  have hfac_ne : (Nat.factorial r : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hq_eq : (signedRootCount k r : ℚ) * (D : ℚ) =
      (-1 : ℚ) ^ q * (Nat.factorial r : ℚ) :=
    (div_eq_div_iff hfac_ne hD_ne).mp hcoeff
  have hz_eq : signedRootCount k r * (D : ℤ) =
      (-1 : ℤ) ^ q * (Nat.factorial r : ℤ) := by
    exact_mod_cast hq_eq
  have habs_eq : (signedRootCount k r).natAbs * D = Nat.factorial r := by
    have h1 := congrArg Int.natAbs hz_eq
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs (-1 : ℤ) = 1 from rfl,
      one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    exact h1
  have habs_ne : (signedRootCount k r).natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at habs_eq
    exact Nat.factorial_ne_zero r habs_eq.symm
  refine ⟨Int.natAbs_ne_zero.mp habs_ne, fun p _ => ?_⟩
  have hval := congrArg (padicValNat p) habs_eq
  rw [padicValNat.mul habs_ne (Nat.ne_of_gt hD)] at hval
  have hpadic : padicValInt p (signedRootCount k r) =
      padicValNat p (signedRootCount k r).natAbs := rfl
  rw [hpadic]
  omega

private lemma signedRootCount_at_leastNonDiv {k q : ℕ} (hk : 0 < k) (hq : 3 ≤ q)
    (hlow : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ k) (hndvd : ¬ q ∣ k) :
    signedRootCount k q ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime],
        (padicValInt p (signedRootCount k q) : ℤ) -
          (padicValNat p (Nat.factorial q) : ℤ) ≤ 0 := by
  have hcoeff := congrArg (PowerSeries.coeff q) (signedRootEGF_eq_one_add_X_mul_exp_missing hk)
  rw [add_mul, one_mul, map_add] at hcoeff
  have hX : PowerSeries.coeff q
      (PowerSeries.X * PowerSeries.subst (missingDivLog k) (PowerSeries.exp ℚ)) =
      PowerSeries.coeff (q - 1)
        (PowerSeries.subst (missingDivLog k) (PowerSeries.exp ℚ)) := by
    have hq' : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq']
    exact PowerSeries.coeff_succ_X_mul _ _
  rw [hX,
    coeff_exp_missingDivLog_of_le_add_one hq hlow (by omega) (by omega),
    coeff_exp_missingDivLog_of_le_add_one hq hlow (by omega) (by omega),
    coeff_missingDivLog_of_lt hlow (by omega : q - 1 < q), add_zero] at hcoeff
  have hMq : PowerSeries.coeff q (missingDivLog k) = (-1 : ℚ) ^ q / (q : ℚ) := by
    rw [missingDivLog, PowerSeries.coeff_mk]
    have hq0 : q ≠ 0 := by omega
    simp [hq0, hndvd]
  rw [hMq] at hcoeff
  exact ne_zero_and_val_diff_nonpos_of_coeff_eq (by omega : 0 < q) hcoeff

private lemma signedRootCount_at_leastNonDiv_succ {k q : ℕ} (hk : 0 < k) (hq : 3 ≤ q)
    (hlow : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ k) (hndvd : ¬ q ∣ k) :
    signedRootCount k (q + 1) ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime],
        (padicValInt p (signedRootCount k (q + 1)) : ℤ) -
          (padicValNat p (Nat.factorial (q + 1)) : ℤ) ≤ 0 := by
  have hcoeff := congrArg (PowerSeries.coeff (q + 1))
    (signedRootEGF_eq_one_add_X_mul_exp_missing hk)
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
    coeff_exp_missingDivLog_of_le_add_one hq hlow (by omega) le_rfl,
    coeff_exp_missingDivLog_of_le_add_one hq hlow (by omega) (by omega)] at hcoeff
  have hMq : PowerSeries.coeff q (missingDivLog k) = (-1 : ℚ) ^ q / (q : ℚ) := by
    rw [missingDivLog, PowerSeries.coeff_mk]
    have hq0 : q ≠ 0 := by omega
    simp [hq0, hndvd]
  by_cases hd1 : (q + 1) ∣ k
  · have hMq1 : PowerSeries.coeff (q + 1) (missingDivLog k) = 0 := by
      rw [missingDivLog, PowerSeries.coeff_mk]
      simp [hd1]
    rw [hMq1, hMq, zero_add] at hcoeff
    exact ne_zero_and_val_diff_nonpos_of_coeff_eq (by omega : 0 < q) hcoeff
  · have hMq1 : PowerSeries.coeff (q + 1) (missingDivLog k) =
        (-1 : ℚ) ^ (q + 1) / ((q + 1 : ℕ) : ℚ) := by
      rw [missingDivLog, PowerSeries.coeff_mk]
      simp [hd1]
    rw [hMq1, hMq] at hcoeff
    have halg : (-1 : ℚ) ^ (q + 1) / ((q + 1 : ℕ) : ℚ) + (-1 : ℚ) ^ q / (q : ℚ) =
        (-1 : ℚ) ^ q / ((q * (q + 1) : ℕ) : ℚ) := by
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq1_ne : (q : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      rw [pow_succ, div_add_div _ _ hq1_ne hq_ne]
      exact (div_eq_div_iff (mul_ne_zero hq1_ne hq_ne) (mul_ne_zero hq_ne hq1_ne)).mpr (by ring)
    rw [halg] at hcoeff
    exact ne_zero_and_val_diff_nonpos_of_coeff_eq (by positivity : 0 < q * (q + 1)) hcoeff

/-! ### Section 2: Least non-divisor of `k` and prime-power coprimality -/

section LeastNonDiv

open Classical

private lemma exists_nonDiv {k : ℕ} (hk : 0 < k) : ∃ d : ℕ, 2 ≤ d ∧ ¬ d ∣ k :=
  ⟨k + 2, by omega, fun hd => absurd (Nat.le_of_dvd hk hd) (by omega)⟩

private noncomputable def leastNonDiv (k : ℕ) (hk : 0 < k) : ℕ :=
  Nat.find (exists_nonDiv hk)

private lemma leastNonDiv_ge_2 {k : ℕ} (hk : 0 < k) : 2 ≤ leastNonDiv k hk :=
  (Nat.find_spec (exists_nonDiv hk)).1

private lemma not_dvd_leastNonDiv {k : ℕ} (hk : 0 < k) : ¬ leastNonDiv k hk ∣ k :=
  (Nat.find_spec (exists_nonDiv hk)).2

private lemma leastNonDiv_le_of_not_dvd {k : ℕ} (hk : 0 < k) {d : ℕ}
    (hd2 : 2 ≤ d) (hnd : ¬ d ∣ k) : leastNonDiv k hk ≤ d :=
  Nat.find_min' (exists_nonDiv hk) ⟨hd2, hnd⟩

private lemma dvd_of_lt_leastNonDiv {k : ℕ} (hk : 0 < k) {d : ℕ}
    (hd1 : 1 ≤ d) (hlt : d < leastNonDiv k hk) : d ∣ k := by
  rcases eq_or_ne d 1 with rfl | hne
  · exact one_dvd k
  · by_contra hnd
    have hle := leastNonDiv_le_of_not_dvd hk (by omega) hnd
    omega

private lemma leastNonDiv_ge_3_of_2_dvd {k : ℕ} (hk : 0 < k) (h2 : 2 ∣ k) :
    3 ≤ leastNonDiv k hk := by
  have hge2 := leastNonDiv_ge_2 hk
  have hne2 : leastNonDiv k hk ≠ 2 := fun heq => by
    have hnd := not_dvd_leastNonDiv hk
    rw [heq] at hnd
    exact hnd h2
  omega

private lemma leastNonDiv_eq_of_spec {k : ℕ} (hk : 0 < k) {q : ℕ}
    (hq2 : 2 ≤ q) (hndvd : ¬ q ∣ k) (hlow : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ k) :
    leastNonDiv k hk = q := by
  apply le_antisymm (leastNonDiv_le_of_not_dvd hk hq2 hndvd)
  by_contra hlt
  have hge2 := leastNonDiv_ge_2 hk
  exact not_dvd_leastNonDiv hk (hlow _ (by omega) (by omega))

/-- Because `leastNonDiv k hk` is minimal among non-divisors of `k`, it is a prime power
`p ^ ν_p(q)`, so for every `x : ℕ`, at least one of `x + 1` and `x` is coprime to it. -/
private lemma coprime_succ_or_coprime_leastNonDiv {k : ℕ} (hk : 0 < k) (x : ℕ) :
    Nat.Coprime (x + 1) (leastNonDiv k hk) ∨ Nat.Coprime x (leastNonDiv k hk) := by
  set q := leastNonDiv k hk
  have hq2 : 2 ≤ q := leastNonDiv_ge_2 hk
  have hq0 : q ≠ 0 := by omega
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  let e : ℕ := padicValNat p q
  have ha_dvd : p ^ e ∣ q := pow_padicValNat_dvd
  rcases ha_dvd with ⟨b, hq_ab⟩
  have hv_pos : 1 ≤ e := one_le_padicValNat_of_dvd hq0 (Nat.minFac_dvd q)
  have ha_ge : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hb_ne : b ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hq_ab
    exact hq0 hq_ab
  have hnpb : ¬ p ∣ b := by
    rintro ⟨t, rfl⟩
    have hpow_dvd : p ^ (e + 1) ∣ q :=
      ⟨t, by calc q = p ^ e * (p * t) := hq_ab
        _ = p ^ (e + 1) * t := by rw [pow_succ]; ring⟩
    have hle : e + 1 ≤ e := (padicValNat_dvd_iff_le hq0).mp hpow_dvd
    omega
  have hcop_ab : Nat.Coprime (p ^ e) b :=
    (hp.coprime_iff_not_dvd.mpr hnpb).pow_left _
  have hb1 : b = 1 := by
    by_contra hne1
    have hb2 : 2 ≤ b := by omega
    have ha_lt : p ^ e < q := by nlinarith
    have hb_lt : b < q := by nlinarith
    have hak : p ^ e ∣ k := dvd_of_lt_leastNonDiv hk (by omega) ha_lt
    have hbk : b ∣ k := dvd_of_lt_leastNonDiv hk (by omega) hb_lt
    have hqk : q ∣ k := hq_ab ▸ hcop_ab.mul_dvd_of_dvd_of_dvd hak hbk
    exact not_dvd_leastNonDiv hk hqk
  have hq_eq : q = p ^ e := by
    calc q = p ^ e * b := hq_ab
      _ = p ^ e * 1 := by rw [hb1]
      _ = p ^ e := mul_one _
  by_cases hpx1 : p ∣ x + 1
  · right
    have hnpx : ¬ p ∣ x := by
      intro hpx
      have h1 : p ∣ (x + 1) - x := Nat.dvd_sub hpx1 hpx
      have hsub : (x + 1) - x = 1 := by omega
      rw [hsub] at h1
      exact hp.not_dvd_one h1
    rw [hq_eq]
    exact ((hp.coprime_iff_not_dvd.mpr hnpx).pow_left _).symm
  · left
    rw [hq_eq]
    exact ((hp.coprime_iff_not_dvd.mpr hpx1).pow_left _).symm

/-! ### Section 3: Arithmetic dichotomy for `k = c * (c - 1)` when `c ≥ 12` -/

private lemma two_dvd_mul_pred {c : ℕ} (hc : 2 ≤ c) : 2 ∣ c * (c - 1) := by
  rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m * (m + m - 1), ?_⟩
    ring
  · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub]
    exact ⟨(2 * m + 1) * m, by ring⟩

private lemma dichotomy_leastNonDiv_of_ge_12 {c : ℕ} (hc : 12 ≤ c)
    (hk : 0 < c * (c - 1)) :
    (leastNonDiv (c * (c - 1)) hk < c ∧ ¬ (c - leastNonDiv (c * (c - 1)) hk) ∣ c * (c - 1)) ∨
      (leastNonDiv (c * (c - 1)) hk + 1 < c ∧
        ¬ (c - 1 - leastNonDiv (c * (c - 1)) hk) ∣ c * (c - 1)) := by
  set q := leastNonDiv (c * (c - 1)) hk
  have hq3 : 3 ≤ q := leastNonDiv_ge_3_of_2_dvd hk (two_dvd_mul_pred (by omega))
  by_cases h16 : 16 ≤ c
  · rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- Even `c = m + m` with `m ≥ 8`
      have hm8 : 8 ≤ m := by omega
      have hnd_m1 : ¬ (m - 1) ∣ (m + m) * (m + m - 1) := by
        set t := m - 1
        have hm_eq : m = t + 1 := by omega
        have hc_eq : m + m = 2 * t + 2 := by omega
        have hc1_eq : m + m - 1 = 2 * t + 1 := by omega
        rw [hc1_eq, hc_eq]
        have hid : (2 * t + 2) * (2 * t + 1) = t * (4 * t + 6) + 2 := by ring
        rw [hid]
        intro hdvd
        have h2 : t ∣ 2 := (Nat.dvd_add_right (dvd_mul_right t (4 * t + 6))).mp hdvd
        have htle : t ≤ 2 := Nat.le_of_dvd (by decide) h2
        omega
      have hq_le : q ≤ m - 1 := leastNonDiv_le_of_not_dvd hk (by omega) hnd_m1
      have hq_lt_c : q < m + m := by omega
      have hq1_lt_c : q + 1 < m + m := by omega
      by_contra hboth
      have hnotA : ¬ (q < m + m ∧ ¬ (m + m - q) ∣ (m + m) * (m + m - 1)) :=
        fun hA => hboth (Or.inl hA)
      have hnotB : ¬ (q + 1 < m + m ∧ ¬ (m + m - 1 - q) ∣ (m + m) * (m + m - 1)) :=
        fun hB => hboth (Or.inr hB)
      have hdvdA : (m + m - q) ∣ (m + m) * (m + m - 1) :=
        Classical.not_not.mp fun hnd => hnotA ⟨hq_lt_c, hnd⟩
      have hdvdB : (m + m - 1 - q) ∣ (m + m) * (m + m - 1) :=
        Classical.not_not.mp fun hnd => hnotB ⟨hq1_lt_c, hnd⟩
      set x := m + m - 1 - q
      have hx1_eq : m + m - q = x + 1 := by omega
      rw [hx1_eq] at hdvdA
      have hidA : (m + m) * (m + m - 1) = (x + 1) * (x + 2 * q) + q * (q - 1) := by
        set u := q - 1
        have hq_u : q = u + 1 := by omega
        have hmm : m + m = (x + 1) + u + 1 := by omega
        have hmm1 : m + m - 1 = (x + 1) + u := by omega
        rw [hmm1, hmm, hq_u]
        ring
      have hidB : (m + m) * (m + m - 1) = x * (x + 2 * q + 1) + q * (q + 1) := by
        have hmm : m + m = x + q + 1 := by omega
        have hmm1 : m + m - 1 = x + q := by omega
        rw [hmm1, hmm]
        ring
      have hdvd_qq1 : (x + 1) ∣ q * (q - 1) := by
        rw [hidA] at hdvdA
        exact (Nat.dvd_add_right (dvd_mul_right (x + 1) (x + 2 * q))).mp hdvdA
      have hdvd_qq2 : x ∣ q * (q + 1) := by
        rw [hidB] at hdvdB
        exact (Nat.dvd_add_right (dvd_mul_right x (x + 2 * q + 1))).mp hdvdB
      rcases coprime_succ_or_coprime_leastNonDiv hk x with hcop1 | hcop0
      · have hdiv1 : (x + 1) ∣ (q - 1) := hcop1.dvd_of_dvd_mul_left hdvd_qq1
        have hle1 : x + 1 ≤ q - 1 := Nat.le_of_dvd (by omega) hdiv1
        omega
      · have hdiv0 : x ∣ (q + 1) := hcop0.dvd_of_dvd_mul_left hdvd_qq2
        have hle0 : x ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv0
        have hq_eq : q = m - 1 := by omega
        have hx1_m1 : x + 1 = m + 1 := by omega
        rw [hx1_m1] at hdvdA
        set t := m - 2
        have hm1_eq : m + 1 = t + 3 := by omega
        have hc_eq : m + m = 2 * t + 4 := by omega
        have hc1_eq : m + m - 1 = 2 * t + 3 := by omega
        rw [hm1_eq, hc1_eq, hc_eq] at hdvdA
        have hid6 : (2 * t + 4) * (2 * t + 3) = (t + 3) * (4 * t + 2) + 6 := by ring
        rw [hid6] at hdvdA
        have hd6 : (t + 3) ∣ 6 :=
          (Nat.dvd_add_right (dvd_mul_right (t + 3) (4 * t + 2))).mp hdvdA
        have hle6 : t + 3 ≤ 6 := Nat.le_of_dvd (by decide) hd6
        omega
    · -- Odd `c = 2 * m + 1` with `m ≥ 8`
      have hm8 : 8 ≤ m := by omega
      have hnd_m1 : ¬ (m - 1) ∣ (2 * m + 1) * (2 * m + 1 - 1) := by
        set t := m - 1
        have hc_eq : 2 * m + 1 = 2 * t + 3 := by omega
        have hc1_eq : 2 * m + 1 - 1 = 2 * t + 2 := by omega
        rw [hc1_eq, hc_eq]
        have hid : (2 * t + 3) * (2 * t + 2) = t * (4 * t + 10) + 6 := by ring
        rw [hid]
        intro hdvd
        have h6 : t ∣ 6 := (Nat.dvd_add_right (dvd_mul_right t (4 * t + 10))).mp hdvd
        have htle : t ≤ 6 := Nat.le_of_dvd (by decide) h6
        omega
      have hq_le : q ≤ m - 1 := leastNonDiv_le_of_not_dvd hk (by omega) hnd_m1
      have hq_lt_c : q < 2 * m + 1 := by omega
      have hq1_lt_c : q + 1 < 2 * m + 1 := by omega
      by_contra hboth
      have hdvdA : (2 * m + 1 - q) ∣ (2 * m + 1) * (2 * m + 1 - 1) :=
        Classical.not_not.mp fun hnd => hboth (Or.inl ⟨hq_lt_c, hnd⟩)
      have hdvdB : (2 * m + 1 - 1 - q) ∣ (2 * m + 1) * (2 * m + 1 - 1) :=
        Classical.not_not.mp fun hnd => hboth (Or.inr ⟨hq1_lt_c, hnd⟩)
      set x := 2 * m + 1 - 1 - q
      have hx1_eq : 2 * m + 1 - q = x + 1 := by omega
      rw [hx1_eq] at hdvdA
      have hidA : (2 * m + 1) * (2 * m + 1 - 1) = (x + 1) * (x + 2 * q) + q * (q - 1) := by
        set u := q - 1
        have hq_u : q = u + 1 := by omega
        have hc_eq : 2 * m + 1 = (x + 1) + u + 1 := by omega
        have hc1_eq : 2 * m + 1 - 1 = (x + 1) + u := by omega
        rw [hc1_eq, hc_eq, hq_u]
        ring
      have hidB : (2 * m + 1) * (2 * m + 1 - 1) = x * (x + 2 * q + 1) + q * (q + 1) := by
        have hc_eq : 2 * m + 1 = x + q + 1 := by omega
        have hc1_eq : 2 * m + 1 - 1 = x + q := by omega
        rw [hc1_eq, hc_eq]
        ring
      have hdvd_qq1 : (x + 1) ∣ q * (q - 1) := by
        rw [hidA] at hdvdA
        exact (Nat.dvd_add_right (dvd_mul_right (x + 1) (x + 2 * q))).mp hdvdA
      have hdvd_qq2 : x ∣ q * (q + 1) := by
        rw [hidB] at hdvdB
        exact (Nat.dvd_add_right (dvd_mul_right x (x + 2 * q + 1))).mp hdvdB
      rcases coprime_succ_or_coprime_leastNonDiv hk x with hcop1 | hcop0
      · have hle1 : x + 1 ≤ q - 1 :=
          Nat.le_of_dvd (by omega) (hcop1.dvd_of_dvd_mul_left hdvd_qq1)
        omega
      · have hle0 : x ≤ q + 1 :=
          Nat.le_of_dvd (by omega) (hcop0.dvd_of_dvd_mul_left hdvd_qq2)
        omega
  · -- Remaining small cases `12 ≤ c < 16`: `c ∈ {12, 13, 14, 15}`
    have hc_small : c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
    rcases hc_small with rfl | rfl | rfl | rfl
    · have hq_eq : q = 5 := leastNonDiv_eq_of_spec hk (by decide) (by decide)
        (fun d hd1 hd2 => by interval_cases d <;> decide)
      left; rw [hq_eq]; decide
    · have hq_eq : q = 5 := leastNonDiv_eq_of_spec hk (by decide) (by decide)
        (fun d hd1 hd2 => by interval_cases d <;> decide)
      left; rw [hq_eq]; decide
    · have hq_eq : q = 3 := leastNonDiv_eq_of_spec hk (by decide) (by decide)
        (fun d hd1 hd2 => by interval_cases d <;> decide)
      left; rw [hq_eq]; decide
    · have hq_eq : q = 4 := leastNonDiv_eq_of_spec hk (by decide) (by decide)
        (fun d hd1 hd2 => by interval_cases d <;> decide)
      left; rw [hq_eq]; decide

/-! ### Section 4: Prime-power extraction and `p`-adic remainder obstruction -/

private lemma exists_prime_pow_padicValNat_succ_dvd_of_not_dvd {M k : ℕ}
    (hM : 0 < M) (hk : 0 < k) (hndvd : ¬ M ∣ k) :
    ∃ p : ℕ, p.Prime ∧
      p ^ (padicValNat p k + 1) ∣ M ∧
      ¬ p ^ (padicValNat p k + 1) ∣ k := by
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hnotle : ¬ (∀ p : ℕ, M.factorization p ≤ k.factorization p) := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hM0 hk0).mp hle)
  rcases Classical.not_forall.mp hnotle with ⟨p, hp_not_le⟩
  have hlt : k.factorization p < M.factorization p := Nat.lt_of_not_le hp_not_le
  have hp : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime M hnp] at hlt
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hfk_eq : k.factorization p = padicValNat p k :=
    le_antisymm
      ((padicValNat_dvd_iff_le hk0).mp (Nat.ordProj_dvd k p))
      ((hp.pow_dvd_iff_le_factorization hk0).mp pow_padicValNat_dvd)
  rw [hfk_eq] at hlt
  refine ⟨p, hp, ?_, ?_⟩
  · exact dvd_trans (Nat.pow_dvd_pow p hlt) (Nat.ordProj_dvd M p)
  · intro hpow_k
    have hle := (padicValNat_dvd_iff_le hk0).mp hpow_k
    omega

/-- For every `c ≥ 12`, the signed root enumerator at the canonical exponent `k = c * (c - 1)` is
nonzero. -/
theorem signedRootCount_mul_pred_ne_zero_of_ge_12 {c : ℕ} (hc : 12 ≤ c) :
    signedRootCount (c * (c - 1)) c ≠ 0 := by
  have hk : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
  have hdich := dichotomy_leastNonDiv_of_ge_12 hc hk
  set k := c * (c - 1)
  set q := leastNonDiv k hk
  have hq3 : 3 ≤ q := leastNonDiv_ge_3_of_2_dvd hk (two_dvd_mul_pred (by omega))
  have hlow : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ k :=
    fun _ hd1 hlt => dvd_of_lt_leastNonDiv hk hd1 hlt
  have hndvd_q : ¬ q ∣ k := not_dvd_leastNonDiv hk
  rcases hdich with ⟨hq_lt, hndA⟩ | ⟨hq1_lt, hndB⟩
  · -- Case A: `c - q > 0` and `¬ (c - q) ∣ k`
    obtain ⟨p, hp, hq1_dvd, hq1_ndvd⟩ :=
      exists_prime_pow_padicValNat_succ_dvd_of_not_dvd (by omega : 0 < c - q) hk hndA
    have : Fact p.Prime := ⟨hp⟩
    set q₁ := p ^ (padicValNat p k + 1)
    have hq1_ge2 : 2 ≤ q₁ := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero _) p)
    have hq_le_q1 : q ≤ q₁ := leastNonDiv_le_of_not_dvd hk hq1_ge2 hq1_ndvd
    set R := (c - q) / q₁
    have hRq1 : R * q₁ = c - q := Nat.div_mul_cancel hq1_dvd
    have hR1 : 1 ≤ R := by
      rcases Nat.eq_zero_or_pos R with h0 | hpos
      · rw [h0, zero_mul] at hRq1; omega
      · exact hpos
    have hc_eq : R * q₁ + q = c := by omega
    have hq_ne_q1 : q ≠ q₁ := by
      intro heq
      have hcdvd : q₁ ∣ c := ⟨R + 1, by rw [← hc_eq, heq]; ring⟩
      exact hq1_ndvd (dvd_trans hcdvd (dvd_mul_right c (c - 1)))
    have hq_lt_q1 : q < q₁ := lt_of_le_of_ne hq_le_q1 hq_ne_q1
    have hTq := signedRootCount_at_leastNonDiv hk hq3 hlow hndvd_q
    have hgap :
        (padicValInt p (signedRootCount k q) : ℤ) - (padicValNat p (Nat.factorial q) : ℤ) <
          ((padicValNat p k + 1 + padicValNat p R : ℕ) : ℤ) := by
      have hle0 := hTq.2 p
      omega
    have hres := padicValInt_signedRootCount_eq_of_rem hk hR1 hq_lt_q1 hTq.1 hgap
    have hne := hres.1
    rwa [hc_eq] at hne
  · -- Case B: `c - 1 - q > 0` and `¬ (c - 1 - q) ∣ k`
    obtain ⟨p, hp, hq1_dvd, hq1_ndvd⟩ :=
      exists_prime_pow_padicValNat_succ_dvd_of_not_dvd (by omega : 0 < c - 1 - q) hk hndB
    have : Fact p.Prime := ⟨hp⟩
    set q₁ := p ^ (padicValNat p k + 1)
    have hq1_ge2 : 2 ≤ q₁ := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero _) p)
    have hq_le_q1 : q ≤ q₁ := leastNonDiv_le_of_not_dvd hk hq1_ge2 hq1_ndvd
    set R := (c - 1 - q) / q₁
    have hRq1 : R * q₁ = c - 1 - q := Nat.div_mul_cancel hq1_dvd
    have hR1 : 1 ≤ R := by
      rcases Nat.eq_zero_or_pos R with h0 | hpos
      · rw [h0, zero_mul] at hRq1; omega
      · exact hpos
    have hc_eq : R * q₁ + (q + 1) = c := by omega
    have hq_ne_q1 : q ≠ q₁ := by
      intro heq
      have hc1dvd : q₁ ∣ c - 1 := ⟨R + 1, by
        have h1 : c - 1 = R * q₁ + q := by omega
        rw [h1, heq]; ring⟩
      exact hq1_ndvd (dvd_trans hc1dvd (dvd_mul_left (c - 1) c))
    have hq1_ne_q1 : q + 1 ≠ q₁ := by
      intro heq
      have hcdvd : q₁ ∣ c := ⟨R + 1, by rw [← hc_eq, heq]; ring⟩
      exact hq1_ndvd (dvd_trans hcdvd (dvd_mul_right c (c - 1)))
    have hq1_lt_q1 : q + 1 < q₁ := by omega
    have hTq1 := signedRootCount_at_leastNonDiv_succ hk hq3 hlow hndvd_q
    have hgap :
        (padicValInt p (signedRootCount k (q + 1)) : ℤ) -
            (padicValNat p (Nat.factorial (q + 1)) : ℤ) <
          ((padicValNat p k + 1 + padicValNat p R : ℕ) : ℤ) := by
      have hle0 := hTq1.2 p
      omega
    have hres := padicValInt_signedRootCount_eq_of_rem hk hR1 hq1_lt_q1 hTq1.1 hgap
    have hne := hres.1
    rwa [hc_eq] at hne

end LeastNonDiv

/-! ### Section 5: Complete classifications of canonical zeros and universally sufficient `c` -/

/-- For every `c ≥ 2` outside `{2, 3, 4, 5, 6, 7, 9, 10}`, `signedRootCount (c * (c - 1)) c ≠ 0`. -/
theorem signedRootCount_mul_pred_ne_zero_of_not_mem_small {c : ℕ} (hc : 2 ≤ c)
    (hnot : c ∉ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ)) :
    signedRootCount (c * (c - 1)) c ≠ 0 := by
  by_cases h12 : 12 ≤ c
  · exact signedRootCount_mul_pred_ne_zero_of_ge_12 h12
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
    have hc8_11 : c = 8 ∨ c = 11 := by omega
    rcases hc8_11 with rfl | rfl
    · exact signedRootCount_56_8_ne_zero_and_val.1
    · exact signedRootCount_110_11_ne_zero_and_val.1

/-- **Canonical Product Zero Classification**:
For every `c ≥ 2`, `signedRootCount (c * (c - 1)) c = 0` holds if and only if
`c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`. -/
theorem signedRootCount_mul_pred_eq_zero_iff {c : ℕ} (hc : 2 ≤ c) :
    signedRootCount (c * (c - 1)) c = 0 ↔
      c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ) := by
  constructor
  · intro h0
    by_contra hnot
    exact signedRootCount_mul_pred_ne_zero_of_not_mem_small hc hnot h0
  · intro hmem
    have hk : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
    exact (signedRootCount_eq_zero_iff_dvd_of_mem_small hk hmem).mpr dvd_rfl

/-- **Exact Set of Universally Sufficient Values of `c` (`SignedRootSufficiencyExactSet`)**:
For every `c ≥ 2`, divisibility `c * (c - 1) ∣ k` implies `signedRootCount k c = 0` for all
positive integers `k` if and only if `c ∈ {2, 3, 4, 5, 6, 7, 9, 10}`. -/
theorem forall_dvd_signedRootCount_eq_zero_iff {c : ℕ} (hc : 2 ≤ c) :
    (∀ k : ℕ, 0 < k → c * (c - 1) ∣ k → signedRootCount k c = 0) ↔
      c ∈ ({2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ) := by
  constructor
  · intro hall
    have hk : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
    exact (signedRootCount_mul_pred_eq_zero_iff hc).mp (hall (c * (c - 1)) hk dvd_rfl)
  · intro hmem k hk hdvd
    exact (signedRootCount_eq_zero_iff_dvd_of_mem_small hk hmem).mpr hdvd

end TruthMines.Results.PermRootParity
