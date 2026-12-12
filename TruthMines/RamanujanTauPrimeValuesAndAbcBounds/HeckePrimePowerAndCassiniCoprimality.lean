import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic
import TruthMines.RamanujanTauPrimeValuesAndAbcBounds.JacobiCubeAndTauOddSquareParity

/-!
# Hecke Prime-Power Reduction, Exact Coprimality, Cassini–Simson Determinants, and All-Layer Floors

This module connects our unconditional Odd-Square Parity Theorem (`odd_ramanujanTau_iff_exists_odd_sq`)
to the normalized weight-twelve Hecke recurrence (`Mordell 1917`), establishing:

1. **Unconditional Parity Discharge & Complete Prime-Power Reduction** (`Proposition 6` and
   `Proposition 7` of Angdinata, Chen, Ono et al., `arXiv:2603.29970v3`): any odd prime value
   `|τ(n)| = ℓ` occurs exclusively at `n = p^{2k}` for an odd prime `p` and `k ≥ 1`, plus an
   unconditional elementary proof that `τ(p^2) ≠ 1` for every prime `p`.
2. **Exact Base-Value Prime Distinctness and Coprimality**: whenever `p` and `ℓ` are primes with
   `|τ(p^m)| = ℓ` and `m ≥ 2`, `p ≠ ℓ`, hence `IsCoprime ((p : ℤ)^s) ((ℓ : ℤ)^t)`. This eliminates
   the `d = gcd(a, b) ≤ X` and `d ≤ 4 X` losses in `Lemma 5` of `arXiv:2603.29970v3` (`d = 1` at
   `k = 1`, and `d ∣ 5` at `k = 2`).
3. **Cassini–Simson Hecke Determinant Identity and Squared Eigenvalue Divisibility**:
   `τ(p^{r+1})^2 - τ(p^r) τ(p^{r+2}) = p^{11(r+1)}` and `(τ p)^2 ∣ τ(p^{2k-1}) τ(p^{2k+1})`.
4. **Universal All-Layer Small-Eigenvalue Hecke Floor**: for every `k ≥ 1`,
   `k(k + 1) τ(p)^2 ≤ p^{11} → p^{11 k} ≤ 2 |τ(p^{2k})|`, so any small value `2 |τ(p^{2k})| < p^{11 k}`
   forces `p^{11} < k(k + 1) τ(p)^2`.
-/

set_option autoImplicit false

namespace TruthMines.RamanujanTauPrimeValuesAndAbcBounds

/-! ## Weight-twelve Hecke sequences and unconditional parity instantiation -/

/-- Odd-square parity characterization `Odd (τ n) ↔ ∃ k, n = (2k + 1)^2`. -/
def IsOddSquareParitySeq (τ : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, Odd (τ n) ↔ ∃ k : ℕ, n = (2 * k + 1) ^ 2

/-- `ramanujanTau` unconditionally satisfies `IsOddSquareParitySeq` by Jacobi's cube identity. -/
theorem isOddSquareParitySeq_ramanujanTau : IsOddSquareParitySeq ramanujanTau :=
  odd_ramanujanTau_iff_exists_odd_sq

/-- Normalized level-one weight-twelve integer Hecke eigenform recurrence (Mordell 1917). -/
structure IsWeightTwelveHeckeEigenSeq (τ : ℕ → ℤ) : Prop where
  tau_one : τ 1 = 1
  tau_mul_coprime : ∀ {m n : ℕ}, m.Coprime n → τ (m * n) = τ m * τ n
  tau_prime_pow_succ : ∀ {p r : ℕ}, p.Prime →
    τ (p ^ (r + 2)) = τ p * τ (p ^ (r + 1)) - (p : ℤ) ^ 11 * τ (p ^ r)

/-- Non-occurrence of `±1` for `n ≥ 2` (Lygeros–Rozier 2013; Balakrishnan–Craig–Ono 2022). -/
def NoUnitValuesAfterOne (τ : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → |τ n| ≠ 1

/-! ## Low-degree Hecke polynomials and unconditional `τ(p^2) ≠ 1` -/

lemma hecke_tau_prime_sq {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) :
    τ (p ^ 2) = (τ p) ^ 2 - (p : ℤ) ^ 11 := by
  have h := hH.tau_prime_pow_succ (r := 0) hp
  simp only [zero_add, pow_one, pow_zero, hH.tau_one, mul_one] at h
  linarith

lemma hecke_tau_prime_cube {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) :
    τ (p ^ 3) = τ p * ((τ p) ^ 2 - 2 * (p : ℤ) ^ 11) := by
  have h := hH.tau_prime_pow_succ (r := 1) hp
  simp only [ Nat.reduceAdd, pow_one] at h
  rw [h, hecke_tau_prime_sq hH hp]
  ring

lemma hecke_tau_prime_fourth {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) :
    τ (p ^ 4) = (τ p) ^ 4 - 3 * (p : ℤ) ^ 11 * (τ p) ^ 2 + (p : ℤ) ^ 22 := by
  have h := hH.tau_prime_pow_succ (r := 2) hp
  simp only [Nat.reduceAdd] at h
  rw [h, hecke_tau_prime_cube hH hp, hecke_tau_prime_sq hH hp]
  ring

/-- Completing the square on `τ(p^4)` yields the hyperelliptic twist `(2 τ(p)^2 - 3 p^{11})^2 = 5 p^{22} + 4 τ(p^4)`. -/
lemma hecke_fourth_discriminant_identity {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) :
    (2 * (τ p) ^ 2 - 3 * (p : ℤ) ^ 11) ^ 2 = 5 * (p : ℤ) ^ 22 + 4 * τ (p ^ 4) := by
  rw [hecke_tau_prime_fourth hH hp]
  ring

/-- Unconditional elementary exclusion of `+1` on prime squares: `τ(p^2) ≠ 1` for every prime `p`. -/
theorem hecke_tau_prime_sq_ne_one {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) : τ (p ^ 2) ≠ 1 := by
  intro h1
  have hsq : (τ p) ^ 2 = (p : ℤ) ^ 11 + 1 := by
    have := hecke_tau_prime_sq hH hp
    linarith
  set u : ℕ := (τ p).natAbs
  have hu_int : ((u : ℤ) ^ 2) = (p : ℤ) ^ 11 + 1 := by
    dsimp [u]
    rw [Int.natAbs_sq, hsq]
  have hu_nat : u ^ 2 = p ^ 11 + 1 := by exact_mod_cast hu_int
  have hp_ge : 2 ≤ p := hp.two_le
  have hp_pow : 2048 ≤ p ^ 11 := by
    calc
      2048 = 2 ^ 11 := by norm_num
      _ ≤ p ^ 11 := Nat.pow_le_pow_left hp_ge 11
  have hu_ge : 45 ≤ u := by nlinarith
  have hfac : (u - 1) * (u + 1) = p ^ 11 := by
    zify [(by omega : 1 ≤ u)]
    have : ((u : ℤ) - 1) * ((u : ℤ) + 1) = (u : ℤ) ^ 2 - 1 := by ring
    linarith
  have hdvd_minus : p ∣ (u - 1) := by
    set q : ℕ := (u - 1).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_u : q ∣ (u - 1) := Nat.minFac_dvd (u - 1)
    have hq_dvd_pow : q ∣ p ^ 11 := dvd_trans hq_dvd_u ⟨u + 1, hfac.symm⟩
    have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow hq_dvd_pow
    have hqp : p = q := (hp.dvd_iff_eq hq_prime.ne_one).mp hq_dvd_p
    rwa [hqp]
  have hdvd_plus : p ∣ (u + 1) := by
    set q : ℕ := (u + 1).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_u : q ∣ (u + 1) := Nat.minFac_dvd (u + 1)
    have hq_dvd_pow : q ∣ p ^ 11 := dvd_trans hq_dvd_u ⟨u - 1, by rw [mul_comm, hfac]⟩
    have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow hq_dvd_pow
    have hqp : p = q := (hp.dvd_iff_eq hq_prime.ne_one).mp hq_dvd_p
    rwa [hqp]
  have hdvd_two : p ∣ 2 := by
    have hsub : (u + 1) - (u - 1) = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hdvd_plus hdvd_minus
  have hp_le_two : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd_two
  have hp_eq_two : p = 2 := by omega
  subst hp_eq_two
  have hu_val : u ^ 2 = 2049 := by norm_num at hu_nat; exact hu_nat
  rcases le_or_gt u 45 with hle | hgt
  · have : u ^ 2 ≤ 2025 := by nlinarith
    omega
  · have h46 : 46 ≤ u := by omega
    have : 2116 ≤ u ^ 2 := by nlinarith
    omega

/-! ## Complete prime-power reduction (`Proposition 7` of `arXiv:2603.29970v3`) -/

private lemma extract_prime_pow_factor {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ a m : ℕ, n = p ^ a * m ∧ ¬ (p ∣ m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨n', rfl⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hn'pos : 1 ≤ n' := by
        rcases eq_or_lt_of_le (Nat.zero_le n') with rfl | hpos
        · simp at hn
        · omega
      have hn'lt : n' < p * n' := by nlinarith
      rcases ih n' hn'lt hn'pos with ⟨a, m, hnm, hnot⟩
      refine ⟨a + 1, m, ?_, hnot⟩
      rw [hnm, pow_succ']
      ring
    · exact ⟨0, n, by simp, hdvd⟩

private lemma even_exp_of_prime_pow_mul_eq_sq {p : ℕ} (hp : p.Prime) :
    ∀ a : ℕ, ∀ {m s : ℕ}, p ^ a * m = s ^ 2 → ¬ (p ∣ m) → Even a := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro m s heq hnot
    rcases a with _ | a1
    · exact ⟨0, rfl⟩
    · rcases a1 with _ | b
      · exfalso
        rw [pow_one] at heq
        have hp_s2 : p ∣ s ^ 2 := ⟨m, heq.symm⟩
        have hp_s : p ∣ s := hp.dvd_of_dvd_pow hp_s2
        rcases hp_s with ⟨t, rfl⟩
        have hmul : p * m = p * (p * t ^ 2) := by
          calc
            p * m = (p * t) ^ 2 := heq
            _ = p * (p * t ^ 2) := by ring
        have hm : m = p * t ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos hmul
        exact hnot ⟨t ^ 2, hm⟩
      · have hp_s2 : p ∣ s ^ 2 := by
          refine ⟨p ^ (b + 1) * m, ?_⟩
          calc
            s ^ 2 = p ^ (b + 2) * m := heq.symm
            _ = p * (p ^ (b + 1) * m) := by rw [pow_succ']; ring
        rcases hp.dvd_of_dvd_pow hp_s2 with ⟨t, rfl⟩
        have hmul : p ^ 2 * (p ^ b * m) = p ^ 2 * t ^ 2 := by
          calc
            p ^ 2 * (p ^ b * m) = p ^ (b + 2) * m := by
              rw [show b + 2 = 2 + b by omega, pow_add]; ring
            _ = (p * t) ^ 2 := heq
            _ = p ^ 2 * t ^ 2 := by ring
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        have hred : p ^ b * m = t ^ 2 := Nat.eq_of_mul_eq_mul_left hp2_pos hmul
        rcases ih b (by omega) hred hnot with ⟨k, rfl⟩
        exact ⟨k + 1, by omega⟩

/-- **Prime-Power Reduction (`Proposition 7` of Angdinata, Chen, Ono et al., `arXiv:2603.29970v3`)**:
For any weight-twelve Hecke eigen-sequence `τ` satisfying odd-square parity and non-occurrence of
`±1` after `n = 1`, if `|τ(n)| = ℓ` is an odd prime (`1 ≤ n`), then `n = p^{2k}` for an odd prime
`p` and `k ≥ 1`. -/
theorem prime_value_implies_odd_prime_even_pow {τ : ℕ → ℤ}
    (hH : IsWeightTwelveHeckeEigenSeq τ)
    (hPar : IsOddSquareParitySeq τ)
    (hNoUnit : NoUnitValuesAfterOne τ)
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hval : |τ n| = (ℓ : ℤ)) :
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ n = p ^ (2 * k) := by
  have hℓ_ge_three : 3 ≤ ℓ := by
    rcases hℓ_odd with ⟨t, ht⟩
    have := hℓ.two_le
    omega
  have hodd_tau : Odd (τ n) := by
    rcases hℓ_odd with ⟨t, ht⟩
    rcases abs_cases (τ n) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hval, ht] at h1
      refine ⟨(t : ℤ), ?_⟩
      push_cast at h1 ⊢
      linarith
    · rw [hval, ht] at h1
      have htau : τ n = 2 * (- (t : ℤ) - 1) + 1 := by push_cast at h1; linarith
      exact ⟨- (t : ℤ) - 1, htau⟩
  rcases (hPar n).mp hodd_tau with ⟨u, hn_sq⟩
  have hn_ge_two : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    rw [hH.tau_one] at hval
    norm_num at hval
    omega
  set p : ℕ := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
  have hp_odd : Odd p := by
    rcases Nat.even_or_odd p with ⟨v, hv⟩ | hodd
    · exfalso
      have h2_p : 2 ∣ p := ⟨v, by omega⟩
      have h2_n : 2 ∣ n := dvd_trans h2_p hp_dvd_n
      rcases h2_n with ⟨w, hw⟩
      have hodd_n : Odd n := ⟨2 * u ^ 2 + 2 * u, by rw [hn_sq]; ring⟩
      rcases hodd_n with ⟨z, hz⟩
      omega
    · exact hodd
  rcases extract_prime_pow_factor hp_prime n hn with ⟨a, m, hnm, hnot_dvd⟩
  have ha_pos : 1 ≤ a := by
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hpos
    · exfalso
      simp at hnm
      rw [← hnm] at hnot_dvd
      exact hnot_dvd hp_dvd_n
    · omega
  have heven_a : Even a :=
    even_exp_of_prime_pow_mul_eq_sq hp_prime a (hnm.symm.trans hn_sq) hnot_dvd
  rcases heven_a with ⟨k, ha_eq⟩
  have hk_pos : 1 ≤ k := by omega
  have hcop_pm : p.Coprime m := hp_prime.coprime_iff_not_dvd.mpr hnot_dvd
  have hcop_pow : (p ^ a).Coprime m := hcop_pm.pow_left a
  have hmul_tau : τ n = τ (p ^ a) * τ m := by
    rw [hnm]
    exact hH.tau_mul_coprime hcop_pow
  have habs_mul : |τ (p ^ a)| * |τ m| = (ℓ : ℤ) := by
    rw [← abs_mul, ← hmul_tau, hval]
  have hnat_mul : (τ (p ^ a)).natAbs * (τ m).natAbs = ℓ := by
    have hcast : (((τ (p ^ a)).natAbs * (τ m).natAbs : ℕ) : ℤ) = (ℓ : ℤ) := by
      rw [Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs, habs_mul]
    exact_mod_cast hcast
  have hpa_ge_two : 2 ≤ p ^ a := by
    calc
      2 ≤ p ^ 1 := by rw [pow_one]; exact hp_prime.two_le
      _ ≤ p ^ a := Nat.pow_le_pow_right hp_prime.pos ha_pos
  have hpa_ne_one : |τ (p ^ a)| ≠ 1 := hNoUnit (p ^ a) hpa_ge_two
  have hdvd_ell : (τ (p ^ a)).natAbs ∣ ℓ := ⟨(τ m).natAbs, hnat_mul.symm⟩
  rcases (Nat.dvd_prime hℓ).mp hdvd_ell with hpa_one | hpa_ell
  · exfalso
    apply hpa_ne_one
    rw [← Int.natCast_natAbs, hpa_one]
    rfl
  · rw [hpa_ell] at hnat_mul
    have hm_abs_one : (τ m).natAbs = 1 := by
      have h1 : ℓ * (τ m).natAbs = ℓ * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hℓ.pos h1
    have hm_val_one : |τ m| = 1 := by
      rw [← Int.natCast_natAbs, hm_abs_one]
      rfl
    have hm_lt_two : m < 2 := by
      by_contra hge
      exact hNoUnit m (by omega) hm_val_one
    have hm_pos : 1 ≤ m := by
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
      · simp at hnm; omega
      · omega
    have hm_eq_one : m = 1 := by omega
    refine ⟨p, k, hp_prime, hp_odd, hk_pos, ?_⟩
    rw [hnm, hm_eq_one, mul_one, ha_eq]
    ring_nf

/-- Direct instantiation on canonical `ramanujanTau`, with `IsOddSquareParitySeq ramanujanTau`
discharged unconditionally by `isOddSquareParitySeq_ramanujanTau`. -/
theorem ramanujanTau_prime_value_implies_odd_prime_even_pow
    (hH : IsWeightTwelveHeckeEigenSeq ramanujanTau)
    (hNoUnit : NoUnitValuesAfterOne ramanujanTau)
    {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hval : |ramanujanTau n| = (ℓ : ℤ)) :
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ n = p ^ (2 * k) :=
  prime_value_implies_odd_prime_even_pow hH isOddSquareParitySeq_ramanujanTau hNoUnit
    hn hℓ hℓ_odd hval

/-! ## Exact base-value prime distinctness and coprimality (`p ≠ ℓ`, `d = 1` and `d ∣ 5`) -/

/-- Congruence `τ(p^r) ≡ τ(p)^r (mod p^{11})` for every `r : ℕ`. -/
lemma hecke_tau_prime_pow_mod_base_pow {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, (p : ℤ) ^ 11 ∣ (τ (p ^ r) - (τ p) ^ r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | r1
    · simp [hH.tau_one]
    · rcases r1 with _ | m
      · simp
      · have hstep := hH.tau_prime_pow_succ (r := m) hp
        have hid : τ (p ^ (m + 2)) - (τ p) ^ (m + 2) =
            τ p * (τ (p ^ (m + 1)) - (τ p) ^ (m + 1)) - (p : ℤ) ^ 11 * τ (p ^ m) := by
          rw [hstep]
          ring
        rw [hid]
        have h1 := ih (m + 1) (by omega)
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_right _ _)

/-- If `p ∣ τ(p)`, then `p^2 ∣ τ(p^{r+2})` for every `r : ℕ`. -/
lemma hecke_prime_sq_dvd_pow_of_dvd_tau {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ τ p) :
    ∀ r : ℕ, ((p : ℤ) ∣ τ (p ^ (r + 1))) ∧ ((p : ℤ) ^ 2 ∣ τ (p ^ (r + 2))) := by
  intro r
  induction r with
  | zero =>
    refine ⟨by simpa using hdvd, ?_⟩
    rw [zero_add, hecke_tau_prime_sq hH hp]
    have hsq : (p : ℤ) ^ 2 ∣ (τ p) ^ 2 := pow_dvd_pow_of_dvd hdvd 2
    have h11 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 11 := pow_dvd_pow (p : ℤ) (by omega)
    exact dvd_sub hsq h11
  | succ r ih =>
    have h1 : (p : ℤ) ∣ τ (p ^ (r + 2)) :=
      dvd_trans (dvd_pow_self (p : ℤ) (by omega : 2 ≠ 0)) ih.2
    refine ⟨h1, ?_⟩
    rw [hH.tau_prime_pow_succ (r := r + 1) hp]
    have hfirst : (p : ℤ) ^ 2 ∣ τ p * τ (p ^ (r + 2)) := dvd_mul_of_dvd_right ih.2 _
    have hsecond : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 11 * τ (p ^ (r + 1)) :=
      dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
    exact dvd_sub hfirst hsecond

/-- **Exact Base-Value Prime Distinctness**:
If `p` and `ℓ` are primes, `2 ≤ m`, and `|τ(p^m)| = ℓ`, then `p ≠ ℓ`. -/
theorem hecke_base_prime_ne_value_prime {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p ℓ m : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hm : 2 ≤ m)
    (hval : |τ (p ^ m)| = (ℓ : ℤ)) :
    p ≠ ℓ := by
  intro hpeq
  subst hpeq
  have hp_dvd_val : (p : ℤ) ∣ τ (p ^ m) := by
    rcases abs_cases (τ (p ^ m)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨1, by linarith⟩
    · exact ⟨-1, by linarith⟩
  have hp_dvd_11 : (p : ℤ) ∣ (p : ℤ) ^ 11 := dvd_pow_self (p : ℤ) (by omega)
  have hmod : (p : ℤ) ∣ (τ (p ^ m) - (τ p) ^ m) :=
    dvd_trans hp_dvd_11 (hecke_tau_prime_pow_mod_base_pow hH hp m)
  have hp_dvd_pow : (p : ℤ) ∣ (τ p) ^ m := by
    have : (τ p) ^ m = τ (p ^ m) - (τ (p ^ m) - (τ p) ^ m) := by ring
    rw [this]
    exact dvd_sub hp_dvd_val hmod
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_tau : (p : ℤ) ∣ τ p := hp_int_prime.dvd_of_dvd_pow hp_dvd_pow
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
  have hp2_dvd : (p : ℤ) ^ 2 ∣ τ (p ^ (r + 2)) :=
    (hecke_prime_sq_dvd_pow_of_dvd_tau hH hp hp_dvd_tau r).2
  have hnat_abs : (τ (p ^ (r + 2))).natAbs = p := by
    have : ((τ (p ^ (r + 2))).natAbs : ℤ) = (p : ℤ) := by
      rw [Int.natCast_natAbs, hval]
    exact_mod_cast this
  have hnat_dvd : p ^ 2 ∣ p := by
    have hd := Int.natAbs_dvd_natAbs.mpr hp2_dvd
    simpa [hnat_abs] using hd
  have hp_le : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hnat_dvd
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- Exact coprimality `IsCoprime ((p : ℤ)^s) ((ℓ : ℤ)^t)` and `IsCoprime ((p : ℤ)^s) (τ (p^m))`
whenever `|τ(p^m)| = ℓ` is prime (`m ≥ 2`), eliminating the `d ≤ X` GCD loss at `k = 1`. -/
theorem hecke_coprime_prime_pow_and_prime_value {τ : ℕ → ℤ}
    (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p ℓ m : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hm : 2 ≤ m)
    (hval : |τ (p ^ m)| = (ℓ : ℤ)) (s t : ℕ) :
    IsCoprime ((p : ℤ) ^ s) ((ℓ : ℤ) ^ t) ∧ IsCoprime ((p : ℤ) ^ s) (τ (p ^ m)) := by
  have hne : p ≠ ℓ := hecke_base_prime_ne_value_prime hH hp hℓ hm hval
  have hnat_cop : p.Coprime ℓ := (Nat.coprime_primes hp hℓ).mpr hne
  have hint_cop : IsCoprime (p : ℤ) (ℓ : ℤ) := Nat.Coprime.isCoprime hnat_cop
  refine ⟨hint_cop.pow, ?_⟩
  have hpow_l : IsCoprime ((p : ℤ) ^ s) (ℓ : ℤ) := hint_cop.pow_left
  rcases abs_cases (τ (p ^ m)) with ⟨h1, _⟩ | ⟨h1, _⟩
  · have htau : τ (p ^ m) = (ℓ : ℤ) := by linarith
    rwa [htau]
  · have htau : τ (p ^ m) = - (ℓ : ℤ) := by linarith
    rw [htau]
    exact hpow_l.neg_right

/-- Exact `k = 2` GCD bound: for odd primes `p, ℓ` with `|τ(p^4)| = ℓ`,
`Int.gcd (5 * p^{22}) (4 * τ(p^4))` divides `5` (so `d ∈ {1, 5}`, never `4 X`). -/
theorem hecke_fourth_layer_gcd_dvd_five {τ : ℕ → ℤ}
    (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p ℓ : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hℓ : ℓ.Prime)
    (hval : |τ (p ^ 4)| = (ℓ : ℤ)) :
    Int.gcd (5 * (p : ℤ) ^ 22) (4 * τ (p ^ 4)) ∣ 5 := by
  have hcop_p_tau : IsCoprime ((p : ℤ) ^ 22) (τ (p ^ 4)) :=
    (hecke_coprime_prime_pow_and_prime_value hH hp hℓ (by omega) hval 22 1).2
  have hp_ne_two : p ≠ 2 := by
    rcases hp_odd with ⟨u, hu⟩
    omega
  have hcop_p_two : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp_ne_two
  have hcop_p_four : IsCoprime ((p : ℤ) ^ 22) (4 : ℤ) := by
    have hc : IsCoprime (p : ℤ) (2 : ℤ) := Nat.Coprime.isCoprime hcop_p_two
    have hc4 : IsCoprime ((p : ℤ) ^ 22) ((2 : ℤ) ^ 2) := hc.pow
    norm_num at hc4
    exact hc4
  have hcop_p_rhs : IsCoprime ((p : ℤ) ^ 22) (4 * τ (p ^ 4)) :=
    hcop_p_four.mul_right hcop_p_tau
  rcases hcop_p_rhs with ⟨u, v, huv⟩
  set g : ℕ := Int.gcd (5 * (p : ℤ) ^ 22) (4 * τ (p ^ 4))
  have hg1 : (g : ℤ) ∣ 5 * (p : ℤ) ^ 22 := Int.gcd_dvd_left _ _
  have hg2 : (g : ℤ) ∣ 4 * τ (p ^ 4) := Int.gcd_dvd_right _ _
  have h5_comb : (5 : ℤ) = u * (5 * (p : ℤ) ^ 22) + (5 * v) * (4 * τ (p ^ 4)) := by
    calc
      (5 : ℤ) = 5 * (u * (p : ℤ) ^ 22 + v * (4 * τ (p ^ 4))) := by rw [huv, mul_one]
      _ = u * (5 * (p : ℤ) ^ 22) + (5 * v) * (4 * τ (p ^ 4)) := by ring
  have hd_int : (g : ℤ) ∣ (5 : ℤ) := by
    rw [h5_comb]
    exact dvd_add (dvd_mul_of_dvd_right hg1 u) (dvd_mul_of_dvd_right hg2 (5 * v))
  exact Int.ofNat_dvd.mp hd_int

/-! ## Cassini–Simson Hecke identity, odd-power divisibility, and universal all-`k` floor -/

/-- **Cassini–Simson Hecke Determinant Identity**:
`τ(p^{r+1})^2 - τ(p^r) τ(p^{r+2}) = p^{11(r+1)}` for every prime `p` and every `r : ℕ`. -/
theorem hecke_cassini_simson_identity {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (τ (p ^ (r + 1))) ^ 2 - τ (p ^ r) * τ (p ^ (r + 2)) = (p : ℤ) ^ (11 * (r + 1)) := by
  induction r with
  | zero =>
    simp only [zero_add, pow_zero, pow_one, hH.tau_one, one_mul, mul_one]
    rw [hecke_tau_prime_sq hH hp]
    ring
  | succ r ih =>
    rw [hH.tau_prime_pow_succ (r := r + 1) hp]
    have hstep :
        (τ (p ^ (r + 2))) ^ 2 -
            τ (p ^ (r + 1)) * (τ p * τ (p ^ (r + 2)) - (p : ℤ) ^ 11 * τ (p ^ (r + 1))) =
          τ (p ^ (r + 2)) * (τ (p ^ (r + 2)) - τ p * τ (p ^ (r + 1))) +
            (p : ℤ) ^ 11 * (τ (p ^ (r + 1))) ^ 2 := by ring
    rw [hstep]
    have hsub : τ (p ^ (r + 2)) - τ p * τ (p ^ (r + 1)) = - ((p : ℤ) ^ 11 * τ (p ^ r)) := by
      rw [hH.tau_prime_pow_succ (r := r) hp]
      ring
    rw [hsub]
    calc
      τ (p ^ (r + 2)) * (- ((p : ℤ) ^ 11 * τ (p ^ r))) +
          (p : ℤ) ^ 11 * (τ (p ^ (r + 1))) ^ 2
        = (p : ℤ) ^ 11 * ((τ (p ^ (r + 1))) ^ 2 - τ (p ^ r) * τ (p ^ (r + 2))) := by ring
      _ = (p : ℤ) ^ 11 * (p : ℤ) ^ (11 * (r + 1)) := by rw [ih]
      _ = (p : ℤ) ^ (11 * (r + 2)) := by
          rw [← pow_add]
          congr 1
          ring

/-- **Odd-Power Eigenvalue Divisibility**: `τ(p) ∣ τ(p^{2m + 1})` for every `m : ℕ`. -/
theorem hecke_tau_prime_dvd_odd_pow {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, τ p ∣ τ (p ^ (2 * m + 1)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hidx, hH.tau_prime_pow_succ (r := 2 * m + 1) hp]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

/-- For every `k ≥ 1`, `(τ p)^2` divides the Cassini–Simson neighbor product
`τ(p^{2k - 1}) * τ(p^{2k + 1})`. -/
theorem hecke_tau_prime_sq_dvd_cassini_neighbor_prod {τ : ℕ → ℤ}
    (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (τ p) ^ 2 ∣ τ (p ^ (2 * k - 1)) * τ (p ^ (2 * k + 1)) := by
  have hidx : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [sq, hidx]
  exact mul_dvd_mul (hecke_tau_prime_dvd_odd_pow hH hp (k - 1))
    (hecke_tau_prime_dvd_odd_pow hH hp k)

/-- Two-step recurrence for even prime powers:
`τ(p^{2m+4}) = (τ(p)^2 - 2 p^{11}) τ(p^{2m+2}) - p^{22} τ(p^{2m})`. -/
lemma hecke_even_pow_step {τ : ℕ → ℤ} (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p : ℕ} (hp : p.Prime) (m : ℕ) :
    τ (p ^ (2 * m + 4)) =
      ((τ p) ^ 2 - 2 * (p : ℤ) ^ 11) * τ (p ^ (2 * m + 2)) -
        (p : ℤ) ^ 22 * τ (p ^ (2 * m)) := by
  have h1 := hH.tau_prime_pow_succ (r := 2 * m + 2) hp
  have h2 := hH.tau_prime_pow_succ (r := 2 * m + 1) hp
  have h3 := hH.tau_prime_pow_succ (r := 2 * m) hp
  have i1 : (2 * m + 2) + 2 = 2 * m + 4 := by omega
  have i2 : (2 * m + 2) + 1 = 2 * m + 3 := by omega
  have i3 : (2 * m + 1) + 2 = 2 * m + 3 := by omega
  have i4 : (2 * m + 1) + 1 = 2 * m + 2 := by omega
  rw [i1, i2] at h1
  rw [i3, i4] at h2
  rw [h1, h2]
  have hprod : (p : ℤ) ^ 11 * (τ p * τ (p ^ (2 * m + 1))) =
      (p : ℤ) ^ 11 * (τ (p ^ (2 * m + 2)) + (p : ℤ) ^ 11 * τ (p ^ (2 * m))) := by
    congr 1
    linarith
  calc
    τ p * (τ p * τ (p ^ (2 * m + 2)) - (p : ℤ) ^ 11 * τ (p ^ (2 * m + 1))) -
        (p : ℤ) ^ 11 * τ (p ^ (2 * m + 2))
      = (τ p) ^ 2 * τ (p ^ (2 * m + 2)) -
          (p : ℤ) ^ 11 * (τ p * τ (p ^ (2 * m + 1))) -
          (p : ℤ) ^ 11 * τ (p ^ (2 * m + 2)) := by ring
    _ = ((τ p) ^ 2 - 2 * (p : ℤ) ^ 11) * τ (p ^ (2 * m + 2)) -
          (p : ℤ) ^ 22 * τ (p ^ (2 * m)) := by
          rw [hprod]
          ring

/-- **Universal All-Layer Small-Eigenvalue Hecke Floor**:
For every prime `p` and every `k ≥ 1`, if `k(k + 1) τ(p)^2 ≤ p^{11}`, then
`p^{11 k} ≤ 2 * ((-1)^k * τ(p^{2k})) ≤ 2 * |τ(p^{2k})|`. -/
theorem hecke_small_eigenvalue_even_pow_floor {τ : ℕ → ℤ}
    (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hsmall : ((k : ℤ) * ((k : ℤ) + 1)) * (τ p) ^ 2 ≤ (p : ℤ) ^ 11) :
    (p : ℤ) ^ (11 * k) ≤ 2 * |τ (p ^ (2 * k))| := by
  set Z : ℤ := (p : ℤ) ^ 11
  set Y : ℤ := (τ p) ^ 2
  have hZ_pos : 0 < Z := by
    dsimp [Z]
    exact pow_pos (Nat.cast_pos.mpr hp.pos) 11
  have hZ_nonneg : 0 ≤ Z := le_of_lt hZ_pos
  have hY_nonneg : 0 ≤ Y := sq_nonneg (τ p)
  let E : ℕ → ℤ := fun m ↦ (-1 : ℤ) ^ m * τ (p ^ (2 * m))
  have hE_zero : E 0 = 1 := by simp [E, hH.tau_one]
  have hE_one : E 1 = Z - Y := by
    dsimp [E, Z, Y]
    rw [hecke_tau_prime_sq hH hp]
    ring
  have hE_step : ∀ m : ℕ, E (m + 2) = (2 * Z - Y) * E (m + 1) - Z ^ 2 * E m := by
    intro m
    dsimp [E, Z, Y]
    have hidx1 : 2 * (m + 2) = 2 * m + 4 := by omega
    have hidx2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hidx1, hidx2, hecke_even_pow_step hH hp m, pow_succ (-1 : ℤ) (m + 1),
      pow_succ (-1 : ℤ) m]
    ring
  -- Simultaneous induction up to `k` tracking `E m` and `D m = Z * E (m - 1) - E m`.
  have hind : ∀ m : ℕ, m ≤ k →
      0 ≤ E m ∧ E m ≤ Z ^ m ∧
      2 * (Z ^ m - E m) ≤ ((m : ℤ) * ((m : ℤ) + 1)) * Y * Z ^ (m - 1) ∧
      (1 ≤ m → 0 ≤ Z * E (m - 1) - E m ∧
        Z * E (m - 1) - E m ≤ (m : ℤ) * Y * Z ^ (m - 1)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmk
      rcases m with _ | m1
      · refine ⟨by rw [hE_zero]; norm_num, by rw [hE_zero]; norm_num, ?_, fun h ↦ by omega⟩
        rw [hE_zero]
        simp
      · rcases m1 with _ | n
        · -- `m = 1`
          have h1k : (2 : ℤ) * Y ≤ Z := by
            have hk_ge : (2 : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1) := by
              have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
              nlinarith
            calc
              (2 : ℤ) * Y ≤ ((k : ℤ) * ((k : ℤ) + 1)) * Y :=
                mul_le_mul_of_nonneg_right hk_ge hY_nonneg
              _ ≤ Z := hsmall
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hE_one]; linarith
          · rw [hE_one, pow_one]; linarith
          · rw [hE_one, pow_one, Nat.sub_self, pow_zero]
            push_cast
            linarith
          · intro _
            rw [Nat.sub_self, hE_zero, hE_one, pow_zero]
            push_cast
            exact ⟨by linarith, by linarith⟩
        · -- `m = n + 2`
          have ihm1 := ih (n + 1) (by omega) (by omega)
          have hD_prev := ihm1.2.2.2 (by omega)
          simp only [Nat.add_sub_cancel] at hD_prev ihm1
          have hD_eq : Z * E (n + 1) - E (n + 2) =
              Z * (Z * E n - E (n + 1)) + Y * E (n + 1) := by
            rw [hE_step n]
            ring
          have hD_nonneg : 0 ≤ Z * E (n + 1) - E (n + 2) := by
            rw [hD_eq]
            exact add_nonneg (mul_nonneg hZ_nonneg hD_prev.1) (mul_nonneg hY_nonneg ihm1.1)
          have hD_upper : Z * E (n + 1) - E (n + 2) ≤ ((n + 2 : ℕ) : ℤ) * Y * Z ^ (n + 1) := by
            rw [hD_eq]
            have hfirst : Z * (Z * E n - E (n + 1)) ≤ ((n + 1 : ℕ) : ℤ) * Y * Z ^ (n + 1) := by
              calc
                Z * (Z * E n - E (n + 1)) ≤ Z * (((n + 1 : ℕ) : ℤ) * Y * Z ^ n) :=
                  mul_le_mul_of_nonneg_left hD_prev.2 hZ_nonneg
                _ = ((n + 1 : ℕ) : ℤ) * Y * (Z * Z ^ n) := by ring
                _ = ((n + 1 : ℕ) : ℤ) * Y * Z ^ (n + 1) := by rw [← pow_succ']
            have hsecond : Y * E (n + 1) ≤ Y * Z ^ (n + 1) :=
              mul_le_mul_of_nonneg_left ihm1.2.1 hY_nonneg
            push_cast at hfirst ⊢
            linarith
          have hE_upper : E (n + 2) ≤ Z ^ (n + 2) := by
            have hle : E (n + 2) ≤ Z * E (n + 1) := by linarith
            calc
              E (n + 2) ≤ Z * E (n + 1) := hle
              _ ≤ Z * Z ^ (n + 1) := mul_le_mul_of_nonneg_left ihm1.2.1 hZ_nonneg
              _ = Z ^ (n + 2) := by rw [← pow_succ']
          have hgap : 2 * (Z ^ (n + 2) - E (n + 2)) ≤
              (((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1)) * Y * Z ^ (n + 1) := by
            have hsplit : Z ^ (n + 2) - E (n + 2) =
                Z * (Z ^ (n + 1) - E (n + 1)) + (Z * E (n + 1) - E (n + 2)) := by
              rw [pow_succ' Z (n + 1)]
              ring
            rw [hsplit]
            have h1 : 2 * (Z * (Z ^ (n + 1) - E (n + 1))) ≤
                (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1)) * Y * Z ^ (n + 1) := by
              calc
                2 * (Z * (Z ^ (n + 1) - E (n + 1))) = Z * (2 * (Z ^ (n + 1) - E (n + 1))) := by
                  ring
                _ ≤ Z * ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1)) * Y * Z ^ n) :=
                  mul_le_mul_of_nonneg_left ihm1.2.2.1 hZ_nonneg
                _ = (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1)) * Y * (Z * Z ^ n) := by ring
                _ = (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1)) * Y * Z ^ (n + 1) := by
                  rw [← pow_succ']
            have halg : (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1)) +
                2 * ((n + 2 : ℕ) : ℤ) =
                (((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1)) := by
              push_cast
              ring
            calc
              2 * (Z * (Z ^ (n + 1) - E (n + 1)) + (Z * E (n + 1) - E (n + 2)))
                  = 2 * (Z * (Z ^ (n + 1) - E (n + 1))) + 2 * (Z * E (n + 1) - E (n + 2)) := by
                    ring
              _ ≤ (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1)) * Y * Z ^ (n + 1) +
                    2 * (((n + 2 : ℕ) : ℤ) * Y * Z ^ (n + 1)) := by
                    linarith
              _ = ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1)) + 2 * ((n + 2 : ℕ) : ℤ)) *
                    Y * Z ^ (n + 1) := by ring
              _ = (((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1)) * Y * Z ^ (n + 1) := by
                    rw [halg]
          have hE_nonneg : 0 ≤ E (n + 2) := by
            have hcoef_le :
                (((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1)) ≤
                  ((k : ℤ) * ((k : ℤ) + 1)) := by
              have hle_int : ((n + 2 : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hmk
              have hpos_int : (0 : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by positivity
              nlinarith
            have hYZ : (((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1)) * Y ≤ Z := by
              calc
                (((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1)) * Y
                    ≤ ((k : ℤ) * ((k : ℤ) + 1)) * Y :=
                  mul_le_mul_of_nonneg_right hcoef_le hY_nonneg
                _ ≤ Z := hsmall
            have hgap_Z : 2 * (Z ^ (n + 2) - E (n + 2)) ≤ Z ^ (n + 2) := by
              calc
                2 * (Z ^ (n + 2) - E (n + 2))
                    ≤ ((((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1)) * Y) * Z ^ (n + 1) := by
                      linarith
                _ ≤ Z * Z ^ (n + 1) :=
                  mul_le_mul_of_nonneg_right hYZ (pow_nonneg hZ_nonneg _)
                _ = Z ^ (n + 2) := by rw [← pow_succ']
            have hZn2 : 0 ≤ Z ^ (n + 2) := pow_nonneg hZ_nonneg _
            linarith
          refine ⟨hE_nonneg, hE_upper, ?_, fun _ ↦ ?_⟩
          · change 2 * (Z ^ (n + 2) - E (n + 2)) ≤
              (((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 1)) * Y * Z ^ (n + 1)
            exact hgap
          · change 0 ≤ Z * E (n + 1) - E (n + 2) ∧
              Z * E (n + 1) - E (n + 2) ≤ ((n + 2 : ℕ) : ℤ) * Y * Z ^ (n + 1)
            exact ⟨hD_nonneg, hD_upper⟩
  have hk_res := hind k (le_refl k)
  have hgap_k : 2 * (Z ^ k - E k) ≤ Z ^ k := by
    calc
      2 * (Z ^ k - E k) ≤ (((k : ℤ) * ((k : ℤ) + 1)) * Y) * Z ^ (k - 1) := by
        linarith [hk_res.2.2.1]
      _ ≤ Z * Z ^ (k - 1) :=
        mul_le_mul_of_nonneg_right hsmall (pow_nonneg hZ_nonneg _)
      _ = Z ^ k := by
        rw [← pow_succ']
        congr 1
        omega
  have hZk_le : Z ^ k ≤ 2 * E k := by linarith
  have hEk_abs : E k ≤ |τ (p ^ (2 * k))| := by
    calc
      E k ≤ |E k| := le_abs_self (E k)
      _ = |(-1 : ℤ) ^ k| * |τ (p ^ (2 * k))| := by dsimp [E]; exact abs_mul _ _
      _ = |τ (p ^ (2 * k))| := by simp [abs_pow]
  have hZk_eq : (p : ℤ) ^ (11 * k) = Z ^ k := by
    dsimp [Z]
    rw [← pow_mul]
  linarith

/-- Contrapositive lower bound on `τ(p)^2` whenever `2 |τ(p^{2k})| < p^{11 k}` (`k ≥ 1`). -/
theorem hecke_eigenvalue_sq_lower_of_even_pow_bound {τ : ℕ → ℤ}
    (hH : IsWeightTwelveHeckeEigenSeq τ)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hbound : 2 * |τ (p ^ (2 * k))| < (p : ℤ) ^ (11 * k)) :
    (p : ℤ) ^ 11 < ((k : ℤ) * ((k : ℤ) + 1)) * (τ p) ^ 2 := by
  by_contra hnot
  have hfloor := hecke_small_eigenvalue_even_pow_floor hH hp hk (le_of_not_gt hnot)
  linarith

end TruthMines.RamanujanTauPrimeValuesAndAbcBounds
