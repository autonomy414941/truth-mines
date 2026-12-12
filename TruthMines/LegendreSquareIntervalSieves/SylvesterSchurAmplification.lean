import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import TruthMines.LegendreSquareIntervalSieves.Defs

/-!
# Sylvester–Schur and Superlinear Greatest-Prime-Factor Amplification in Legendre Intervals

Unconditional pure-kernel theorems on the prime divisors of integers in Legendre intervals
`(n^2, (n + 1)^2)` (`n ≥ 1`), proved with zero external hypotheses:

1. **Direct Verification Through `n = 360` (`legendreConjectureAt_of_le_360`)**: Every interval
   `(n^2, (n + 1)^2)` for `1 ≤ n ≤ 360` contains an explicit certified prime `p > 2 * n`.
2. **Erdős Binomial Valuation Bound on `(n^2, (n + 1)^2)` (`choose_legendre_le_of_prime_dvd_le`)**:
   If every integer in `(n^2, (n + 1)^2)` has all prime divisors `≤ B`, then
   `Nat.choose (n^2 + 2 * n) (2 * n) ≤ (n^2 + 2 * n) ^ Nat.primeCounting n * 4 ^ B`, while
   `n ^ (2 * n) ≤ 4 ^ n * Nat.choose (n^2 + 2 * n) (2 * n)`.
3. **Sylvester–Schur–Legendre Large-Prime-Factor Theorem (`exists_prime_dvd_gt_two_mul`)**:
   For **every** integer `n ≥ 1`, `(n^2, (n + 1)^2)` contains an integer divisible by a prime
   `p > 2 * n`, forcing a cofactor reduction `a = d * p` with `1 ≤ d` and `2 * d ≤ n + 1`
   (`exists_prime_cofactor_le_half`).
4. **Superlinear Anchor-Phase Greatest-Prime-Factor Amplification
   (`exists_prime_dvd_gt_mul_of_ge`)**: For **every** integer multiplier `K : ℕ` and every
   `n ≥ max 16 (2 ^ (10 + 2 * K) + 1)`, `(n^2, (n + 1)^2)` contains an integer divisible by a
   prime `p > K * n` (contrasting sharply with shifted intervals `(M, M + 2n]`, where
   `PrimorialCoversLength n` holds with all prime divisors `≤ n` for every `n ≥ 67`).
-/

set_option autoImplicit false

namespace TruthMines.LegendreSquareIntervalSieves

/-- Fast pure-kernel odd trial-division primality check up to `363^2 = 131,769`. -/
private def fastPrimeAux (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if p < d * d then true
      else if p % d == 0 then false
      else fastPrimeAux p fuel (d + 2)

private def fastPrimeLt363Sq (p : ℕ) : Bool :=
  if p == 2 then true
  else if p < 2 || p % 2 == 0 || 363 * 363 ≤ p then false
  else fastPrimeAux p 181 3

private lemma fastPrimeAux_sound {p fuel d : ℕ} (hd_odd : d % 2 = 1)
    (hok : fastPrimeAux p fuel d = true) :
    ∀ k : ℕ, k < fuel → d + 2 * k ≤ Nat.sqrt p → p % (d + 2 * k) ≠ 0 := by
  induction fuel generalizing d with
  | zero => intro k hk; omega
  | succ fuel ih =>
      unfold fastPrimeAux at hok
      intro k hk hle
      have hdd : ¬ p < d * d := by
        have h1 : d ≤ Nat.sqrt p := by omega
        have h2 : d * d ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul h1 h1
        have h3 := Nat.sqrt_le p
        omega
      simp only [hdd, ↓reduceIte] at hok
      by_cases hmod : (p % d == 0) = true
      · rw [hmod] at hok; simp at hok
      · have hmodf : (p % d == 0) = false := Bool.eq_false_iff.mpr hmod
        rw [hmodf] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        have hne : p % d ≠ 0 := by
          intro hz; exact hmod (beq_iff_eq.mpr hz)
        cases k with
        | zero => simpa using hne
        | succ k' =>
            have hstep := ih (d := d + 2) (by omega) hok k' (by omega) (by omega)
            have heq : d + 2 * (k' + 1) = d + 2 + 2 * k' := by omega
            rwa [heq]

private lemma prime_of_fastPrimeLt363Sq {p : ℕ} (hok : fastPrimeLt363Sq p = true) :
    p.Prime := by
  unfold fastPrimeLt363Sq at hok
  by_cases hp2 : (p == 2) = true
  · have h2 : p = 2 := beq_iff_eq.mp hp2
    subst h2; decide
  · have hp2f : (p == 2) = false := Bool.eq_false_iff.mpr hp2
    rw [hp2f] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hbad : (p < 2 || p % 2 == 0 || 363 * 363 ≤ p) = true
    · rw [hbad] at hok; simp at hok
    · have hbadf : (p < 2 || p % 2 == 0 || 363 * 363 ≤ p) = false := Bool.eq_false_iff.mpr hbad
      rw [hbadf] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt, not_le] at hbad
      rcases hbad with ⟨⟨hp_ge2, hp_odd⟩, hp_lt⟩
      by_contra hnp
      have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
      have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
      have hmf_le_sqrt : p.minFac ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by simpa [sq] using hmf_sq)
      have hmf_lt363 : p.minFac < 363 := by nlinarith
      have hmf_ne2 : p.minFac ≠ 2 := by
        intro h2
        rw [h2] at hmf_dvd
        omega
      have hmf_ge3 : 3 ≤ p.minFac := by
        have := hmf_prime.two_le
        omega
      have hmf_odd : p.minFac % 2 = 1 := by
        rcases hmf_prime.eq_two_or_odd with h2 | hodd
        · exact False.elim (hmf_ne2 h2)
        · exact hodd
      set k := (p.minFac - 3) / 2
      have hk_eq : 3 + 2 * k = p.minFac := by omega
      have hk_lt : k < 181 := by omega
      have hndvd := fastPrimeAux_sound (by decide) hok k hk_lt (by omega)
      rw [hk_eq] at hndvd
      exact hndvd (Nat.mod_eq_zero_of_dvd hmf_dvd)

private def checkSmallWitnesses : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: rest =>
      fastPrimeLt363Sq p && (n ^ 2 < p) && (p < (n + 1) ^ 2) && (2 * n < p) &&
      checkSmallWitnesses (n + 1) rest

private def smallWitnessBatchLow : List ℕ := [3, 5, 11, 17, 29, 37, 53, 67, 83, 101, 127, 149, 173, 197, 227, 257, 293, 331, 367, 401, 443, 487, 541, 577, 631, 677, 733, 787, 853, 907, 967, 1031, 1091, 1163, 1229, 1297, 1373, 1447, 1523, 1601, 1693, 1777, 1861, 1949, 2027, 2129, 2213, 2309, 2411, 2503, 2609, 2707, 2819, 2917, 3037, 3137, 3251, 3371, 3491, 3607, 3727, 3847, 3989, 4099, 4229, 4357, 4493, 4637, 4783, 4903, 5051, 5189, 5333, 5477, 5639, 5779, 5939, 6089, 6247, 6421, 6563, 6733, 6899, 7057, 7229, 7411, 7573, 7753, 7927, 8101, 8287, 8467, 8663, 8837, 9029, 9221, 9413, 9613, 9803, 10007, 10211, 10427, 10613, 10831, 11027, 11239, 11467, 11677, 11887, 12101, 12323, 12547, 12781, 13001, 13229, 13457, 13691, 13931, 14173, 14401]
private def smallWitnessBatchMid : List ℕ := [14653, 14887, 15131, 15377, 15629, 15877, 16139, 16411, 16649, 16901, 17167, 17431, 17707, 17957, 18229, 18503, 18773, 19051, 19333, 19603, 19889, 20173, 20477, 20743, 21031, 21317, 21611, 21911, 22229, 22501, 22807, 23117, 23417, 23719, 24029, 24337, 24659, 24967, 25301, 25601, 25931, 26249, 26573, 26903, 27239, 27581, 27893, 28229, 28571, 28901, 29243, 29587, 29947, 30293, 30631, 30977, 31333, 31687, 32051, 32401, 32771, 33149, 33493, 33857, 34231, 34603, 34981, 35353, 35729, 36107, 36493, 36871, 37253, 37643, 38039, 38431, 38821, 39209, 39607, 40009, 40423, 40813, 41213, 41617, 42043, 42437, 42853, 43271, 43691, 44101, 44531, 44953, 45377, 45817, 46229, 46663, 47093, 47527, 47963, 48407, 48847, 49297, 49739, 50177, 50627, 51109, 51539, 51991, 52453, 52901, 53377, 53831, 54293, 54767, 55229, 55697, 56171, 56659, 57131, 57601]
private def smallWitnessBatchHigh : List ℕ := [58099, 58567, 59051, 59539, 60029, 60521, 61027, 61507, 62003, 62501, 63029, 63521, 64013, 64553, 65027, 65537, 66067, 66569, 67103, 67601, 68141, 68659, 69191, 69697, 70229, 70769, 71293, 71837, 72367, 72901, 73453, 73999, 74531, 75079, 75629, 76207, 76733, 77291, 77849, 78401, 78977, 79531, 80107, 80657, 81233, 81799, 82373, 82963, 83537, 84121, 84691, 85297, 85853, 86441, 87037, 87623, 88211, 88807, 89413, 90001, 90617, 91229, 91811, 92419, 93047, 93637, 94253, 94873, 95483, 96137, 96731, 97367, 97973, 98597, 99233, 99859, 100493, 101141, 101771, 102407, 103043, 103687, 104347, 104987, 105649, 106277, 106937, 107599, 108247, 108907, 109567, 110233, 110899, 111577, 112237, 112901, 113591, 114259, 114941, 115601, 116293, 116969, 117659, 118343, 119027, 119723, 120413, 121123, 121843, 122501, 123203, 123911, 124633, 125329, 126031, 126739, 127453, 128173, 128903, 129607]

private lemma smallWitnessBatchLow_ok :
    checkSmallWitnesses 1 smallWitnessBatchLow = true := by decide +kernel

private lemma smallWitnessBatchMid_ok :
    checkSmallWitnesses 121 smallWitnessBatchMid = true := by decide +kernel

private lemma smallWitnessBatchHigh_ok :
    checkSmallWitnesses 241 smallWitnessBatchHigh = true := by decide +kernel

private lemma checkSmallWitnesses_sound {start : ℕ} {ps : List ℕ}
    (hok : checkSmallWitnesses start ps = true) :
    ∀ idx : ℕ, idx < ps.length →
      ∃ p : ℕ, p.Prime ∧ (start + idx) ^ 2 < p ∧ p < (start + idx + 1) ^ 2 ∧
        2 * (start + idx) < p := by
  induction ps generalizing start with
  | nil => intro idx h; simp at h
  | cons p rest ih =>
      simp only [checkSmallWitnesses, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨hfp, hlo⟩, hhi⟩, h2n⟩, hrest⟩
      intro idx hidx
      cases idx with
      | zero =>
          simp only [add_zero]
          exact ⟨p, prime_of_fastPrimeLt363Sq hfp, hlo, hhi, h2n⟩
      | succ j =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
          have hstep := ih hrest j hidx
          have heq1 : start + 1 + j = start + (j + 1) := by omega
          simpa [heq1] using hstep

/-- Direct pure-kernel verification of Legendre's Conjecture (with `p > 2n`) for `1 ≤ n ≤ 360`. -/
theorem legendreConjectureAt_of_le_360 {n : ℕ} (hn1 : 1 ≤ n) (hn_hi : n ≤ 360) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ 2 * n < p := by
  by_cases h1 : n ≤ 120
  · have hlen : smallWitnessBatchLow.length = 120 := rfl
    have h := checkSmallWitnesses_sound smallWitnessBatchLow_ok (n - 1) (by rw [hlen]; omega)
    have heq : 1 + (n - 1) = n := by omega
    simpa [heq] using h
  · by_cases h2 : n ≤ 240
    · have hlen : smallWitnessBatchMid.length = 120 := rfl
      have h := checkSmallWitnesses_sound smallWitnessBatchMid_ok (n - 121) (by rw [hlen]; omega)
      have heq : 121 + (n - 121) = n := by omega
      simpa [heq] using h
    · have hlen : smallWitnessBatchHigh.length = 120 := rfl
      have h := checkSmallWitnesses_sound smallWitnessBatchHigh_ok (n - 241) (by rw [hlen]; omega)
      have heq : 241 + (n - 241) = n := by omega
      simpa [heq] using h

private lemma factorial_mul_choose_add (m k : ℕ) :
    k.factorial * Nat.choose (m + k) k = ∏ j ∈ Finset.Icc 1 k, (m + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have htop : 1 ≤ k + 1 := by omega
      rw [Finset.prod_Icc_succ_top htop, ← ih]
      have hch : (m + k + 1) * Nat.choose (m + k) k = Nat.choose (m + k + 1) (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq (m + k) k
      have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hm_eq : m + (k + 1) = m + k + 1 := by omega
      rw [hm_eq, hfac]
      calc (k + 1) * k.factorial * Nat.choose (m + k + 1) (k + 1)
          = k.factorial * (Nat.choose (m + k + 1) (k + 1) * (k + 1)) := by ring
        _ = k.factorial * ((m + k + 1) * Nat.choose (m + k) k) := by rw [← hch]
        _ = k.factorial * Nat.choose (m + k) k * (m + k + 1) := by ring

private lemma factorial_le_pow_self (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      refine Nat.mul_le_mul_left (k + 1) ?_
      exact le_trans ih (Nat.pow_le_pow_left (by omega) k)

/-- Lower bound `n ^ (2 * n) ≤ 4 ^ n * Nat.choose (n^2 + 2 * n) (2 * n)` for all `n ≥ 1`. -/
theorem pow_two_mul_le_four_pow_mul_choose_legendre {n : ℕ} (hn : 1 ≤ n) :
    n ^ (2 * n) ≤ 4 ^ n * Nat.choose (n ^ 2 + 2 * n) (2 * n) := by
  have hprod_lb : (n ^ 2) ^ (2 * n) ≤ ∏ j ∈ Finset.Icc 1 (2 * n), (n ^ 2 + j) := by
    calc (n ^ 2) ^ (2 * n)
        = ∏ _j ∈ Finset.Icc 1 (2 * n), (n ^ 2) := by
            rw [Finset.prod_const, Nat.card_Icc]; simp
      _ ≤ ∏ j ∈ Finset.Icc 1 (2 * n), (n ^ 2 + j) :=
            Finset.prod_le_prod (fun j _ => Nat.le_add_right (n ^ 2) j)
  rw [← factorial_mul_choose_add (n ^ 2) (2 * n)] at hprod_lb
  have hfac_ub : (2 * n).factorial ≤ 4 ^ n * n ^ (2 * n) := by
    calc (2 * n).factorial ≤ (2 * n) ^ (2 * n) := factorial_le_pow_self (2 * n)
      _ = 2 ^ (2 * n) * n ^ (2 * n) := Nat.mul_pow 2 n (2 * n)
      _ = (2 ^ 2) ^ n * n ^ (2 * n) := by rw [pow_mul]
      _ = 4 ^ n * n ^ (2 * n) := by norm_num
  have hmul : n ^ (2 * n) * n ^ (2 * n) ≤ n ^ (2 * n) * (4 ^ n * Nat.choose (n ^ 2 + 2 * n) (2 * n)) := by
    calc n ^ (2 * n) * n ^ (2 * n)
        = (n ^ 2) ^ (2 * n) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (2 * n).factorial * Nat.choose (n ^ 2 + 2 * n) (2 * n) := hprod_lb
      _ ≤ (4 ^ n * n ^ (2 * n)) * Nat.choose (n ^ 2 + 2 * n) (2 * n) :=
            Nat.mul_le_mul_right _ hfac_ub
      _ = n ^ (2 * n) * (4 ^ n * Nat.choose (n ^ 2 + 2 * n) (2 * n)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))

/-- **Erdős Binomial Valuation Upper Bound on `(n^2, (n + 1)^2)`**:
If every integer in `(n^2, (n + 1)^2)` has all prime factors `≤ B`, then
`Nat.choose (n^2 + 2 * n) (2 * n) ≤ (n^2 + 2 * n) ^ Nat.primeCounting n * 4 ^ B`. -/
theorem choose_legendre_le_of_prime_dvd_le {n B : ℕ} (hn : 1 ≤ n)
    (hB : ∀ a : ℕ, n ^ 2 < a → a < (n + 1) ^ 2 → ∀ p : ℕ, p.Prime → p ∣ a → p ≤ B) :
    Nat.choose (n ^ 2 + 2 * n) (2 * n) ≤ (n ^ 2 + 2 * n) ^ Nat.primeCounting n * 4 ^ B := by
  set N := n ^ 2 + 2 * n
  set K := 2 * n
  have hKN : K ≤ N := by dsimp only [N, K]; omega
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  rw [← Nat.prod_pow_factorization_choose N K hKN]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) (fun p => p ≤ n)]
  refine Nat.mul_le_mul ?_ ?_
  · calc ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p ≤ n),
            p ^ (Nat.choose N K).factorization p
        = ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => p ≤ n)).filter Nat.Prime,
            p ^ (Nat.choose N K).factorization p := by
            rw [← Finset.prod_filter_mul_prod_filter_not
              ((Finset.range (N + 1)).filter (fun p => p ≤ n)) Nat.Prime]
            have htriv : ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => p ≤ n)).filter
                (fun p => ¬ p.Prime), p ^ (Nat.choose N K).factorization p = 1 := by
              refine Finset.prod_eq_one fun p hp => ?_
              simp only [Finset.mem_filter] at hp
              rw [Nat.factorization_eq_zero_of_not_prime _ hp.2, pow_zero]
            rw [htriv, mul_one]
      _ ≤ ∏ _p ∈ Nat.primesLE n, N := by
            have hsub : ((Finset.range (N + 1)).filter (fun p => p ≤ n)).filter Nat.Prime ⊆
                Nat.primesLE n := by
              intro p hp
              simp only [Finset.mem_filter] at hp
              exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
            calc ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => p ≤ n)).filter Nat.Prime,
                    p ^ (Nat.choose N K).factorization p
                ≤ ∏ p ∈ Nat.primesLE n, p ^ (Nat.choose N K).factorization p := by
                    refine Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => ?_)
                    exact Nat.one_le_pow _ p (Nat.pos_of_ne_zero (Nat.prime_of_mem_primesLE hp).ne_zero)
              _ ≤ ∏ _p ∈ Nat.primesLE n, N :=
                    Finset.prod_le_prod (fun p _ => Nat.pow_factorization_choose_le hN_pos)
      _ = N ^ Nat.primeCounting n := by
            rw [Finset.prod_const, Nat.primesLE_card_eq_primeCounting]
  · set S := ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ n)).filter
      (fun p => (Nat.choose N K).factorization p ≠ 0)
    have hS_eq : ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ n),
        p ^ (Nat.choose N K).factorization p =
        ∏ p ∈ S, p ^ (Nat.choose N K).factorization p := by
      dsimp only [S]
      rw [← Finset.prod_filter_mul_prod_filter_not
        ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ n))
        (fun p => (Nat.choose N K).factorization p ≠ 0)]
      have htriv : ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ n)).filter
          (fun p => ¬ (Nat.choose N K).factorization p ≠ 0),
          p ^ (Nat.choose N K).factorization p = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        simp only [Finset.mem_filter, not_not] at hp
        rw [hp.2, pow_zero]
      rw [htriv, mul_one]
    rw [hS_eq]
    have hS_sub : S ⊆ Nat.primesLE B := by
      intro p hp
      simp only [S, Finset.mem_filter] at hp
      have hp_prime : p.Prime := by
        by_contra hnp
        exact hp.2 (Nat.factorization_eq_zero_of_not_prime _ hnp)
      have hp_dvd_ch : p ∣ Nat.choose N K := Nat.dvd_of_factorization_pos hp.2
      have hp_dvd_prod : p ∣ ∏ j ∈ Finset.Icc 1 K, (n ^ 2 + j) := by
        rw [← factorial_mul_choose_add (n ^ 2) K]
        exact dvd_mul_of_dvd_right hp_dvd_ch K.factorial
      rw [hp_prime.prime.dvd_finsetProd_iff] at hp_dvd_prod
      rcases hp_dvd_prod with ⟨j, hj, hpdvd⟩
      rw [Finset.mem_Icc] at hj
      have ha_lo : n ^ 2 < n ^ 2 + j := by omega
      have ha_hi : n ^ 2 + j < (n + 1) ^ 2 := by dsimp only [K] at hj; nlinarith
      exact Nat.mem_primesLE.mpr ⟨hB (n ^ 2 + j) ha_lo ha_hi p hp_prime hpdvd, hp_prime⟩
    calc ∏ p ∈ S, p ^ (Nat.choose N K).factorization p
        ≤ ∏ p ∈ S, p := by
            refine Finset.prod_le_prod fun p hp => ?_
            have hp_mem := hp
            simp only [S, Finset.mem_filter] at hp_mem
            have hp_gt : n < p := not_le.mp hp_mem.1.2
            have hp_sq : N < p ^ 2 := by dsimp only [N]; nlinarith
            have hf1 : (Nat.choose N K).factorization p ≤ 1 :=
              Nat.factorization_choose_le_one hp_sq
            calc p ^ (Nat.choose N K).factorization p ≤ p ^ 1 :=
                  Nat.pow_le_pow_right (by omega) hf1
              _ = p := pow_one p
      _ ≤ ∏ p ∈ Nat.primesLE B, p := by
            refine Finset.prod_le_prod_of_subset_of_one_le hS_sub (fun p hp _ => ?_)
            exact (Nat.prime_of_mem_primesLE hp).pos
      _ = primorial B := (primorial_eq_prod_primesLE B).symm
      _ ≤ 4 ^ B := primorial_le_four_pow B

/-- Elementary Chebyshev prime-counting power bound `(Nat.sqrt n + 1) ^ (π(n) - √n) ≤ 4 ^ n`. -/
theorem sqrt_succ_pow_primeCounting_sub_le (n : ℕ) :
    (Nat.sqrt n + 1) ^ (Nat.primeCounting n - Nat.sqrt n) ≤ 4 ^ n := by
  set m := Nat.sqrt n
  set D := Nat.primesLE n \ Nat.primesLE m
  have hm_card : (Nat.primesLE m).card ≤ m := by
    have hsub : Nat.primesLE m ⊆ Finset.Icc 1 m := by
      intro p hp
      have hp' := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.pos, hp'.1⟩
    calc (Nat.primesLE m).card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by simp
  have hD_card : Nat.primeCounting n - m ≤ D.card := by
    have h1 : (Nat.primesLE n).card - (Nat.primesLE m).card ≤ D.card := Finset.le_card_sdiff _ _
    rw [Nat.primesLE_card_eq_primeCounting] at h1
    omega
  calc (m + 1) ^ (Nat.primeCounting n - m)
      ≤ (m + 1) ^ D.card := Nat.pow_le_pow_right (by omega) hD_card
    _ = ∏ _p ∈ D, (m + 1) := (Finset.prod_const (m + 1)).symm
    _ ≤ ∏ p ∈ D, p := by
          refine Finset.prod_le_prod fun p hp => ?_
          simp only [D, Finset.mem_sdiff, Nat.mem_primesLE] at hp
          have hnot_le : ¬ p ≤ m := fun hle => hp.2 ⟨hle, hp.1.2⟩
          omega
    _ ≤ ∏ p ∈ Nat.primesLE n, p := by
          refine Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset (fun p hp _ => ?_)
          exact (Nat.prime_of_mem_primesLE hp).pos
    _ = primorial n := (primorial_eq_prod_primesLE n).symm
    _ ≤ 4 ^ n := primorial_le_four_pow n

/-- Elementary pure-`ℕ` bound `(n^2 + 2 * n) ^ π(n) ≤ (√n + 1) ^ (4 * √n) * 256 ^ n`. -/
theorem sq_add_two_mul_pow_primeCounting_le (n : ℕ) :
    (n ^ 2 + 2 * n) ^ Nat.primeCounting n ≤
      (Nat.sqrt n + 1) ^ (4 * Nat.sqrt n) * 256 ^ n := by
  set m := Nat.sqrt n
  have hn_lt : n < (m + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt n
    dsimp only [m]
    nlinarith
  have hbase : n ^ 2 + 2 * n ≤ (m + 1) ^ 4 := by
    have h1 : n + 1 ≤ (m + 1) ^ 2 := hn_lt
    have h2 : n ^ 2 + 2 * n ≤ (n + 1) ^ 2 := by nlinarith
    have h3 : (n + 1) ^ 2 ≤ ((m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    calc n ^ 2 + 2 * n ≤ (n + 1) ^ 2 := h2
      _ ≤ ((m + 1) ^ 2) ^ 2 := h3
      _ = (m + 1) ^ 4 := by ring
  have hsplit : Nat.primeCounting n ≤ m + (Nat.primeCounting n - m) := by omega
  calc (n ^ 2 + 2 * n) ^ Nat.primeCounting n
      ≤ ((m + 1) ^ 4) ^ Nat.primeCounting n := Nat.pow_le_pow_left hbase _
    _ ≤ ((m + 1) ^ 4) ^ (m + (Nat.primeCounting n - m)) :=
          Nat.pow_le_pow_right (by positivity) hsplit
    _ = (m + 1) ^ (4 * m) * ((m + 1) ^ (Nat.primeCounting n - m)) ^ 4 := by
          rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 4 (Nat.primeCounting n - m)]
    _ ≤ (m + 1) ^ (4 * m) * (4 ^ n) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sqrt_succ_pow_primeCounting_sub_le n) 4)
    _ = (m + 1) ^ (4 * m) * 256 ^ n := by
          have h256 : (4 ^ n) ^ 4 = 256 ^ n := by
            rw [← pow_mul, mul_comm n 4, pow_mul]
            norm_num
          rw [h256]

/-- **Sylvester–Schur–Legendre Theorem**:
For **every** integer `n ≥ 1`, the Legendre interval `(n^2, (n + 1)^2)` contains an integer `a`
divisible by a prime `p > 2 * n`. -/
theorem exists_prime_dvd_gt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 2 * n < p := by
  by_cases hsmall : n ≤ 360
  · obtain ⟨p, hp, hlo, hhi, h2n⟩ := legendreConjectureAt_of_le_360 hn hsmall
    exact ⟨p, hlo, hhi, p, hp, dvd_refl p, h2n⟩
  · have hgt : 360 < n := Nat.lt_of_not_ge hsmall
    by_contra! hall
    have hch_ub := choose_legendre_le_of_prime_dvd_le hn hall
    have hlb := pow_two_mul_le_four_pow_mul_choose_legendre hn
    have hpi_ub := sq_add_two_mul_pow_primeCounting_le n
    set m := Nat.sqrt n
    have hm19 : 19 ≤ m := Nat.le_sqrt.mpr (by omega)
    have hmsq : m * m ≤ n := Nat.sqrt_le n
    have hm_mul : 19 * m ≤ n := le_trans (Nat.mul_le_mul_right m hm19) hmsq
    have hm1_le : m + 1 ≤ n := by omega
    set q := (n + 3) / 4
    have hexp : 4 * m + 7 * q ≤ 2 * n := by omega
    have h4q_ge : n ≤ 4 * q := by omega
    have h4n : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    have h256n : (256 : ℕ) ^ n = 2 ^ (8 * n) := by
      rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
    have h4_2n : (4 : ℕ) ^ (2 * n) = 2 ^ (4 * n) := by
      calc (4 : ℕ) ^ (2 * n) = (2 ^ 2) ^ (2 * n) := rfl
        _ = 2 ^ (2 * (2 * n)) := (pow_mul 2 2 (2 * n)).symm
        _ = 2 ^ (4 * n) := by ring_nf
    have hcomb : n ^ (2 * n) ≤ n ^ (4 * m) * (2 ^ 56) ^ q := by
      calc n ^ (2 * n)
          ≤ 4 ^ n * Nat.choose (n ^ 2 + 2 * n) (2 * n) := hlb
        _ ≤ 4 ^ n * ((n ^ 2 + 2 * n) ^ Nat.primeCounting n * 4 ^ (2 * n)) :=
              Nat.mul_le_mul_left _ hch_ub
        _ ≤ 4 ^ n * (((m + 1) ^ (4 * m) * 256 ^ n) * 4 ^ (2 * n)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpi_ub)
        _ = (m + 1) ^ (4 * m) * 2 ^ (14 * n) := by
              rw [h4n, h256n, h4_2n]
              have hex : 2 ^ (2 * n) * ((m + 1) ^ (4 * m) * 2 ^ (8 * n) * 2 ^ (4 * n)) =
                  (m + 1) ^ (4 * m) * (2 ^ (2 * n) * 2 ^ (8 * n) * 2 ^ (4 * n)) := by ring
              rw [hex, ← pow_add, ← pow_add]
              have h14 : 2 * n + 8 * n + 4 * n = 14 * n := by omega
              rw [h14]
        _ ≤ n ^ (4 * m) * 2 ^ (14 * (4 * q)) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hm1_le _)
                (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 14 h4q_ge))
        _ = n ^ (4 * m) * (2 ^ 56) ^ q := by
              have h56 : 14 * (4 * q) = 56 * q := by ring
              rw [h56, pow_mul 2 56 q]
    have h56_lt : 2 ^ 56 < n ^ 7 := by
      have h361 : 361 ^ 7 ≤ n ^ 7 := Nat.pow_le_pow_left (by omega) 7
      omega
    have hpow_lt : (2 ^ 56) ^ q < (n ^ 7) ^ q :=
      Nat.pow_lt_pow_left h56_lt (by omega)
    have hstrict : n ^ (4 * m) * (2 ^ 56) ^ q < n ^ (2 * n) := by
      calc n ^ (4 * m) * (2 ^ 56) ^ q
          < n ^ (4 * m) * (n ^ 7) ^ q :=
            Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
        _ = n ^ (4 * m + 7 * q) := by rw [← pow_mul, ← pow_add]
        _ ≤ n ^ (2 * n) := Nat.pow_le_pow_right (by omega) hexp
    exact not_lt_of_ge hcomb hstrict

/-- **Unconditional Half-Scale Cofactor Reduction**:
Every Legendre interval `(n^2, (n + 1)^2)` (`n ≥ 1`) contains `d * p` with `p > 2 * n` prime,
`1 ≤ d`, and `2 * d ≤ n + 1` (with `d = 1` equivalent to `p` itself witnessing Legendre's Conjecture). -/
theorem exists_prime_cofactor_le_half {n : ℕ} (hn : 1 ≤ n) :
    ∃ d p : ℕ, p.Prime ∧ 2 * n < p ∧ 1 ≤ d ∧ 2 * d ≤ n + 1 ∧
      n ^ 2 < d * p ∧ d * p < (n + 1) ^ 2 := by
  obtain ⟨a, hlo, hhi, p, hp, ⟨d, rfl⟩, h2n⟩ := exists_prime_dvd_gt_two_mul hn
  refine ⟨d, p, hp, h2n, ?_, ?_, ?_, ?_⟩
  · by_contra hd0
    have : d = 0 := by omega
    subst this; simp at hlo
  · nlinarith
  · simpa [mul_comm] using hlo
  · simpa [mul_comm] using hhi

/-- **Superlinear Anchor-Phase Greatest-Prime-Factor Amplification**:
For **every** multiplier `K : ℕ` and every `n ≥ max 16 (2 ^ (10 + 2 * K) + 1)`, the Legendre
interval `(n^2, (n + 1)^2)` contains an integer divisible by a prime `p > K * n`. -/
theorem exists_prime_dvd_gt_mul_of_ge (K : ℕ) {n : ℕ}
    (hn : max 16 (2 ^ (10 + 2 * K) + 1) ≤ n) :
    ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ K * n < p := by
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pow : 2 ^ (10 + 2 * K) < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
  by_contra! hall
  have hch_ub := choose_legendre_le_of_prime_dvd_le (by omega) hall
  have hlb := pow_two_mul_le_four_pow_mul_choose_legendre (n := n) (by omega)
  have hpi_ub := sq_add_two_mul_pow_primeCounting_le n
  set m := Nat.sqrt n
  have hm4 : 4 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hmsq : m * m ≤ n := Nat.sqrt_le n
  have h4m_le : 4 * m ≤ n := le_trans (Nat.mul_le_mul_right m hm4) hmsq
  have hm1_le : m + 1 ≤ n := by omega
  have hmpow : (m + 1) ^ (4 * m) ≤ n ^ n :=
    le_trans (Nat.pow_le_pow_left hm1_le (4 * m)) (Nat.pow_le_pow_right (by omega) h4m_le)
  have h4n : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  have h256n : (256 : ℕ) ^ n = 2 ^ (8 * n) := by
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  have h4Kn : (4 : ℕ) ^ (K * n) = 2 ^ (2 * K * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    have : 2 * (K * n) = 2 * K * n := by ring
    rw [this]
  have hcomb : n ^ n * n ^ n ≤ n ^ n * (2 ^ (10 + 2 * K)) ^ n := by
    calc n ^ n * n ^ n
        = n ^ (2 * n) := by rw [← pow_add, two_mul]
      _ ≤ 4 ^ n * Nat.choose (n ^ 2 + 2 * n) (2 * n) := hlb
      _ ≤ 4 ^ n * ((n ^ 2 + 2 * n) ^ Nat.primeCounting n * 4 ^ (K * n)) :=
            Nat.mul_le_mul_left _ hch_ub
      _ ≤ 4 ^ n * ((n ^ n * 256 ^ n) * 4 ^ (K * n)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_trans hpi_ub (Nat.mul_le_mul_right _ hmpow)))
      _ = n ^ n * (2 ^ (10 + 2 * K)) ^ n := by
            rw [h4n, h256n, h4Kn]
            have hex : 2 ^ (2 * n) * (n ^ n * 2 ^ (8 * n) * 2 ^ (2 * K * n)) =
                n ^ n * (2 ^ (2 * n) * 2 ^ (8 * n) * 2 ^ (2 * K * n)) := by ring
            have hsum : 2 * n + 8 * n + 2 * K * n = (10 + 2 * K) * n := by ring
            rw [hex, ← pow_add, ← pow_add, hsum, pow_mul 2 (10 + 2 * K) n]
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hlt_pow : (2 ^ (10 + 2 * K)) ^ n < n ^ n := Nat.pow_lt_pow_left hn_pow (by omega)
  exact not_lt_of_ge hcancel hlt_pow

end TruthMines.LegendreSquareIntervalSieves
