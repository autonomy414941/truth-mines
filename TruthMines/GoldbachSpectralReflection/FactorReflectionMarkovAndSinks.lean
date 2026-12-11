import TruthMines.GoldbachSpectralReflection.UnimodularDivisorReflection
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Closed Factor-Reflection Markov Ergodicity, Pillai Sink Dichotomy, and Percolation Descent

Establishes the Markov-ergodic and bootstrap-percolation characterizations of Binary Goldbach on
`coprimePrimeLocus m = {3 ≤ p ≤ m - 3 : Prime p ∧ ¬ (p ∣ m)}`:

1. `coprimePrimeLocus_nonempty`: constructive `minFac` proof (without Bertrand's postulate) that
   `coprimePrimeLocus m` is nonempty for every even `m ≥ 8`.
2. `factorReflectionMarkov_nonneg` and `factorReflectionMarkov_row_sum_eq_one`: zero-leakage strict
   row-stochasticity of `(M_m)_{p, q} = v_q(m - p) log q / log(m - p)` on `coprimePrimeLocus m`.
3. `binaryGoldbach_iff_stationarySupportAboveThird`: exact non-weakening ergodic equivalence between
   `IsBinaryGoldbachSum m` and positive stationary mass above `(m - 3) / 3` (or primality of `m / 2`).
4. `no_singleton_reflectionClosedPrimeSet` and `two_element_exception_sink_pillai_system`:
   impossibility of `|C| = 1` closed sinks for all `m`, and reduction of any `|C| = 2` exception sink
   `{p, q}` to the coupled Pillai double-prime-power system `p + q^a = m = q + p^b` (`a, b ≥ 2`).
5. `empty_compositeReflectionCore_implies_binaryGoldbach`: if the monotone bootstrap percolation core
   `compositeReflectionCore m` vanishes, then `IsBinaryGoldbachSum m` holds.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.GoldbachSpectralReflection

/-! ## Nonemptiness and Zero-Leakage Closure of `coprimePrimeLocus m` -/

/-- Constructive `minFac` proof that `coprimePrimeLocus m` is nonempty for every even `m ≥ 8`:
taking `(halfM - 1).minFac` when `halfM = m / 2` is even and `(halfM - 2).minFac` when `halfM` is odd
always yields an odd prime `q ∈ [3, m - 3]` not dividing `m`. -/
theorem coprimePrimeLocus_nonempty {m : ℕ} (hm : 8 ≤ m) (heven : Even m) :
    (coprimePrimeLocus m).Nonempty := by
  rcases heven with ⟨halfM, hhalf⟩
  have hm_eq : m = 2 * halfM := by omega
  have hhalf_ge : 4 ≤ halfM := by omega
  by_cases hh_even : Even halfM
  · rcases hh_even with ⟨u, hu⟩
    let t := halfM - 1
    have ht_ge : 3 ≤ t := by omega
    have ht_odd : ¬ (2 ∣ t) := by omega
    let q := t.minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_t : q ∣ t := Nat.minFac_dvd t
    have hq_ne_two : q ≠ 2 := fun h2 => ht_odd (h2 ▸ hq_dvd_t)
    have hq_ge3 : 3 ≤ q := by
      have := hq_pr.two_le
      omega
    have hq_le_t : q ≤ t := Nat.minFac_le (by omega)
    have hq_nd_m : ¬ (q ∣ m) := by
      intro hd_m
      have hcop2 : Nat.Coprime q 2 :=
        hq_pr.coprime_iff_not_dvd.mpr (fun hd2 => by
          have := Nat.le_of_dvd (by decide) hd2
          omega)
      have hd_half : q ∣ halfM := hcop2.dvd_of_dvd_mul_left (hm_eq ▸ hd_m)
      have hd_one : q ∣ halfM - t := Nat.dvd_sub hd_half hq_dvd_t
      have hsub1 : halfM - t = 1 := by omega
      rw [hsub1] at hd_one
      exact hq_pr.not_dvd_one hd_one
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_ge3, by omega⟩, hq_pr, hq_nd_m⟩⟩
  · have hh_odd : ¬ (2 ∣ halfM) := fun ⟨u, hu⟩ => hh_even ⟨u, by omega⟩
    let t := halfM - 2
    have ht_ge : 3 ≤ t := by omega
    have ht_odd : ¬ (2 ∣ t) := by
      intro ⟨u, hu⟩
      apply hh_odd
      exact ⟨u + 1, by omega⟩
    let q := t.minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd_t : q ∣ t := Nat.minFac_dvd t
    have hq_ne_two : q ≠ 2 := fun h2 => ht_odd (h2 ▸ hq_dvd_t)
    have hq_ge3 : 3 ≤ q := by
      have := hq_pr.two_le
      omega
    have hq_le_t : q ≤ t := Nat.minFac_le (by omega)
    have hq_nd_m : ¬ (q ∣ m) := by
      intro hd_m
      have hcop2 : Nat.Coprime q 2 :=
        hq_pr.coprime_iff_not_dvd.mpr (fun hd2 => by
          have := Nat.le_of_dvd (by decide) hd2
          omega)
      have hd_half : q ∣ halfM := hcop2.dvd_of_dvd_mul_left (hm_eq ▸ hd_m)
      have hd_two : q ∣ halfM - t := Nat.dvd_sub hd_half hq_dvd_t
      have hsub2 : halfM - t = 2 := by omega
      rw [hsub2] at hd_two
      have := Nat.le_of_dvd (by decide) hd_two
      omega
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_ge3, by omega⟩, hq_pr, hq_nd_m⟩⟩

/-- **Zero-Leakage Reflection Closure**:
For every even `m ≥ 8` and `p ∈ coprimePrimeLocus m`, every prime factor `q` of `m - p` belongs to
`coprimePrimeLocus m`. -/
theorem primeFactors_sub_subset_coprimePrimeLocus {m p : ℕ}
    (heven : Even m) (hp : p ∈ coprimePrimeLocus m) :
    (m - p).primeFactors ⊆ coprimePrimeLocus m := by
  rcases Finset.mem_filter.mp hp with ⟨hpIcc, hp_pr, hp_nd⟩
  rcases Finset.mem_Icc.mp hpIcc with ⟨hp3, hp_hi⟩
  rcases heven with ⟨halfM, hhalf⟩
  intro q hq
  rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, hmp0⟩
  have hmp_odd : ¬ (2 ∣ (m - p)) := by
    intro ⟨u, hu⟩
    have hp_ne2 : p ≠ 2 := by omega
    have hp_not_dvd2 : ¬ (2 ∣ p) := by
      intro hd2
      rcases (hp_pr.dvd_iff_eq (by decide)).mp hd2 with rfl
      exact hp_ne2 rfl
    apply hp_not_dvd2
    exact ⟨halfM - u, by omega⟩
  have hq_ne2 : q ≠ 2 := fun h2 => hmp_odd (h2 ▸ hq_dvd)
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
  have hq_le : q ≤ m - 3 := le_trans (Nat.le_of_dvd (by omega) hq_dvd) (by omega)
  have hq_nd : ¬ (q ∣ m) := by
    intro hqm
    have hqp : q ∣ p := by
      have hp_eq : p = m - (m - p) := by omega
      rw [hp_eq]
      exact Nat.dvd_sub hqm hq_dvd
    rcases (hp_pr.dvd_iff_eq hq_pr.ne_one).mp hqp with rfl
    exact hp_nd hqm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hq_le⟩, hq_pr, hq_nd⟩

/-- Every entry of `factorReflectionMarkovEntry m p q` is nonnegative for `p ∈ coprimePrimeLocus m`. -/
theorem factorReflectionMarkovEntry_nonneg {m p q : ℕ} (hp : p ∈ coprimePrimeLocus m) :
    0 ≤ factorReflectionMarkovEntry m p q := by
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hp3, hp_hi⟩
  unfold factorReflectionMarkovEntry
  by_cases hq0 : (m - p).factorization q = 0
  · simp [hq0]
  · have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq0)
    have hlog_q : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_lt.le)
    have hmp_gt1 : (1 : ℝ) < ((m - p : ℕ) : ℝ) := by
      have : 3 ≤ m - p := by omega
      exact_mod_cast (by omega : 1 < m - p)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_q) (le_of_lt (Real.log_pos hmp_gt1))

/-- **Strict Row-Stochasticity of `M_m`**:
For every even `m ≥ 8` and `p ∈ coprimePrimeLocus m`, the `p`-th row of `M_m` sums to `1` over
`coprimePrimeLocus m`. -/
theorem factorReflectionMarkov_row_sum_eq_one {m p : ℕ}
    (heven : Even m) (hp : p ∈ coprimePrimeLocus m) :
    (∑ q ∈ coprimePrimeLocus m, factorReflectionMarkovEntry m p q) = 1 := by
  have hsub := primeFactors_sub_subset_coprimePrimeLocus heven hp
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hp3, hp_hi⟩
  have hmp_ge3 : 3 ≤ m - p := by omega
  have hmp_ne0 : m - p ≠ 0 := by omega
  unfold factorReflectionMarkovEntry
  have hsum_div :
      (∑ q ∈ coprimePrimeLocus m,
        (((m - p).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) / Real.log ((m - p : ℕ) : ℝ)) =
      (∑ q ∈ coprimePrimeLocus m,
        (((m - p).factorization q : ℕ) : ℝ) * Real.log (q : ℝ)) / Real.log ((m - p : ℕ) : ℝ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_div]
  have hsupp : (∑ q ∈ coprimePrimeLocus m,
      (((m - p).factorization q : ℕ) : ℝ) * Real.log (q : ℝ)) =
      ∑ q ∈ (m - p).primeFactors,
        (((m - p).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    refine (Finset.sum_subset hsub ?_).symm
    intro q _ hq_not
    have hz : (m - p).factorization q = 0 := by
      rw [← Nat.support_factorization] at hq_not
      exact Finsupp.notMem_support_iff.mp hq_not
    simp [hz]
  rw [hsupp]
  -- Product of prime powers equals `m - p`:
  have hprod_nat : (∏ q ∈ (m - p).primeFactors, q ^ ((m - p).factorization q)) = m - p := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hmp_ne0
  have hprod_real :
      (∏ q ∈ (m - p).primeFactors, (q : ℝ) ^ ((m - p).factorization q)) = ((m - p : ℕ) : ℝ) := by
    exact_mod_cast hprod_nat
  have hlog_eq : Real.log ((m - p : ℕ) : ℝ) =
      ∑ q ∈ (m - p).primeFactors, (((m - p).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) := by
    rw [← hprod_real, Real.log_prod]
    · refine Finset.sum_congr rfl fun q _ => Real.log_pow (q : ℝ) _
    · intro q hq
      have hq_pr := (Nat.mem_primeFactors.mp hq).1
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hq_pr.ne_zero)
  have hlog_ne0 : Real.log ((m - p : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < m - p)))
  rw [← hlog_eq]
  exact div_self hlog_ne0

/-! ## Ergodic Stationary-Support Equivalence to Binary Goldbach -/

/-- On any hypothetical Goldbach exception `m ≥ 8`, every column `q` of `M_m` with `3 * q > m - 3`
vanishes identically. -/
theorem factorReflectionMarkov_zero_above_third_of_not_goldbach {m p q : ℕ}
    (heven : Even m) (hnot : ¬ IsBinaryGoldbachSum m)
    (hp : p ∈ coprimePrimeLocus m) (hq : q ∈ coprimePrimeLocus m)
    (hgt : m - 3 < 3 * q) :
    factorReflectionMarkovEntry m p q = 0 := by
  unfold factorReflectionMarkovEntry
  by_cases hfz : (m - p).factorization q = 0
  · simp [hfz]
  · exfalso
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hp_pr, _⟩
    rcases Finset.mem_Icc.mp hpIcc with ⟨hp3, hp_hi⟩
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hq_pr, _⟩
    rcases Finset.mem_Icc.mp hqIcc with ⟨hq3, _⟩
    have hmem_pf : q ∈ (m - p).primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hfz
    rcases (Nat.mem_primeFactors.mp hmem_pf).2.1 with ⟨k, hk⟩
    rcases heven with ⟨halfM, hhalf⟩
    have hk_ne0 : k ≠ 0 := by
      intro hk0; rw [hk0, mul_zero] at hk; omega
    have hk_lt3 : k < 3 := by
      by_contra hge3
      have hmul : 3 * q ≤ q * k := by
        calc 3 * q = q * 3 := by ring
          _ ≤ q * k := Nat.mul_le_mul_left q (by omega)
      omega
    have hk_ne2 : k ≠ 2 := by
      intro hk2
      rw [hk2] at hk
      have hp_ne2 : p ≠ 2 := by omega
      have hp_odd : ¬ (2 ∣ p) := fun hd2 => hp_ne2 ((hp_pr.dvd_iff_eq (by decide)).mp hd2)
      apply hp_odd
      exact ⟨halfM - q, by omega⟩
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    exact hnot ⟨p, q, hp_pr, hq_pr, hp3, hq3, by omega⟩

/-- **Exact Ergodic Stationary-Support Equivalence to Binary Goldbach**:
For every even integer `m ≥ 8`, `IsBinaryGoldbachSum m` holds **if and only if** either `m / 2` is
an odd prime or `M_m` admits a stationary probability distribution `π` assigning strictly positive
mass to `{q ∈ coprimePrimeLocus m : m - 3 < 3 * q}`. -/
theorem binaryGoldbach_iff_stationarySupportAboveThird {m : ℕ}
    (hm : 8 ≤ m) (heven : Even m) :
    IsBinaryGoldbachSum m ↔
      ((Nat.Prime (m / 2) ∧ 3 ≤ m / 2) ∨
       ∃ π : ℕ → ℝ,
         IsStationaryFactorDistribution m π ∧
         0 < ∑ q ∈ (coprimePrimeLocus m).filter (fun q => m - 3 < 3 * q), π q) := by
  constructor
  · intro hgold
    by_cases hhalf_pr : Nat.Prime (m / 2) ∧ 3 ≤ m / 2
    · exact Or.inl hhalf_pr
    · refine Or.inr ?_
      rcases hgold with ⟨p, q, hp_pr, hq_pr, hp3, hq3, hpq⟩
      rcases heven with ⟨halfM, hhalf⟩
      have hdiv2 : m / 2 = halfM := by omega
      have hp_ne_q : p ≠ q := by
        intro heq; subst heq
        have : p = halfM := by omega
        subst this
        exact hhalf_pr ⟨by simpa [hdiv2] using hp_pr, by omega⟩
      have hp_nd : ¬ (p ∣ m) := by
        intro hpm
        have hpq_dvd : p ∣ q := by
          have hq_eq : q = m - p := by omega
          rw [hq_eq]; exact Nat.dvd_sub hpm (dvd_refl p)
        exact hp_ne_q ((hq_pr.dvd_iff_eq hp_pr.ne_one).mp hpq_dvd).symm
      have hq_nd : ¬ (q ∣ m) := by
        intro hqm
        have hqp_dvd : q ∣ p := by
          have hp_eq : p = m - q := by omega
          rw [hp_eq]; exact Nat.dvd_sub hqm (dvd_refl q)
        exact hp_ne_q ((hp_pr.dvd_iff_eq hq_pr.ne_one).mp hqp_dvd)
      have hp_mem : p ∈ coprimePrimeLocus m :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, by omega⟩, hp_pr, hp_nd⟩
      have hq_mem : q ∈ coprimePrimeLocus m :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, by omega⟩, hq_pr, hq_nd⟩
      -- Construct the exact period-two stationary measure `(1/2) δ_p + (1/2) δ_q`:
      let π : ℕ → ℝ := fun r => (if r = p then (1 / 2 : ℝ) else 0) + (if r = q then (1 / 2 : ℝ) else 0)
      refine ⟨π, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro r hr
          have hrp : r ≠ p := fun h => hr (h ▸ hp_mem)
          have hrq : r ≠ q := fun h => hr (h ▸ hq_mem)
          simp [π, hrp, hrq]
        · intro r _
          dsimp [π]; split_ifs <;> norm_num
        · rw [Finset.sum_add_distrib]
          have hs_p : (∑ r ∈ coprimePrimeLocus m, if r = p then (1 / 2 : ℝ) else 0) = 1 / 2 := by
            rw [Finset.sum_eq_single p]
            · simp
            · intro r _ hrp; simp [hrp]
            · intro hnot; exact absurd hp_mem hnot
          have hs_q : (∑ r ∈ coprimePrimeLocus m, if r = q then (1 / 2 : ℝ) else 0) = 1 / 2 := by
            rw [Finset.sum_eq_single q]
            · simp
            · intro r _ hrq; simp [hrq]
            · intro hnot; exact absurd hq_mem hnot
          linarith
        · intro r hr_mem
          -- Evaluate `∑ s, π s * M_{s, r} = (1/2) M_{p, r} + (1/2) M_{q, r}`:
          have hpair_sum :
              (∑ s ∈ coprimePrimeLocus m, π s * factorReflectionMarkovEntry m s r) =
              (1 / 2 : ℝ) * factorReflectionMarkovEntry m p r +
              (1 / 2 : ℝ) * factorReflectionMarkovEntry m q r := by
            dsimp [π]
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single p]
              · simp
              · intro s _ hsp; simp [hsp]
              · intro hnot; exact absurd hp_mem hnot
            · rw [Finset.sum_eq_single q]
              · simp
              · intro s _ hsq; simp [hsq]
              · intro hnot; exact absurd hq_mem hnot
          rw [hpair_sum]
          have hmp : m - p = q := by omega
          have hmq : m - q = p := by omega
          have hMpr : factorReflectionMarkovEntry m p r = if r = q then 1 else 0 := by
            unfold factorReflectionMarkovEntry
            rw [hmp, hq_pr.factorization]
            by_cases hrq : r = q
            · subst hrq
              simp only [Finsupp.single_eq_same, Nat.cast_one, one_mul, ↓reduceIte]
              exact div_self (ne_of_gt (Real.log_pos (by exact_mod_cast hq_pr.one_lt)))
            · have hne_qr : q ≠ r := Ne.symm hrq
              simp [hrq]
          have hMqr : factorReflectionMarkovEntry m q r = if r = p then 1 else 0 := by
            unfold factorReflectionMarkovEntry
            rw [hmq, hp_pr.factorization]
            by_cases hrp : r = p
            · subst hrp
              simp only [Finsupp.single_eq_same, Nat.cast_one, one_mul, ↓reduceIte]
              exact div_self (ne_of_gt (Real.log_pos (by exact_mod_cast hp_pr.one_lt)))
            · have hne_pr : p ≠ r := Ne.symm hrp
              simp [hrp]
          rw [hMpr, hMqr]
          dsimp [π]
          by_cases hrp : r = p <;> by_cases hrq : r = q <;> simp [hrp, hrq] <;> ring
      · -- At least one of `p, q` exceeds `(m - 3) / 3`:
        have hnonneg_pi : ∀ r ∈ (coprimePrimeLocus m).filter (fun r => m - 3 < 3 * r), 0 ≤ π r := by
          intro r _; dsimp [π]; split_ifs <;> norm_num
        by_cases hp_gt : m - 3 < 3 * p
        · have hp_filt : p ∈ (coprimePrimeLocus m).filter (fun r => m - 3 < 3 * r) :=
            Finset.mem_filter.mpr ⟨hp_mem, hp_gt⟩
          have hpi_p : (0 : ℝ) < π p := by dsimp [π]; simp [hp_ne_q]
          exact lt_of_lt_of_le hpi_p (Finset.single_le_sum hnonneg_pi hp_filt)
        · have hq_gt : m - 3 < 3 * q := by omega
          have hq_filt : q ∈ (coprimePrimeLocus m).filter (fun r => m - 3 < 3 * r) :=
            Finset.mem_filter.mpr ⟨hq_mem, hq_gt⟩
          have hne_qp : q ≠ p := Ne.symm hp_ne_q
          have hpi_q : (0 : ℝ) < π q := by dsimp [π]; simp [hne_qp]
          exact lt_of_lt_of_le hpi_q (Finset.single_le_sum hnonneg_pi hq_filt)
  · rintro (⟨hpr_half, hge3⟩ | ⟨π, hstat, hmass_pos⟩)
    · rcases heven with ⟨halfM, hhalf⟩
      refine ⟨m / 2, m / 2, hpr_half, hpr_half, hge3, hge3, ?_⟩
      omega
    · by_contra hnot
      rcases hstat with ⟨_, _, _, hfix⟩
      have hzero : (∑ q ∈ (coprimePrimeLocus m).filter (fun q => m - 3 < 3 * q), π q) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        rcases Finset.mem_filter.mp hq with ⟨hq_mem, hq_gt⟩
        rw [← hfix q hq_mem]
        refine Finset.sum_eq_zero fun p hp_mem => ?_
        rw [factorReflectionMarkov_zero_above_third_of_not_goldbach
          ⟨m / 2, by rcases heven with ⟨k, hk⟩; omega⟩ hnot hp_mem hq_mem hq_gt, mul_zero]
      linarith

/-! ## Closed-Sink Cardinality Obstructions and Composite-Reflection Core Descent -/

/-- **No-Singleton Theorem (`|C| ≠ 1`)**:
No one-element subset `{q}` of `coprimePrimeLocus m` can ever be closed under factor-reflection
(whether or not `m` satisfies Binary Goldbach). -/
theorem no_singleton_reflectionClosedPrimeSet {m q : ℕ}
    (hclosed : IsReflectionClosedPrimeSet m {q}) : False := by
  rcases hclosed with ⟨hsub, hcl⟩
  have hq_mem : q ∈ coprimePrimeLocus m := hsub (Finset.mem_singleton_self q)
  rcases Finset.mem_filter.mp hq_mem with ⟨hqIcc, hq_pr, hq_nd⟩
  rcases Finset.mem_Icc.mp hqIcc with ⟨hq3, hq_hi⟩
  have hmq_ge : 3 ≤ m - q := by omega
  have hr_pr : Nat.Prime (m - q).minFac := Nat.minFac_prime (by omega)
  have hr_pf : (m - q).minFac ∈ (m - q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_pr, Nat.minFac_dvd (m - q), by omega⟩
  have hr_eq_q : (m - q).minFac = q :=
    Finset.mem_singleton.mp (hcl q (Finset.mem_singleton_self q) _ hr_pf)
  have hq_dvd_mq : q ∣ (m - q) := by simpa only [hr_eq_q] using Nat.minFac_dvd (m - q)
  have hm_eq : m = (m - q) + q := by omega
  exact hq_nd (hm_eq ▸ dvd_add hq_dvd_mq (dvd_refl q))

/-- **Two-Element Exception-Sink Pillai Obstruction (`|C| = 2`)**:
If `m ≥ 8` is even, `¬ IsBinaryGoldbachSum m`, and `C = {p, q}` (`p < q`) is a two-element
factor-reflection closed subset of `coprimePrimeLocus m`, then `(p, q)` solves the coupled Pillai
prime-power system `p + q^a = m = q + p^b` with `a ≥ 2`, `b ≥ 2`, `p^2 < m`, and `q^2 < m`. -/
theorem two_element_exception_sink_pillai_system {m p q : ℕ}
    (hnot : ¬ IsBinaryGoldbachSum m) (hlt : p < q)
    (hclosed : IsReflectionClosedPrimeSet m {p, q}) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ p + q ^ a = m ∧ q + p ^ b = m ∧ p ^ 2 < m ∧ q ^ 2 < m := by
  rcases hclosed with ⟨hsub, hcl⟩
  have hp_mem : p ∈ coprimePrimeLocus m := hsub (by simp)
  have hq_mem : q ∈ coprimePrimeLocus m := hsub (by simp)
  rcases Finset.mem_filter.mp hp_mem with ⟨hpIcc, hp_pr, hp_nd⟩
  rcases Finset.mem_filter.mp hq_mem with ⟨hqIcc, hq_pr, hq_nd⟩
  rcases Finset.mem_Icc.mp hpIcc with ⟨hp3, hp_hi⟩
  rcases Finset.mem_Icc.mp hqIcc with ⟨hq3, hq_hi⟩
  -- Every prime factor of `m - p` lies in `{p, q}`, and cannot equal `p` since `¬ (p ∣ m)`:
  have hpf_mp : (m - p).primeFactors = {q} := by
    have hmp_ge : 3 ≤ m - p := by omega
    have hne_emp : ((m - p).primeFactors).Nonempty := by
      refine ⟨(m - p).minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
        Nat.minFac_dvd _, by omega⟩⟩
    ext r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      have hr_in := hcl p (by simp) r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
      rcases hr_in with rfl | rfl
      · exfalso
        have hp_dvd : r ∣ (m - r) := (Nat.mem_primeFactors.mp hr).2.1
        have hm_eq : m = (m - r) + r := by omega
        exact hp_nd (hm_eq ▸ dvd_add hp_dvd (dvd_refl r))
      · rfl
    · intro hrq; subst hrq
      rcases hne_emp with ⟨s, hs⟩
      have hs_in := hcl p (by simp) s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
      rcases hs_in with rfl | rfl
      · exfalso
        have hp_dvd : s ∣ (m - s) := (Nat.mem_primeFactors.mp hs).2.1
        have hm_eq : m = (m - s) + s := by omega
        exact hp_nd (hm_eq ▸ dvd_add hp_dvd (dvd_refl s))
      · exact hs
  -- Symmetrically, `(m - q).primeFactors = {p}`:
  have hpf_mq : (m - q).primeFactors = {p} := by
    have hmq_ge : 3 ≤ m - q := by omega
    have hne_emp : ((m - q).primeFactors).Nonempty := by
      refine ⟨(m - q).minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
        Nat.minFac_dvd _, by omega⟩⟩
    ext r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      have hr_in := hcl q (by simp) r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
      rcases hr_in with rfl | rfl
      · rfl
      · exfalso
        have hq_dvd : r ∣ (m - r) := (Nat.mem_primeFactors.mp hr).2.1
        have hm_eq : m = (m - r) + r := by omega
        exact hq_nd (hm_eq ▸ dvd_add hq_dvd (dvd_refl r))
    · intro hrp; subst hrp
      rcases hne_emp with ⟨s, hs⟩
      have hs_in := hcl q (by simp) s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
      rcases hs_in with rfl | rfl
      · exact hs
      · exfalso
        have hq_dvd : s ∣ (m - s) := (Nat.mem_primeFactors.mp hs).2.1
        have hm_eq : m = (m - s) + s := by omega
        exact hq_nd (hm_eq ▸ dvd_add hq_dvd (dvd_refl s))
  -- Therefore `m - p = q ^ a` and `m - q = p ^ b` via `Nat.prod_factorization_pow_eq_self`:
  let a := (m - p).factorization q
  let b := (m - q).factorization p
  have hqa : q ^ a = m - p := by
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : m - p ≠ 0)
    simp only [Finsupp.prod, Nat.support_factorization, hpf_mp, Finset.prod_singleton] at hprod
    exact hprod
  have hpb : p ^ b = m - q := by
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : m - q ≠ 0)
    simp only [Finsupp.prod, Nat.support_factorization, hpf_mq, Finset.prod_singleton] at hprod
    exact hprod
  have ha_ge1 : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    rw [this, pow_zero] at hqa
    omega
  have hb_ge1 : 1 ≤ b := by
    by_contra hb0
    have : b = 0 := by omega
    rw [this, pow_zero] at hpb
    omega
  have ha_ne1 : a ≠ 1 := by
    intro ha1
    rw [ha1, pow_one] at hqa
    exact hnot ⟨p, q, hp_pr, hq_pr, hp3, hq3, by omega⟩
  have hb_ne1 : b ≠ 1 := by
    intro hb1
    rw [hb1, pow_one] at hpb
    exact hnot ⟨p, q, hp_pr, hq_pr, hp3, hq3, by omega⟩
  have ha_ge2 : 2 ≤ a := by omega
  have hb_ge2 : 2 ≤ b := by omega
  have hq2_le : q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right (by omega) ha_ge2
  have hp2_le : p ^ 2 ≤ p ^ b := Nat.pow_le_pow_right (by omega) hb_ge2
  exact ⟨a, b, ha_ge2, hb_ge2, by omega, by omega, by omega, by omega⟩

/-- **Composite-Reflection Percolation Descent Criterion**:
For every even integer `m ≥ 8`, if `compositeReflectionCore m = ∅`, then `IsBinaryGoldbachSum m`
holds unconditionally. -/
theorem empty_compositeReflectionCore_implies_binaryGoldbach {m : ℕ}
    (hm : 8 ≤ m) (heven : Even m)
    (hempty : compositeReflectionCore m = ∅) :
    IsBinaryGoldbachSum m := by
  by_contra hnot
  -- Under `¬ IsBinaryGoldbachSum m`, `compositeReflectionInit m = coprimePrimeLocus m`:
  have hinit : compositeReflectionInit m = coprimePrimeLocus m := by
    unfold compositeReflectionInit
    refine Finset.filter_true_of_mem fun p hp => ?_
    intro hmp_pr
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hp_pr, _⟩
    rcases Finset.mem_Icc.mp hpIcc with ⟨hp3, hp_hi⟩
    exact hnot ⟨p, m - p, hp_pr, hmp_pr, hp3, by omega, by omega⟩
  have hstep_fix : compositeReflectionStep m (coprimePrimeLocus m) = coprimePrimeLocus m := by
    unfold compositeReflectionStep
    refine Finset.filter_true_of_mem fun p hp q hq => ?_
    exact primeFactors_sub_subset_coprimePrimeLocus heven hp hq
  have hiter : ∀ k : ℕ, compositeReflectionIter m k = coprimePrimeLocus m := by
    intro k
    induction k with
    | zero => exact hinit
    | succ k ih =>
        unfold compositeReflectionIter
        rw [ih, hstep_fix]
  have hcore : compositeReflectionCore m = coprimePrimeLocus m :=
    hiter (coprimePrimeLocus m).card
  rw [hcore] at hempty
  rcases coprimePrimeLocus_nonempty hm heven with ⟨q, hq⟩
  rw [hempty] at hq
  exact Finset.notMem_empty q hq

end TruthMines.GoldbachSpectralReflection
