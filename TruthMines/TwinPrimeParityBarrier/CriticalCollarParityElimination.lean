module

public import TruthMines.TwinPrimeParityBarrier.Defs
public import TruthMines.TwinPrimeParityBarrier.SelbergCollarBridge

/-!
# Exact 3-Way Buchstab–Collar Partition and Sub-Factor-of-2 Parity Elimination

This module resolves the gap between the real-analytic Jurkat–Richert parity-equilibrium integral
(`collarAntideriv_half_sub_eq`) and discrete shifted-prime counts by proving:

1. **Exact 3-Way Buchstab–Collar Partition (`siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`)**:
   For `2 ≤ z ≤ D` and `N + 2 < (D + 1)^3`, the sifted candidate set
   `siftedTwinCandidates z D N = {p ∈ (D, N] : p ∈ ℙ ∧ IsRough z (p + 2)}` partitions **exactly and
   disjointly** (with zero inequality slack and zero duplicate semiprime counting) into:
   - genuine twin primes `twinPrimesInWindow D N = {p ∈ (D, N] : p ∈ ℙ ∧ p + 2 ∈ ℙ}`,
   - medium-prime smallest-factor slices `mediumMinFacSlice D N q` over primes `q ∈ [z, D]`, and
   - canonical ordered prime–semiprime critical-collar slices
     `orderedCollarTwinSliceFinset q ((N + 2) / q)` over primes `D < q ≤ √(N + 2)`.

2. **Quantitative Sub-Factor-of-2 Parity-Breakthrough Criterion
   (`twinPrimeConjecture_of_subFactorTwo_collar` & `boundedPrimeGapAtMost_one_two_of_subFactorTwo_collar`)**:
   Under the same normalization `W` and cutoff parameter `α ∈ (0, 1)`, whenever the net sifted count
   minus medium Buchstab slices meets the Jurkat–Richert equilibrium main term
   `(collarAntideriv (1 / 2) - collarAntideriv α) * W - E_sieve` while the ordered critical-collar
   semiprime sum is bounded by `(2 - η) * log(1 / α - 1) * W + E_collar` with
   `E_sieve + E_collar < η * log(1 / α - 1) * W`, the window `(D, N]` contains a genuine twin prime
   pair `(p, p + 2)`. Holding along arbitrarily large scales `D ≥ N₀` yields `TwinPrimeConjecture`
   (`H_1 = 2`).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-- Primes `p ∈ (D, N]` whose twin shift `p + 2` has no prime factor `< z`. -/
noncomputable def siftedTwinCandidates (z D N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ IsRough z (p + 2))

/-- Genuine twin-prime lower elements `p ∈ (D, N]` (`p` and `p + 2` both prime). -/
noncomputable def twinPrimesInWindow (D N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))

/-- Primes `q` in the medium Buchstab range `[z, D]`. -/
noncomputable def mediumPrimeRange (z D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc z D).filter Nat.Prime

/-- Composite shifted-prime candidates `p ∈ (D, N]` whose shift `p + 2` has smallest prime factor
`q`. -/
noncomputable def mediumMinFacSlice (D N q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ ¬ Nat.Prime (p + 2) ∧ (p + 2).minFac = q)

private lemma isRough_of_inCriticalCollar {z D m : ℕ} (hzD : z ≤ D)
    (hcol : InCriticalCollar D m) :
    IsRough z m := by
  rcases hcol with ⟨q, k, hq, hk, hDq, hqk, rfl⟩
  intro r hr hrm
  rcases hr.dvd_mul.mp hrm with hrq | hrk
  · have heq := (hq.dvd_iff_eq hr.ne_one).mp hrq
    omega
  · have heq := (hk.dvd_iff_eq hr.ne_one).mp hrk
    omega

private lemma gt_D_of_inCriticalCollar_add_two {D p : ℕ} (hD : 2 ≤ D)
    (hcol : InCriticalCollar D (p + 2)) :
    D < p := by
  rcases hcol with ⟨q, k, _, _, hDq, hqk, hp2⟩
  have hmul : (D + 1) * 3 ≤ q * k := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma minFac_gt_D_of_inCriticalCollar {D m : ℕ} (hcol : InCriticalCollar D m) :
    D < m.minFac := by
  rcases hcol with ⟨q, k, hq, hk, hDq, hqk, rfl⟩
  have hm2 : 2 ≤ q * k := by
    have := hq.two_le
    have := hk.two_le
    calc
      2 ≤ 2 * 2 := by decide
      _ ≤ q * k := Nat.mul_le_mul hq.two_le hk.two_le
  have hr_prime : Nat.Prime (q * k).minFac := Nat.minFac_prime (by omega)
  have hr_dvd : (q * k).minFac ∣ q * k := Nat.minFac_dvd (q * k)
  rcases hr_prime.dvd_mul.mp hr_dvd with hrq | hrk
  · have heq := (hq.dvd_iff_eq hr_prime.ne_one).mp hrq
    omega
  · have heq := (hk.dvd_iff_eq hr_prime.ne_one).mp hrk
    omega

/-- **Exact 3-Way Buchstab–Collar Partition Identity**:
For `2 ≤ z ≤ D` and `N + 2 < (D + 1)^3`, every `z`-rough shifted prime `p ∈ (D, N]` is uniquely
either a twin prime (`p + 2 ∈ ℙ`), a medium-factor composite with `(p + 2).minFac ∈ [z, D]`, or an
ordered critical-collar semiprime `p + 2 = q * k` (`D < q ≤ k`). -/
theorem siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar
    {z D N : ℕ} (hz : 2 ≤ z) (hzD : z ≤ D) (hN : N + 2 < (D + 1) ^ 3) :
    (siftedTwinCandidates z D N).card =
      (twinPrimesInWindow D N).card +
        (∑ q ∈ mediumPrimeRange z D, (mediumMinFacSlice D N q).card) +
        (∑ q ∈ collarPrimeRange D N,
          (orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card) := by
  classical
  have hD2 : 2 ≤ D := le_trans hz hzD
  let Med := (mediumPrimeRange z D).biUnion (mediumMinFacSlice D N)
  let Col := twinCriticalCollarFinset D N
  have hext : siftedTwinCandidates z D N = (twinPrimesInWindow D N ∪ Med) ∪ Col := by
    ext p
    simp only [Finset.mem_union]
    constructor
    · intro hpS
      simp only [siftedTwinCandidates, Finset.mem_filter, Finset.mem_Ioc] at hpS
      rcases hpS with ⟨⟨hDp, hpN⟩, hp_prime, hrough⟩
      by_cases hp2 : Nat.Prime (p + 2)
      · refine Or.inl (Or.inl ?_)
        simp only [twinPrimesInWindow, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hDp, hpN⟩, hp_prime, hp2⟩
      · let q := (p + 2).minFac
        have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
        have hq_dvd : q ∣ p + 2 := Nat.minFac_dvd (p + 2)
        have hzq : z ≤ q := hrough q hq_prime hq_dvd
        by_cases hqD : q ≤ D
        · refine Or.inl (Or.inr ?_)
          simp only [Med, Finset.mem_biUnion, mediumPrimeRange, mediumMinFacSlice,
            Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          exact ⟨q, ⟨⟨hzq, hqD⟩, hq_prime⟩, ⟨hDp, hpN⟩, hp_prime, hp2, rfl⟩
        · refine Or.inr ?_
          have hroughD : IsRough (D + 1) (p + 2) := by
            intro r hr hr_dvd
            have hq_le_r : q ≤ r := Nat.minFac_le_of_dvd hr.two_le hr_dvd
            omega
          have hcol : InCriticalCollar D (p + 2) :=
            inCriticalCollar_of_composite_isRough (by omega) hp2 hroughD (by omega)
          simp only [Col, twinCriticalCollarFinset, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, hpN⟩, hp_prime, hcol⟩
    · rintro ((hpT | hpM) | hpC)
      · simp only [twinPrimesInWindow, Finset.mem_filter, Finset.mem_Ioc] at hpT
        rcases hpT with ⟨⟨hDp, hpN⟩, hp_prime, hp2_prime⟩
        simp only [siftedTwinCandidates, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨hDp, hpN⟩, hp_prime, fun r hr hr_dvd => ?_⟩
        rcases hp2_prime.eq_one_or_self_of_dvd r hr_dvd with rfl | rfl
        · exact absurd rfl hr.ne_one
        · omega
      · simp only [Med, Finset.mem_biUnion, mediumPrimeRange, mediumMinFacSlice,
          Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hpM
        rcases hpM with ⟨q, ⟨⟨hzq, _⟩, _⟩, ⟨hDp, hpN⟩, hp_prime, _, hmin_eq⟩
        simp only [siftedTwinCandidates, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨hDp, hpN⟩, hp_prime, fun r hr hr_dvd => ?_⟩
        have hmin_le : (p + 2).minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hr_dvd
        omega
      · simp only [Col, twinCriticalCollarFinset, Finset.mem_filter, Finset.mem_Icc] at hpC
        rcases hpC with ⟨⟨_, hpN⟩, hp_prime, hcol⟩
        simp only [siftedTwinCandidates, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨gt_D_of_inCriticalCollar_add_two hD2 hcol, hpN⟩, hp_prime,
          isRough_of_inCriticalCollar hzD hcol⟩
  have hdisj_TM : Disjoint (twinPrimesInWindow D N) Med := by
    refine Finset.disjoint_left.mpr fun p hpT hpM => ?_
    simp only [twinPrimesInWindow, Finset.mem_filter] at hpT
    simp only [Med, Finset.mem_biUnion, mediumMinFacSlice, Finset.mem_filter] at hpM
    rcases hpM with ⟨_, _, _, _, hnp2, _⟩
    exact hnp2 hpT.2.2
  have hdisj_TC : Disjoint (twinPrimesInWindow D N) Col := by
    refine Finset.disjoint_left.mpr fun p hpT hpC => ?_
    simp only [twinPrimesInWindow, Finset.mem_filter] at hpT
    simp only [Col, twinCriticalCollarFinset, Finset.mem_filter] at hpC
    exact not_inCriticalCollar_of_prime hpT.2.2 hpC.2.2
  have hdisj_MC : Disjoint Med Col := by
    refine Finset.disjoint_left.mpr fun p hpM hpC => ?_
    simp only [Med, Finset.mem_biUnion, mediumPrimeRange, mediumMinFacSlice,
      Finset.mem_filter, Finset.mem_Icc] at hpM
    simp only [Col, twinCriticalCollarFinset, Finset.mem_filter] at hpC
    rcases hpM with ⟨q, ⟨⟨_, hqD⟩, _⟩, _, _, _, hmin_eq⟩
    have hgt := minFac_gt_D_of_inCriticalCollar hpC.2.2
    omega
  have hdisj_TMC : Disjoint (twinPrimesInWindow D N ∪ Med) Col :=
    Finset.disjoint_union_left.mpr ⟨hdisj_TC, hdisj_MC⟩
  have hdisj_medSlices : Set.PairwiseDisjoint (mediumPrimeRange z D : Set ℕ)
      (mediumMinFacSlice D N) := by
    intro q₁ _ q₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    simp only [mediumMinFacSlice, Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.2.2.symm.trans hp₂.2.2.2)
  rw [hext, Finset.card_union_of_disjoint hdisj_TMC, Finset.card_union_of_disjoint hdisj_TM,
    Finset.card_biUnion hdisj_medSlices,
    ← twinCriticalCollarFinset_card_eq_sum_orderedSlices hD2 N]

/-- **Single-Window Sub-Factor-of-2 Critical-Collar Existence Theorem**:
If at scale `(z, D, N)` (`2 ≤ z ≤ D`, `N + 2 < (D + 1)^3`), the sifted net count after medium
Buchstab subtraction meets `(collarAntideriv (1 / 2) - collarAntideriv α) * W - E_sieve` while the
ordered critical-collar semiprime count is at most `(2 - η) * log(1 / α - 1) * W + E_collar` with
`E_sieve + E_collar < η * log(1 / α - 1) * W` (`0 < α < 1`), then `(D, N]` contains a twin prime
pair `(p, p + 2)`. -/
theorem exists_twinPrime_inWindow_of_subFactorTwo_collar
    {z D N : ℕ} (hz : 2 ≤ z) (hzD : z ≤ D) (hN : N + 2 < (D + 1) ^ 3)
    {α W η E_sieve E_collar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hSieve :
      (collarAntideriv (1 / 2) - collarAntideriv α) * W - E_sieve ≤
        ((siftedTwinCandidates z D N).card : ℝ) -
          ∑ q ∈ mediumPrimeRange z D, ((mediumMinFacSlice D N q).card : ℝ))
    (hCollar :
      (∑ q ∈ collarPrimeRange D N,
        ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) ≤
        (2 - η) * Real.log (1 / α - 1) * W + E_collar)
    (hMargin : E_sieve + E_collar < η * Real.log (1 / α - 1) * W) :
    ∃ p ∈ Finset.Ioc D N, Nat.Prime p ∧ Nat.Prime (p + 2) := by
  have hpart := siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar hz hzD hN
  have hpart_real : ((siftedTwinCandidates z D N).card : ℝ) =
      ((twinPrimesInWindow D N).card : ℝ) +
        (∑ q ∈ mediumPrimeRange z D, ((mediumMinFacSlice D N q).card : ℝ)) +
        (∑ q ∈ collarPrimeRange D N,
          ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) := by
    exact_mod_cast hpart
  rw [collarAntideriv_half_sub_eq hα0 hα1] at hSieve
  have hcard_pos_real : (0 : ℝ) < ((twinPrimesInWindow D N).card : ℝ) := by
    linarith
  have hcard_pos : 0 < (twinPrimesInWindow D N).card := by
    exact_mod_cast hcard_pos_real
  rcases Finset.card_pos.mp hcard_pos with ⟨p, hp⟩
  classical
  simp only [twinPrimesInWindow, Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2.1, hp.2.2⟩

/-- **Sub-Factor-of-2 Critical-Collar Twin-Prime Theorem**:
If arbitrarily large scales `D ≥ N₀` admit a sub-factor-of-2 critical-collar bound relative to the
Jurkat–Richert parity-equilibrium density, then `TwinPrimeConjecture` holds. -/
theorem twinPrimeConjecture_of_subFactorTwo_collar
    (hAsymp : ∀ N₀ : ℕ, ∃ (z D N : ℕ) (α W η E_sieve E_collar : ℝ),
      N₀ ≤ D ∧ 2 ≤ z ∧ z ≤ D ∧ N + 2 < (D + 1) ^ 3 ∧
      0 < α ∧ α < 1 ∧
      (collarAntideriv (1 / 2) - collarAntideriv α) * W - E_sieve ≤
        ((siftedTwinCandidates z D N).card : ℝ) -
          ∑ q ∈ mediumPrimeRange z D, ((mediumMinFacSlice D N q).card : ℝ) ∧
      (∑ q ∈ collarPrimeRange D N,
        ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) ≤
        (2 - η) * Real.log (1 / α - 1) * W + E_collar ∧
      E_sieve + E_collar < η * Real.log (1 / α - 1) * W) :
    TwinPrimeConjecture := by
  intro N₀
  rcases hAsymp N₀ with
    ⟨z, D, N, α, W, η, E_sieve, E_collar, hN₀D, hz, hzD, hN, hα0, hα1, hSieve, hCollar, hMargin⟩
  rcases exists_twinPrime_inWindow_of_subFactorTwo_collar hz hzD hN hα0 hα1 hSieve hCollar hMargin
    with ⟨p, hp_mem, hp, hp2⟩
  have hDp : D < p := (Finset.mem_Ioc.mp hp_mem).1
  exact ⟨p, by omega, hp, hp2⟩

/-- Equivalent prime-gap formulation `H_1 ≤ 2` (`BoundedPrimeGapAtMost 1 2`) from sub-factor-of-2
critical-collar cancellation. -/
theorem boundedPrimeGapAtMost_one_two_of_subFactorTwo_collar
    (hAsymp : ∀ N₀ : ℕ, ∃ (z D N : ℕ) (α W η E_sieve E_collar : ℝ),
      N₀ ≤ D ∧ 2 ≤ z ∧ z ≤ D ∧ N + 2 < (D + 1) ^ 3 ∧
      0 < α ∧ α < 1 ∧
      (collarAntideriv (1 / 2) - collarAntideriv α) * W - E_sieve ≤
        ((siftedTwinCandidates z D N).card : ℝ) -
          ∑ q ∈ mediumPrimeRange z D, ((mediumMinFacSlice D N q).card : ℝ) ∧
      (∑ q ∈ collarPrimeRange D N,
        ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) ≤
        (2 - η) * Real.log (1 / α - 1) * W + E_collar ∧
      E_sieve + E_collar < η * Real.log (1 / α - 1) * W) :
    BoundedPrimeGapAtMost 1 2 :=
  boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture.mpr
    (twinPrimeConjecture_of_subFactorTwo_collar hAsymp)

end TruthMines.TwinPrimeParityBarrier
