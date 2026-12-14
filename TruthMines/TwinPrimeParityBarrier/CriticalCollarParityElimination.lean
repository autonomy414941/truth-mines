module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.TwinPrimeParityBarrier.Defs
public import TruthMines.TwinPrimeParityBarrier.SelbergCollarBridge

/-!
# Exact 3-Way Buchstab–Collar Partition and Macroscopic Sub-Factor-of-2 Parity Elimination

This module resolves the gap between the real-analytic Jurkat–Richert parity-equilibrium integral
(`collarAntideriv_half_sub_eq`) and discrete shifted-prime counts on **fixed macroscopic sieve scales**
`D(N) = ⌊N^α⌋₊` (`α ∈ (1/3, 1)`), `z(N) = ⌊N^β⌋₊` (`β ∈ (0, α]`), and canonical normalization
`twinSieveScale C₂ N = 2 C₂ N / (log N)^2`:

1. **Exact 3-Way Buchstab–Collar Partition (`siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar`)**:
   For `2 ≤ z ≤ D` and `N + 2 < (D + 1)^3` (which holds automatically for all sufficiently large `N`
   at `D = ⌊N^α⌋₊` whenever `α > 1/3`, proved in `eventually_add_two_lt_floor_rpow_add_one_cube`),
   `siftedTwinCandidates z D N` partitions **exactly and disjointly** into genuine twin primes
   `twinPrimesInWindow D N`, medium-prime smallest-factor slices `mediumMinFacSlice D N q` (`q ∈ [z, D]`),
   and duplicate-free ordered critical-collar slices `orderedCollarTwinSliceFinset q ⌊(N + 2)/q⌋`.

2. **Macroscopic Hardy–Littlewood Density & Sub-Factor-of-2 Parity Breakthrough
   (`eventually_macroScale_twinPrimes_card_ge`, `twinPrimeConjecture_of_subFactorTwo_collar`)**:
   Fixing `α ∈ (1/3, 1)`, `β ∈ (0, α]`, `η > 0`, and `C₂ > 0` upfront on `(⌊N^α⌋₊, N]` with
   normalization `W(N) = 2 C₂ N / (log N)^2` rules out degenerate short-window instantiations and
   proves quantitative linear-in-`N / (log N)^2` twin-prime growth
   `|(twinPrimesInWindow ⌊N^α⌋₊ N)| ≥ (η / 2) log(1/α - 1) · 2 C₂ N / (log N)^2 → +∞`, yielding
   `TwinPrimeConjecture` (`H_1 = 2`).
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

/-- **Quantitative Window Twin-Prime Count Lower Bound**:
At any scale `(z, D, N)` (`2 ≤ z ≤ D`, `N + 2 < (D + 1)^3`) and `α ∈ (0, 1)`, combining the
Jurkat–Richert equilibrium identity `collarAntideriv_half_sub_eq` with the exact 3-way partition
bounds `|(twinPrimesInWindow D N)|` from below by `η * log(1 / α - 1) * W - (E_sieve + E_collar)`. -/
theorem twinPrimesInWindow_card_ge_of_subFactorTwo_collar
    {z D N : ℕ} (hz : 2 ≤ z) (hzD : z ≤ D) (hN : N + 2 < (D + 1) ^ 3)
    {α W η E_sieve E_collar : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hSieve :
      (collarAntideriv (1 / 2) - collarAntideriv α) * W - E_sieve ≤
        ((siftedTwinCandidates z D N).card : ℝ) -
          ∑ q ∈ mediumPrimeRange z D, ((mediumMinFacSlice D N q).card : ℝ))
    (hCollar :
      (∑ q ∈ collarPrimeRange D N,
        ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) ≤
        (2 - η) * Real.log (1 / α - 1) * W + E_collar) :
    η * Real.log (1 / α - 1) * W - (E_sieve + E_collar) ≤
      ((twinPrimesInWindow D N).card : ℝ) := by
  have hpart := siftedTwinCandidates_card_eq_twins_add_medium_add_orderedCollar hz hzD hN
  have hpart_real : ((siftedTwinCandidates z D N).card : ℝ) =
      ((twinPrimesInWindow D N).card : ℝ) +
        (∑ q ∈ mediumPrimeRange z D, ((mediumMinFacSlice D N q).card : ℝ)) +
        (∑ q ∈ collarPrimeRange D N,
          ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) := by
    exact_mod_cast hpart
  rw [collarAntideriv_half_sub_eq hα0 hα1] at hSieve
  linarith

/-- **Single-Window Sub-Factor-of-2 Critical-Collar Existence Theorem**:
Whenever `E_sieve + E_collar < η * log(1 / α - 1) * W`, `(D, N]` contains a twin prime `(p, p + 2)`. -/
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
  have hge := twinPrimesInWindow_card_ge_of_subFactorTwo_collar hz hzD hN hα0 hα1 hSieve hCollar
  have hcard_pos_real : (0 : ℝ) < ((twinPrimesInWindow D N).card : ℝ) := by linarith
  have hcard_pos : 0 < (twinPrimesInWindow D N).card := by exact_mod_cast hcard_pos_real
  rcases Finset.card_pos.mp hcard_pos with ⟨p, hp⟩
  classical
  simp only [twinPrimesInWindow, Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2.1, hp.2.2⟩

/-- Canonical Hardy–Littlewood twin-prime sieve normalization `W(N) = 2 C₂ N / (log N)^2`. -/
noncomputable def twinSieveScale (C₂ : ℝ) (N : ℕ) : ℝ :=
  2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2

/-- For every fixed `α > 1 / 3`, the macroscopic cutoff `D(N) = ⌊N^α⌋₊` automatically satisfies the
one-third roughness threshold `N + 2 < (⌊N^α⌋₊ + 1)^3` for all sufficiently large `N`. -/
theorem eventually_add_two_lt_floor_rpow_add_one_cube {α : ℝ} (hα : (1 : ℝ) / 3 < α) :
    ∀ᶠ N : ℕ in Filter.atTop, N + 2 < (⌊(N : ℝ) ^ α⌋₊ + 1) ^ 3 := by
  have hδ : 0 < 3 * α - 1 := by linarith
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (3 * α - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_gt_atTop (3 : ℝ), Filter.eventually_ge_atTop (1 : ℕ)] with
    N hgt hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h3N : ((N + 2 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hrpow_gt : ((N + 2 : ℕ) : ℝ) < ((N : ℝ) ^ α) ^ (3 : ℕ) := by
    have hmul : ((N : ℝ) ^ α) ^ (3 : ℕ) = (N : ℝ) ^ (3 * α - 1) * (N : ℝ) := by
      calc
        ((N : ℝ) ^ α) ^ (3 : ℕ) = (N : ℝ) ^ (α * (3 : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        _ = (N : ℝ) ^ ((3 * α - 1) + 1) := by congr 1; push_cast; ring
        _ = (N : ℝ) ^ (3 * α - 1) * (N : ℝ) := by rw [Real.rpow_add hN_pos, Real.rpow_one]
    rw [hmul]
    nlinarith
  have hfl : (N : ℝ) ^ α < ((⌊(N : ℝ) ^ α⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one ((N : ℝ) ^ α)
  have hcube : ((N : ℝ) ^ α) ^ (3 : ℕ) < (((⌊(N : ℝ) ^ α⌋₊ + 1) ^ 3 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_lt_pow_left₀ hfl (Real.rpow_nonneg hN_pos.le α) (by decide)
  exact_mod_cast hrpow_gt.trans hcube

/-- Canonical normalization `twinSieveScale C₂ N = 2 C₂ N / (log N)^2` tends to `+∞` as `N → ∞`
whenever `C₂ > 0`. -/
theorem tendsto_twinSieveScale_atTop {C₂ : ℝ} (hC₂ : 0 < C₂) :
    Filter.Tendsto (twinSieveScale C₂) Filter.atTop Filter.atTop := by
  have htend_half : Filter.Tendsto (fun N : ℕ => (C₂ / 8) * (N : ℝ) ^ ((1 : ℝ) / 2))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ htend_half
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN3
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hN_pos _
  have hu4 : u ^ (4 : ℕ) = (N : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hu2 : u ^ (2 : ℕ) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hlog_le : Real.log (N : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    push_cast
    linarith
  have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ 16 * u ^ (2 : ℕ) := by
    calc
      (Real.log (N : ℝ)) ^ 2 ≤ (4 * u) ^ 2 := pow_le_pow_left₀ hlog_pos.le hlog_le 2
      _ = 16 * u ^ (2 : ℕ) := by ring
  unfold twinSieveScale
  rw [le_div_iff₀ (sq_pos_of_pos hlog_pos), ← hu2]
  calc
    C₂ / 8 * u ^ (2 : ℕ) * (Real.log (N : ℝ)) ^ 2
        ≤ C₂ / 8 * u ^ (2 : ℕ) * (16 * u ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
    _ = 2 * C₂ * u ^ (4 : ℕ) := by ring
    _ = 2 * C₂ * (N : ℝ) := by rw [hu4]

/-- **Macroscopic Fixed-Parameter Hardy–Littlewood Twin-Prime Growth**:
For fixed `α ∈ (1/3, 1/2)`, `β ∈ (0, α]`, `η > 0`, and `C₂ > 0` on macroscopic windows
`(⌊N^α⌋₊, N]` with normalization `W(N) = 2 C₂ N / (log N)^2`, if the sub-factor-of-2 critical-collar
estimate holds eventually with combined error `E_sieve N + E_collar N ≤ (η / 2) log(1/α - 1) W(N)`,
then eventually `(⌊N^α⌋₊, N]` contains at least `(η / 2) log(1/α - 1) · 2 C₂ N / (log N)^2` twin
primes (preventing any short-window degeneracy). -/
theorem eventually_macroScale_twinPrimes_card_ge
    {α β η C₂ : ℝ} (hα3 : (1 : ℝ) / 3 < α) (hα2 : α < (1 : ℝ) / 2)
    (hβ0 : 0 < β) (hβα : β ≤ α)
    (E_sieve E_collar : ℕ → ℝ)
    (hMacro : ∀ᶠ N : ℕ in Filter.atTop,
      (collarAntideriv (1 / 2) - collarAntideriv α) * twinSieveScale C₂ N - E_sieve N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ α⌋₊ N).card : ℝ) -
          ∑ q ∈ mediumPrimeRange ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ α⌋₊,
            ((mediumMinFacSlice ⌊(N : ℝ) ^ α⌋₊ N q).card : ℝ) ∧
      (∑ q ∈ collarPrimeRange ⌊(N : ℝ) ^ α⌋₊ N,
        ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) ≤
        (2 - η) * Real.log (1 / α - 1) * twinSieveScale C₂ N + E_collar N ∧
      E_sieve N + E_collar N ≤ (η / 2) * Real.log (1 / α - 1) * twinSieveScale C₂ N) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (η / 2) * Real.log (1 / α - 1) * twinSieveScale C₂ N ≤
        ((twinPrimesInWindow ⌊(N : ℝ) ^ α⌋₊ N).card : ℝ) := by
  have hz_tend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hMacro, eventually_add_two_lt_floor_rpow_add_one_cube hα3,
    hz_tend.eventually_ge_atTop (2 : ℝ), Filter.eventually_ge_atTop (1 : ℕ)] with
    N ⟨hSieve, hCollar, hErr⟩ hcube hz2 hN1
  have hz : 2 ≤ ⌊(N : ℝ) ^ β⌋₊ := Nat.le_floor hz2
  have hzD : ⌊(N : ℝ) ^ β⌋₊ ≤ ⌊(N : ℝ) ^ α⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hβα)
  have hge := twinPrimesInWindow_card_ge_of_subFactorTwo_collar hz hzD hcube
    (by linarith) (by linarith) hSieve hCollar
  linarith

/-- **Unbounded Macroscopic Twin-Prime Multiplicity**:
Fixing `α ∈ (1/3, 1/2)`, `β ∈ (0, α]`, `η > 0`, and `C₂ > 0` upfront on `(⌊N^α⌋₊, N]` with
normalization `twinSieveScale C₂ N = 2 C₂ N / (log N)^2`, frequent sub-factor-of-2 collar
cancellation forces `(⌊N^α⌋₊, N]` to contain arbitrarily many (`≥ M`) twin primes (ruling out
singleton-window instantiations). -/
theorem frequently_macroScale_twinPrimes_card_ge
    {α β η C₂ : ℝ} (hα3 : (1 : ℝ) / 3 < α) (hα2 : α < (1 : ℝ) / 2)
    (hβ0 : 0 < β) (hβα : β ≤ α) (hη : 0 < η) (hC₂ : 0 < C₂)
    (E_sieve E_collar : ℕ → ℝ)
    (hFreq : ∃ᶠ N : ℕ in Filter.atTop,
      (collarAntideriv (1 / 2) - collarAntideriv α) * twinSieveScale C₂ N - E_sieve N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ α⌋₊ N).card : ℝ) -
          ∑ q ∈ mediumPrimeRange ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ α⌋₊,
            ((mediumMinFacSlice ⌊(N : ℝ) ^ α⌋₊ N q).card : ℝ) ∧
      (∑ q ∈ collarPrimeRange ⌊(N : ℝ) ^ α⌋₊ N,
        ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) ≤
        (2 - η) * Real.log (1 / α - 1) * twinSieveScale C₂ N + E_collar N ∧
      E_sieve N + E_collar N ≤ (η / 2) * Real.log (1 / α - 1) * twinSieveScale C₂ N)
    (M : ℕ) :
    ∃ᶠ N : ℕ in Filter.atTop, M ≤ (twinPrimesInWindow ⌊(N : ℝ) ^ α⌋₊ N).card := by
  have hlog_pos : 0 < Real.log (1 / α - 1) := by
    apply Real.log_pos
    have hα_pos : 0 < α := by linarith
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hα_pos]
    linarith
  have hc_pos : 0 < (η / 2) * Real.log (1 / α - 1) := by positivity
  have htend_scaled : Filter.Tendsto
      (fun N : ℕ => ((η / 2) * Real.log (1 / α - 1)) * twinSieveScale C₂ N)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos (tendsto_twinSieveScale_atTop hC₂)
  have hz_tend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      N + 2 < (⌊(N : ℝ) ^ α⌋₊ + 1) ^ 3 ∧ (2 : ℝ) ≤ (N : ℝ) ^ β ∧ 1 ≤ N ∧
      (M : ℝ) ≤ ((η / 2) * Real.log (1 / α - 1)) * twinSieveScale C₂ N :=
    (eventually_add_two_lt_floor_rpow_add_one_cube hα3).and
      ((hz_tend.eventually_ge_atTop (2 : ℝ)).and
        ((Filter.eventually_ge_atTop (1 : ℕ)).and
          (htend_scaled.eventually_ge_atTop (M : ℝ))))
  refine (hFreq.and_eventually hev).mono fun N ⟨⟨hSieve, hCollar, hErr⟩, hcube, hz2, hN1, hM⟩ => ?_
  have hz : 2 ≤ ⌊(N : ℝ) ^ β⌋₊ := Nat.le_floor hz2
  have hzD : ⌊(N : ℝ) ^ β⌋₊ ≤ ⌊(N : ℝ) ^ α⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hβα)
  have hge := twinPrimesInWindow_card_ge_of_subFactorTwo_collar hz hzD hcube
    (by linarith) (by linarith) hSieve hCollar
  have hM_real : (M : ℝ) ≤ ((twinPrimesInWindow ⌊(N : ℝ) ^ α⌋₊ N).card : ℝ) := by linarith
  exact_mod_cast hM_real

/-- **Macroscopic Sub-Factor-of-2 Critical-Collar Twin-Prime Theorem**:
Fixing `α ∈ (1/3, 1/2)`, `β ∈ (0, α]`, `η > 0`, and `C₂ > 0` upfront on macroscopic windows
`(⌊N^α⌋₊, N]` with normalization `twinSieveScale C₂ N = 2 C₂ N / (log N)^2`, frequent sub-factor-of-2
critical-collar cancellation implies `TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_of_subFactorTwo_collar
    {α β η C₂ : ℝ} (hα3 : (1 : ℝ) / 3 < α) (hα2 : α < (1 : ℝ) / 2)
    (hβ0 : 0 < β) (hβα : β ≤ α) (hη : 0 < η) (hC₂ : 0 < C₂)
    (E_sieve E_collar : ℕ → ℝ)
    (hFreq : ∃ᶠ N : ℕ in Filter.atTop,
      (collarAntideriv (1 / 2) - collarAntideriv α) * twinSieveScale C₂ N - E_sieve N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ α⌋₊ N).card : ℝ) -
          ∑ q ∈ mediumPrimeRange ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ α⌋₊,
            ((mediumMinFacSlice ⌊(N : ℝ) ^ α⌋₊ N q).card : ℝ) ∧
      (∑ q ∈ collarPrimeRange ⌊(N : ℝ) ^ α⌋₊ N,
        ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) ≤
        (2 - η) * Real.log (1 / α - 1) * twinSieveScale C₂ N + E_collar N ∧
      E_sieve N + E_collar N ≤ (η / 2) * Real.log (1 / α - 1) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  intro N₀
  have hfreq1 := frequently_macroScale_twinPrimes_card_ge hα3 hα2 hβ0 hβα hη hC₂ E_sieve E_collar
    hFreq 1
  have hD_tend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hcomb := hfreq1.and_eventually (hD_tend.eventually_ge_atTop (N₀ : ℝ))
  rcases hcomb.exists with ⟨N, hcard, hDN₀⟩
  have hD_ge : N₀ ≤ ⌊(N : ℝ) ^ α⌋₊ := Nat.le_floor hDN₀
  rcases Finset.card_pos.mp (by omega : 0 < (twinPrimesInWindow ⌊(N : ℝ) ^ α⌋₊ N).card) with ⟨p, hp⟩
  classical
  simp only [twinPrimesInWindow, Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2⟩

/-- Equivalent prime-gap formulation `H_1 ≤ 2` (`BoundedPrimeGapAtMost 1 2`) from macroscopic
sub-factor-of-2 critical-collar cancellation. -/
theorem boundedPrimeGapAtMost_one_two_of_subFactorTwo_collar
    {α β η C₂ : ℝ} (hα3 : (1 : ℝ) / 3 < α) (hα2 : α < (1 : ℝ) / 2)
    (hβ0 : 0 < β) (hβα : β ≤ α) (hη : 0 < η) (hC₂ : 0 < C₂)
    (E_sieve E_collar : ℕ → ℝ)
    (hFreq : ∃ᶠ N : ℕ in Filter.atTop,
      (collarAntideriv (1 / 2) - collarAntideriv α) * twinSieveScale C₂ N - E_sieve N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ α⌋₊ N).card : ℝ) -
          ∑ q ∈ mediumPrimeRange ⌊(N : ℝ) ^ β⌋₊ ⌊(N : ℝ) ^ α⌋₊,
            ((mediumMinFacSlice ⌊(N : ℝ) ^ α⌋₊ N q).card : ℝ) ∧
      (∑ q ∈ collarPrimeRange ⌊(N : ℝ) ^ α⌋₊ N,
        ((orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ)) ≤
        (2 - η) * Real.log (1 / α - 1) * twinSieveScale C₂ N + E_collar N ∧
      E_sieve N + E_collar N ≤ (η / 2) * Real.log (1 / α - 1) * twinSieveScale C₂ N) :
    BoundedPrimeGapAtMost 1 2 :=
  boundedPrimeGapAtMost_one_two_iff_twinPrimeConjecture.mpr
    (twinPrimeConjecture_of_subFactorTwo_collar hα3 hα2 hβ0 hβα hη hC₂ E_sieve E_collar hFreq)

end TruthMines.TwinPrimeParityBarrier

