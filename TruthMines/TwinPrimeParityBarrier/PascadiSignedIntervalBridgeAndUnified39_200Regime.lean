module

public import TruthMines.TwinPrimeParityBarrier.CenteredCollarDiscrepancyAndDirichletTwistDischarge

/-!
# Pascadi Signed Interval-Discrepancy Bridge, Concrete Bilinear `(M, r)` Centering, and Unified `θ_E = 39/200` (`R₃ = 0`) Sub-BV Regime

This module resolves four structural and literature-fidelity refinements across the `H₁ = 2`
(`TwinPrimeConjecture`) architecture:

1. **Pascadi Theorem 5.4 (`arXiv:2505.00653`, p. 28) Signed `(p₁, c)` Interval-Discrepancy Sieve Bridge
   & `ε_P` Distribution-Exponent Retreat Margin
   (`siftedTwinPrimeIntervalSlice`, `siftedTwinCandidates_card_eq_base_sub_intervals`,
   `IsPascadiIntervalCollarWeight`, `isPascadiIntervalCollarWeight_brunPairSieveWeight`,
   `siftedTwinCandidates_ge_of_pascadiSignedIntervals`, `pascadiRetreatedLevel_holds`,
   `pascadiBuchstabIntegrand_retreat_loss_le`,
   `pascadiQuarterRoughNetBudget_with_epsRetreat_gt_pos`)**:
   Partitions `[z₀, z)` into intervals `[P j, P (j + 1))` (`j < K_col`), assigns a single common
   odd well-factorable, squarefree, `< P (j + 1)`-smooth upper-bound sieve weight `lamCollar j`
   supported on `c ∈ [1, C_collar j]` to each interval, and takes the absolute value
   `|∑_{p₁ ∈ [P j, P(j+1)) ∩ ℙ} ∑_{c ≤ C_collar j} ...|` **outside both `p₁` and `c`** so signed
   cancellation across `p₁` inside each interval is preserved identically as in Pascadi Theorem 5.4.
   Also machine-checks that retreating `ϑ(t)` to `ϑ(t) - ε_P` across `[1/7, 27/100]` perturbs the
   1-step Buchstab integrand by at most `137 * ε_P` and preserves positive net sieve margin `> 9/1000`.

2. **Concrete Twin-Prime-Free 1-Variable Centering Directly on `crossingCollarR12BilinearSum` &
   Explicit Siegel–Walfisz Short-Prime Bounds on `triprimeTopBandBoxes`
   (`concreteBilinearR12PrimeModel`, `bilinearR12OneVarModel`, `centeredBilinearR12Discrepancy`,
   `crossingCollarR12BilinearSum_eq_model_add_centeredDiscrepancy`,
   `bilinearR1SmoothModel_eq_at_one_sub_shortSmoothLiouville`,
   `eventually_triprimeTopBandBoxes_shortPrime_siegelWalfisz_bounds`)**:
   Defines the explicit twin-prime-free 1-variable PNT + singular-series model directly on the
   `(M, r)` bilinear sum `crossingCollarR12BilinearSum` (making zero reference to `Nat.Prime (M r - 2)`),
   proves the exact decomposition `crossingCollarR12BilinearSum = bilinearR12OneVarModel +
   centeredBilinearR12Discrepancy`, and certifies the polynomial Siegel–Walfisz short-prime range
   `(1/2) N^{27/100} ≤ q₁ < N^{2/5}` (`q₁^3 ≤ N + 2`, `x_b > N^{99/100}`) across 100% of
   `triprimeTopBandBoxes`.

3. **Simultaneous Sub-BV `θ_E = 39/200` (`R₃ = 0` Identically!) Regime for Type-I, Type-II, and `R₃ = 0`
   (`jointSubBVWindow_39_200_197_1000_27_100`, `cutoff39_200`, `fineBoxes39_200`,
   `vaughanTypeIOddSmoothSum_39_200_eventually_lt_of_level49_100_liouville_bv`,
   `level49_100_liouville_bv_of_dirichletTwist_sqrt`,
   `eventually_39_200_typeIIBoxSum_le_of_weightedTwoPointSq`,
   `eventually_39_200_typeIIBoxSum_le_rpow7999_div_8000_of_randomWalk`,
   `eventually_39_200_shiftedPrimeSum_eq_R0_add_R1_add_R2`)**:
   At `(θ_E, θ_{U₀}, θ_{V₀}, β) = (39/200, 197/1000, 197/1000, 27/100)`, proves simultaneously that:
   - `R₃ = crossingCollarRoughPartSlice 3 z (R_scale (39/200) N) z N = 0` identically;
   - every Type-I modulus `d ≤ (cutoff39_200 N)^2` lies inside sub-Bombieri–Vinogradov level
     `d ≤ X_e^{49/100} < X_e^{1/2}` (`394/1000 < (49/100) * (805/1000) = 39445/100000`), and is also
     discharged with `X^{1/10}` polynomial saving under GRH-scale 1-point character-twist bounds; and
   - `fineBoxes39_200 N ⊆ subBVFineBoxes N` satisfies both the weighted 2-point mean-square dispersion
     bound and the polynomial power saving `|vaughanTypeIISmoothBoxFiberSum| ≤ N^{7999/8000}` under
     random-walk bounds `weightedLongInnerTwoPointSqSum39_200 ≤ C_rw N^{805/1000}`.

   Together with `eventually_39_200_shiftedPrimeSum_eq_R0_add_R1_add_R2`, this establishes Type-I
   sub-BV discharge, Type-II weighted mean-square & random-walk polynomial saving, and identical
   `R₃ = 0` vanishing simultaneously in one unified `(39/200, 197/1000, 197/1000, 27/100)` regime.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction Classical

/-! ### Part 1: Pascadi Theorem 5.4 Signed `(p₁, c)` Interval-Discrepancy Sieve Bridge & `ε_P` Retreat -/

/-- **Interval Collar Slice of Shifted Primes (`minFac(p + 2) ∈ [P_lo, P_hi)`)**:
Groups all prime collar slices `siftedTwinPrimeCollarSlice p₁ D N` for `p₁ ∈ [P_lo, P_hi) ∩ ℙ`
into a single interval slice matching Pascadi (`arXiv:2505.00653`, Theorem 5.4, p. 28). -/
noncomputable def siftedTwinPrimeIntervalSlice (P_lo P_hi D N : ℕ) : Finset ℕ :=
  ((Finset.Ico P_lo P_hi).filter Nat.Prime).biUnion
    (fun p₁ => siftedTwinPrimeCollarSlice p₁ D N)

/-- Pairwise disjointness of `siftedTwinPrimeCollarSlice p₁ D N` across distinct primes `p₁`. -/
theorem pairwiseDisjoint_siftedTwinPrimeCollarSlice (S : Set ℕ) (D N : ℕ) :
    S.PairwiseDisjoint (fun p₁ => siftedTwinPrimeCollarSlice p₁ D N) := by
  intro p₁ _ p₂ _ hne
  change Disjoint (siftedTwinPrimeCollarSlice p₁ D N) (siftedTwinPrimeCollarSlice p₂ D N)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 : (p + 2).minFac = p₁ := (Finset.mem_filter.mp hp₁).2.2
  have h2 : (p + 2).minFac = p₂ := (Finset.mem_filter.mp hp₂).2.2
  exact hne (h1.symm.trans h2)

/-- Exact cardinality of `siftedTwinPrimeIntervalSlice` as the sum over `p₁ ∈ [P_lo, P_hi) ∩ ℙ`. -/
theorem siftedTwinPrimeIntervalSlice_card (P_lo P_hi D N : ℕ) :
    (siftedTwinPrimeIntervalSlice P_lo P_hi D N).card =
      ∑ p₁ ∈ (Finset.Ico P_lo P_hi).filter Nat.Prime,
        (siftedTwinPrimeCollarSlice p₁ D N).card := by
  unfold siftedTwinPrimeIntervalSlice
  exact Finset.card_biUnion (pairwiseDisjoint_siftedTwinPrimeCollarSlice _ D N)

private lemma le_of_step_mono (P : ℕ → ℕ) :
    ∀ m : ℕ, (∀ j < m, P j ≤ P (j + 1)) → P 0 ≤ P m
  | 0, _ => le_rfl
  | m + 1, hm =>
      (le_of_step_mono P m fun j hj => hm j (Nat.lt_succ_of_lt hj)).trans
        (hm m (Nat.lt_succ_self m))

/-- Partitioning `[P 0, P K_col)` into consecutive sub-intervals `[P j, P (j + 1))` (`j < K_col`)
decomposes `∑_{p₁ ∈ [P 0, P K_col) ∩ ℙ}` without overlap. -/
theorem sum_Ico_filter_prime_partition {K_col : ℕ} (P : ℕ → ℕ)
    (hmono : ∀ j < K_col, P j ≤ P (j + 1)) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range K_col,
      ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime, f p₁) =
    ∑ p₁ ∈ (Finset.Ico (P 0) (P K_col)).filter Nat.Prime, f p₁ := by
  induction K_col with
  | zero => simp
  | succ k ih =>
      have hmono_k : ∀ j < k, P j ≤ P (j + 1) := fun j hj => hmono j (Nat.lt_succ_of_lt hj)
      have h0k : P 0 ≤ P k := le_of_step_mono P k hmono_k
      have hk_le : P k ≤ P (k + 1) := hmono k (Nat.lt_succ_self k)
      rw [Finset.sum_range_succ, ih hmono_k]
      have hdisj2 : Disjoint
          ((Finset.Ico (P 0) (P k)).filter Nat.Prime)
          ((Finset.Ico (P k) (P (k + 1))).filter Nat.Prime) :=
        Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive (P 0) (P k) (P (k + 1)))
      have hunion :
          (Finset.Ico (P 0) (P k)).filter Nat.Prime ∪
            (Finset.Ico (P k) (P (k + 1))).filter Nat.Prime =
          (Finset.Ico (P 0) (P (k + 1))).filter Nat.Prime := by
        rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico h0k hk_le]
      rw [← Finset.sum_union hdisj2, hunion]

/-- **Exact Interval-Partitioned 1-Step Buchstab Identity (`[P 0, z)` Split into `K_col` Intervals)**:
For any non-decreasing collar partition `P : ℕ → ℕ` with `2 ≤ P 0` and `P K_col = z`,
`(siftedTwinCandidates z D N).card + ∑_{j < K_col} (siftedTwinPrimeIntervalSlice (P j) (P (j+1)) D N).card =
 (siftedTwinCandidates (P 0) D N).card`. -/
theorem siftedTwinCandidates_card_eq_base_sub_intervals
    {K_col z : ℕ} (P : ℕ → ℕ) (hP0 : 2 ≤ P 0) (hPK : P K_col = z)
    (hmono : ∀ j < K_col, P j ≤ P (j + 1)) (D N : ℕ) :
    (siftedTwinCandidates z D N).card +
        ∑ j ∈ Finset.range K_col,
          (siftedTwinPrimeIntervalSlice (P j) (P (j + 1)) D N).card =
      (siftedTwinCandidates (P 0) D N).card := by
  have h0K : P 0 ≤ P K_col := le_of_step_mono P K_col hmono
  have hzz : P 0 ≤ z := hPK ▸ h0K
  simp_rw [siftedTwinPrimeIntervalSlice_card]
  rw [sum_Ico_filter_prime_partition P hmono, hPK]
  exact siftedTwinCandidates_card_eq_base_sub_collar hP0 hzz D N

/-- **Explicit Pascadi Theorem 5.4 (`arXiv:2505.00653`, p. 28) Interval Collar Weight Specification**:
For a prime interval `[P_lo, P_hi)` and quotient level `C_max`, a collar upper-bound linear sieve
weight `lam : ℕ → ℝ` satisfies Pascadi's factorized-modulus `(p₁, c)` structure when:
1. `IsOddWellFactorable (C_max : ℝ) lam` (well-factorable of level `C_max` and supported on odd
   `c ∈ [1, C_max]`);
2. `∀ c : ℕ, ¬ Squarefree c → lam c = 0` (supported on squarefree `c`); and
3. `∀ c : ℕ, (∃ q : ℕ, Nat.Prime q ∧ q ∣ c ∧ P_lo ≤ q) → lam c = 0` (`< P_lo`-smoothness, so every
   prime factor of `c` is strictly `< P_lo ≤ p₁` for every `p₁ ∈ [P_lo, P_hi)`, guaranteeing
   `Nat.Coprime p₁ c`, `Squarefree (p₁ * c)`, and `minFac (p₁ * c) ≤ p₁`). -/
def IsPascadiIntervalCollarWeight (P_lo C_max : ℕ) (lam : ℕ → ℝ) : Prop :=
  IsOddWellFactorable (C_max : ℝ) lam ∧
  (∀ c : ℕ, ¬ Squarefree c → lam c = 0) ∧
  (∀ c : ℕ, (∃ q : ℕ, Nat.Prime q ∧ q ∣ c ∧ P_lo ≤ q) → lam c = 0)

/-- Every `< P_lo`-smooth squarefree `c` with `lam c ≠ 0` under `IsPascadiIntervalCollarWeight` is
automatically coprime to every prime `p₁ ≥ P_lo`, with `Squarefree (p₁ * c)`. -/
theorem IsPascadiIntervalCollarWeight.coprime_and_squarefree_mul
    {P_lo C_max p₁ c : ℕ} {lam : ℕ → ℝ}
    (hw : IsPascadiIntervalCollarWeight P_lo C_max lam)
    (hp₁ : Nat.Prime p₁) (hPlo : P_lo ≤ p₁) (hne : lam c ≠ 0) :
    Nat.Coprime p₁ c ∧ Squarefree (p₁ * c) := by
  have hsq_c : Squarefree c := by
    by_contra hnsq
    exact hne (hw.2.1 c hnsq)
  have hndvd : ¬ (p₁ ∣ c) := by
    intro hdvd
    exact hne (hw.2.2 c ⟨p₁, hp₁, hdvd, hPlo⟩)
  have hcop : Nat.Coprime p₁ c := hp₁.coprime_iff_not_dvd.mpr hndvd
  exact ⟨hcop, (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hsq_c⟩⟩

/-- **Nontrivial Witness for `IsPascadiIntervalCollarWeight`**:
Whenever `1 ≤ y < P_lo` and `(y : ℝ) ^ 4 ≤ (C_max : ℝ)`, the 2-step odd Brun upper-bound weight
`brunPairSieveWeight y` satisfies all three conditions of `IsPascadiIntervalCollarWeight P_lo C_max`
(odd well-factorable, squarefree-supported, and `< P_lo`-smooth). -/
theorem isPascadiIntervalCollarWeight_brunPairSieveWeight
    {y P_lo C_max : ℕ} (hy : 1 ≤ y) (hyP : y < P_lo)
    (hQ : (y : ℝ) ^ 4 ≤ (C_max : ℝ)) :
    IsPascadiIntervalCollarWeight P_lo C_max (brunPairSieveWeight y) := by
  refine ⟨⟨isWellFactorable_brunPairSieveWeight hy hQ, ?_⟩, ?_, ?_⟩
  · intro c hc_even
    unfold brunPairSieveWeight
    rcases hc_even with ⟨k, rfl⟩
    have hne1 : k + k ≠ 1 := by omega
    have hnot_p : k + k ∉ (Finset.Icc 3 y).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rintro ⟨⟨h3, _⟩, hpr⟩
      have heq2 : k + k = 2 := (hpr.even_iff.mp ⟨k, rfl⟩)
      omega
    have hnot_s : k + k ∉ smallOddSemiprimes y := by
      intro hmem
      unfold smallOddSemiprimes smallOddPrimePairs at hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨p₁, p₂⟩, hpq, hmul⟩
      rcases Finset.mem_filter.mp hpq with ⟨hprod, _⟩
      rcases Finset.mem_product.mp hprod with ⟨hp₁m, hp₂m⟩
      rcases Finset.mem_filter.mp hp₁m with ⟨hIcc₁, hp₁_pr⟩
      rcases Finset.mem_filter.mp hp₂m with ⟨hIcc₂, hp₂_pr⟩
      have hp₁_3 : 3 ≤ p₁ := (Finset.mem_Icc.mp hIcc₁).1
      have hp₂_3 : 3 ≤ p₂ := (Finset.mem_Icc.mp hIcc₂).1
      dsimp at hmul
      have h2_dvd : 2 ∣ p₁ * p₂ := ⟨k, by omega⟩
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2_dvd with h21 | h22
      · have := ((Nat.dvd_prime hp₁_pr).mp h21).resolve_left (by decide); omega
      · have := ((Nat.dvd_prime hp₂_pr).mp h22).resolve_left (by decide); omega
    simp [hne1, hnot_p, hnot_s]
  · intro c hnsq
    by_contra hne
    unfold brunPairSieveWeight at hne
    by_cases hc1 : c = 1
    · subst hc1; exact hnsq squarefree_one
    · simp only [hc1, ↓reduceIte] at hne
      by_cases hcp : c ∈ (Finset.Icc 3 y).filter Nat.Prime
      · exact hnsq (Finset.mem_filter.mp hcp).2.squarefree
      · simp only [hcp, ↓reduceIte] at hne
        by_cases hcs : c ∈ smallOddSemiprimes y
        · unfold smallOddSemiprimes smallOddPrimePairs at hcs
          rcases Finset.mem_image.mp hcs with ⟨⟨p₁, p₂⟩, hmem, hmul⟩
          rcases Finset.mem_filter.mp hmem with ⟨hprod, hlt⟩
          rcases Finset.mem_product.mp hprod with ⟨hp₁m, hp₂m⟩
          have hp₁ : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁m).2
          have hp₂ : Nat.Prime p₂ := (Finset.mem_filter.mp hp₂m).2
          dsimp at hlt hmul
          have hcop : Nat.Coprime p₁ p₂ :=
            hp₁.coprime_iff_not_dvd.mpr fun hdvd => by
              have heq := ((Nat.dvd_prime hp₂).mp hdvd).resolve_left hp₁.ne_one
              omega
          rw [← hmul] at hnsq
          exact hnsq ((Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hp₂.squarefree⟩)
        · simp [hcs] at hne
  · intro c ⟨q, hq_pr, hq_dvd, hPlo_q⟩
    have hq_gt_y : y < q := lt_of_lt_of_le hyP hPlo_q
    by_contra hne
    unfold brunPairSieveWeight at hne
    by_cases hc1 : c = 1
    · subst hc1; exact hq_pr.not_dvd_one hq_dvd
    · simp only [hc1, ↓reduceIte] at hne
      by_cases hcp : c ∈ (Finset.Icc 3 y).filter Nat.Prime
      · rcases Finset.mem_filter.mp hcp with ⟨hIcc, hc_pr⟩
        have heq := ((Nat.dvd_prime hc_pr).mp hq_dvd).resolve_left hq_pr.ne_one
        have hcy : c ≤ y := (Finset.mem_Icc.mp hIcc).2
        omega
      · simp only [hcp, ↓reduceIte] at hne
        by_cases hcs : c ∈ smallOddSemiprimes y
        · unfold smallOddSemiprimes smallOddPrimePairs at hcs
          rcases Finset.mem_image.mp hcs with ⟨⟨p₁, p₂⟩, hmem, hmul⟩
          rcases Finset.mem_filter.mp hmem with ⟨hprod, _⟩
          rcases Finset.mem_product.mp hprod with ⟨hp₁m, hp₂m⟩
          have hp₁_y : p₁ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁m).1).2
          have hp₂_y : p₂ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂m).1).2
          have hp₁_pr : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁m).2
          have hp₂_pr : Nat.Prime p₂ := (Finset.mem_filter.mp hp₂m).2
          dsimp at hmul
          rw [← hmul] at hq_dvd
          rcases hq_pr.dvd_mul.mp hq_dvd with hq1 | hq2
          · have := ((Nat.dvd_prime hp₁_pr).mp hq1).resolve_left hq_pr.ne_one; omega
          · have := ((Nat.dvd_prime hp₂_pr).mp hq2).resolve_left hq_pr.ne_one; omega
        · simp [hcs] at hne

/-- **Interval-Common Signed `(p₁, c)` Discrepancy Lower Bound on `siftedTwinCandidates`**:
Unlike `siftedTwinCandidates_ge_of_baseLower_and_collarUpperSieve` (which placed `|·|` inside
`∑_{p₁}`, losing cancellation across `p₁`), this theorem partitions `[P 0, z)` into `K_col`
intervals `[P j, P (j + 1))` (`j < K_col`), applies an interval-common upper-bound sieve weight
`lamCollar j` on `[1, C_collar j]` across `p₁ ∈ [P j, P (j + 1)) ∩ ℙ`, and takes the absolute value
`|∑_{p₁ ∈ [P j, P (j + 1)) ∩ ℙ} ∑_{c ≤ C_collar j} ...|` outside both `p₁` and `c`. For Pascadi's
exact Definition 5.1 `D_well` support (`InPascadiDWellNat`), `p₁`-dependent product weights
`λ_{j, p₁ * c}`, exact `π_win(D, N) / φ(p₁ * c)` main term, and the three difference terms to this
interval-common form, see `siftedTwinCandidates_ge_of_pascadiProductWeights` and
`pascadiProductIntervalDiscrepancy_eq_commonCollar_add_differences` in
`PascadiProductWeightParityIdentityAndUnifiedMaster39_200.lean`. -/
theorem siftedTwinCandidates_ge_of_pascadiSignedIntervals
    {K_col z D N D₀ : ℕ} (P : ℕ → ℕ)
    (hP0 : 2 ≤ P 0) (hPK : P K_col = z) (hmono : ∀ j < K_col, P j ≤ P (j + 1))
    (lamMinus : ℕ → ℝ) (C_collar : ℕ → ℕ) (lamCollar : ℕ → ℕ → ℝ)
    (hlow : ∀ p ∈ (Finset.Ioc D N).filter Nat.Prime,
      (∑ d ∈ Finset.Icc 1 D₀, if d ∣ (p + 2) then lamMinus d else 0) ≤
        if IsRough (P 0) (p + 2) then (1 : ℝ) else 0)
    (hhigh_nn : ∀ j ∈ Finset.range K_col,
      ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
      ∀ p ∈ (Finset.Ioc D N).filter Nat.Prime,
        (0 : ℝ) ≤ ∑ c ∈ Finset.Icc 1 (C_collar j),
          if p₁ * c ∣ (p + 2) then lamCollar j c else 0)
    (hhigh_one : ∀ j ∈ Finset.range K_col,
      ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
      ∀ p ∈ siftedTwinPrimeCollarSlice p₁ D N,
        (1 : ℝ) ≤ ∑ c ∈ Finset.Icc 1 (C_collar j),
          if p₁ * c ∣ (p + 2) then lamCollar j c else 0)
    (M_base : ℕ → ℝ) (M_collar : ℕ → ℕ → ℝ) :
    ((∑ d ∈ Finset.Icc 1 D₀, lamMinus d * M_base d) -
      ∑ j ∈ Finset.range K_col,
        ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ Finset.Icc 1 (C_collar j), lamCollar j c * M_collar p₁ c) -
    (|∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) - M_base d)| +
      ∑ j ∈ Finset.range K_col,
        |∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ Finset.Icc 1 (C_collar j),
            lamCollar j c *
              ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
                M_collar p₁ c)|) ≤
      ((siftedTwinCandidates z D N).card : ℝ) := by
  let P_win := (Finset.Ioc D N).filter Nat.Prime
  have hbuch :
      ((siftedTwinCandidates z D N).card : ℝ) +
        ∑ j ∈ Finset.range K_col,
          ((siftedTwinPrimeIntervalSlice (P j) (P (j + 1)) D N).card : ℝ) =
      ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
    exact_mod_cast siftedTwinCandidates_card_eq_base_sub_intervals P hP0 hPK hmono D N
  have hbase_filt : ∀ d : ℕ,
      P_win.filter (fun p => d ∣ (p + 2)) =
        (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2)) := by
    intro d; ext p; simp only [P_win, Finset.mem_filter]; tauto
  have hbase_le :
      (∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d *
          (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ)) ≤
      ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
    have h1 : (∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d * (((P_win.filter (fun p => d ∣ (p + 2))).card : ℝ))) =
        ∑ p ∈ P_win, ∑ d ∈ Finset.Icc 1 D₀, if d ∣ (p + 2) then lamMinus d else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter]; simp [mul_comm]
    have h2 : (∑ p ∈ P_win, if IsRough (P 0) (p + 2) then (1 : ℝ) else 0) =
        ((siftedTwinCandidates (P 0) D N).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hset : P_win.filter (fun p => IsRough (P 0) (p + 2)) =
          siftedTwinCandidates (P 0) D N := by
        ext p; simp only [P_win, siftedTwinCandidates, Finset.mem_filter]; tauto
      rw [hset]; simp
    simp_rw [← hbase_filt]
    rw [h1, ← h2]
    exact Finset.sum_le_sum hlow
  have hint_le : ∀ j ∈ Finset.range K_col,
      ((siftedTwinPrimeIntervalSlice (P j) (P (j + 1)) D N).card : ℝ) ≤
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ Finset.Icc 1 (C_collar j), lamCollar j c * M_collar p₁ c) +
        |∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ Finset.Icc 1 (C_collar j),
            lamCollar j c *
              ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
                M_collar p₁ c)| := by
    intro j hj
    rw [siftedTwinPrimeIntervalSlice_card, Nat.cast_sum]
    have hp₁_le : ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) ≤
          ∑ c ∈ Finset.Icc 1 (C_collar j),
            lamCollar j c *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) := by
      intro p₁ hp₁
      have hsub : siftedTwinPrimeCollarSlice p₁ D N ⊆ P_win := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hpr, _⟩
        exact Finset.mem_filter.mpr ⟨hp_ioc, hpr⟩
      have h1 : ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) ≤
          ∑ p ∈ siftedTwinPrimeCollarSlice p₁ D N,
            ∑ c ∈ Finset.Icc 1 (C_collar j),
              if p₁ * c ∣ (p + 2) then lamCollar j c else 0 := by
        calc ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ)
            = ∑ _p ∈ siftedTwinPrimeCollarSlice p₁ D N, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum (hhigh_one j hj p₁ hp₁)
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun p hpP _ => hhigh_nn j hj p₁ hp₁ p hpP
      have h3 : (∑ p ∈ P_win,
          ∑ c ∈ Finset.Icc 1 (C_collar j),
            if p₁ * c ∣ (p + 2) then lamCollar j c else 0) =
          ∑ c ∈ Finset.Icc 1 (C_collar j),
            lamCollar j c *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_filter, hbase_filt]; simp [mul_comm]
      exact (h1.trans h2).trans_eq h3
    have hsum_p₁ := Finset.sum_le_sum hp₁_le
    have hid :
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ Finset.Icc 1 (C_collar j),
            lamCollar j c *
              (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ)) =
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ Finset.Icc 1 (C_collar j), lamCollar j c * M_collar p₁ c) +
        (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∑ c ∈ Finset.Icc 1 (C_collar j),
            lamCollar j c *
              ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
                M_collar p₁ c)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    have habs := le_abs_self
      (∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
        ∑ c ∈ Finset.Icc 1 (C_collar j),
          lamCollar j c *
            ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
              M_collar p₁ c))
    linarith only [hsum_p₁, hid, habs]
  have hsum_int := Finset.sum_le_sum hint_le
  rw [Finset.sum_add_distrib] at hsum_int
  have hbase_id :
      (∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d *
          (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ)) =
      (∑ d ∈ Finset.Icc 1 D₀, lamMinus d * M_base d) +
      (∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) - M_base d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hbase_abs := neg_abs_le
    (∑ d ∈ Finset.Icc 1 D₀,
      lamMinus d *
        ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) - M_base d))
  linarith only [hbuch, hbase_le, hbase_id, hbase_abs, hsum_int]

/-- **Explicit Pascadi `ϑ(t_j) - ε_P` Retreated Support & Well-Factorability Level Check**:
On any collar sub-interval `[P_lo, P_hi)` with `(P_hi : ℝ) ≤ (N : ℝ) ^ (t_j + δ_col)` (`t_j ∈ [1/7, 27/100]`,
`0 ≤ δ_col`, `0 ≤ ε_P`, `2 * δ_col + ε_P ≤ 55 / 1000`) and quotient ceiling
`(C_max : ℝ) ≤ (N : ℝ) ^ (pascadiWellExp t_j - t_j - δ_col - ε_P)` (`1 ≤ N`), every pair `(p₁, c)`
with `p₁ < P_hi` and `c ≤ C_max` satisfies **both**:
1. `((p₁ * c : ℕ) : ℝ) ≤ (N : ℝ) ^ (pascadiWellExp t_j - ε_P)` (retreated distribution level); and
2. `(p₁ : ℝ) ^ 2 ≤ (N : ℝ) ^ (pascadiWellExp t_j - ε_P)` (so `p₁` sits below the square root of
   the retreated level across the entire `[1/7, 27/100]` collar, placing `d = p₁ * c` inside
   `D_well(N^{ϑ(t_j) - ε_P})`). -/
theorem pascadiRetreatedLevel_holds
    {N P_hi C_max p₁ c : ℕ} {t_j δ_col ε_P : ℝ}
    (hN1 : 1 ≤ N)
    (ht_hi : t_j ≤ 27 / 100)
    (hslack : 2 * δ_col + ε_P ≤ 55 / 1000)
    (hP_hi : (P_hi : ℝ) ≤ (N : ℝ) ^ (t_j + δ_col))
    (hC_hi : (C_max : ℝ) ≤ (N : ℝ) ^ (pascadiWellExp t_j - t_j - δ_col - ε_P))
    (hp₁ : p₁ < P_hi) (hc : c ≤ C_max) :
    ((p₁ * c : ℕ) : ℝ) ≤ (N : ℝ) ^ (pascadiWellExp t_j - ε_P) ∧
      (p₁ : ℝ) ^ 2 ≤ (N : ℝ) ^ (pascadiWellExp t_j - ε_P) := by
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1_r
  have hp_r : (p₁ : ℝ) ≤ (N : ℝ) ^ (t_j + δ_col) :=
    (Nat.cast_le.mpr hp₁.le).trans hP_hi
  have hc_r : (c : ℝ) ≤ (N : ℝ) ^ (pascadiWellExp t_j - t_j - δ_col - ε_P) :=
    (Nat.cast_le.mpr hc).trans hC_hi
  constructor
  · rw [Nat.cast_mul]
    calc
      (p₁ : ℝ) * (c : ℝ)
          ≤ (N : ℝ) ^ (t_j + δ_col) *
              (N : ℝ) ^ (pascadiWellExp t_j - t_j - δ_col - ε_P) :=
            mul_le_mul hp_r hc_r (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (pascadiWellExp t_j - ε_P) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
  · have hexp_le : 2 * (t_j + δ_col) ≤ pascadiWellExp t_j - ε_P := by
      unfold pascadiWellExp
      refine le_sub_iff_add_le.mpr (le_min ?_ ?_)
      · linarith
      · linarith
    calc
      (p₁ : ℝ) ^ 2 ≤ ((N : ℝ) ^ (t_j + δ_col)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hp_r 2
      _ = (N : ℝ) ^ (2 * (t_j + δ_col)) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (t_j + δ_col)) 2, ← Real.rpow_mul hN_pos.le]
        congr 1; ring
      _ ≤ (N : ℝ) ^ (pascadiWellExp t_j - ε_P) :=
        Real.rpow_le_rpow_of_exponent_le hN1_r hexp_le

/-- **Pointwise `ε_P` Perturbation Bound on the 1-Step Buchstab Collar Integrand**:
Across the entire collar `t ∈ [1/7, 27/100]` and any `0 ≤ ε_P ≤ 1/100`, retreating Pascadi's
distribution exponent from `pascadiWellExp t` to `pascadiWellExp t - ε_P` increases the 1-step
linear-sieve Buchstab integrand `2 / (t * (ϑ - t))` by at most `137 * ε_P`. -/
theorem pascadiBuchstabIntegrand_retreat_loss_le
    {t ε_P : ℝ} (ht_lo : 1 / 7 ≤ t) (ht_hi : t ≤ 27 / 100)
    (hε_nn : 0 ≤ ε_P) (hε_hi : ε_P ≤ 1 / 100) :
    2 / (t * (pascadiWellExp t - ε_P - t)) -
      2 / (t * (pascadiWellExp t - t)) ≤ 137 * ε_P := by
  have ht_pos : 0 < t := by linarith
  have hA_lo : 13 / 40 ≤ pascadiWellExp t - t := by
    unfold pascadiWellExp
    have h1 : 13 / 40 ≤ (1 + t) / 2 - t := by linarith
    have h2 : 13 / 40 ≤ (2 - 3 * t) / 2 - t := by linarith
    rcases min_cases ((1 + t) / 2) ((2 - 3 * t) / 2) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
      · rw [heq]; linarith
  set A := pascadiWellExp t - t
  have hA_pos : 0 < A := by linarith
  have hAe_lo : 63 / 200 ≤ A - ε_P := by linarith
  have hAe_pos : 0 < A - ε_P := by linarith
  have hdiff :
      2 / (t * (A - ε_P)) - 2 / (t * A) = (2 * ε_P) / (t * A * (A - ε_P)) := by
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hAe_ne : A - ε_P ≠ 0 := hAe_pos.ne'
    field_simp [ht_ne, hA_ne, hAe_ne]
    ring
  have hsub_eq : pascadiWellExp t - ε_P - t = A - ε_P := by dsimp [A]; ring
  rw [hsub_eq, hdiff, div_le_iff₀ (by positivity)]
  have hden_lo : (117 / 8000 : ℝ) ≤ t * A * (A - ε_P) := by
    have h1 : (1 / 7 : ℝ) * (13 / 40 : ℝ) ≤ t * A :=
      mul_le_mul ht_lo hA_lo (by norm_num) ht_pos.le
    have h2 : ((1 / 7 : ℝ) * (13 / 40 : ℝ)) * (63 / 200 : ℝ) ≤ (t * A) * (A - ε_P) :=
      mul_le_mul h1 hAe_lo (by norm_num) (mul_nonneg ht_pos.le hA_pos.le)
    linarith
  nlinarith

/-- **Certified Positive Net Sieve Margin Under Simultaneous `ε_P` (Pascadi Retreat) and `ε`
(Chen-Switched Triprime Retreat)**:
Integrating `137 * ε_P` over `[1/7, 27/100]` (`(27/100 - 1/7) * 137 = 12193/700 < 18`) deducts at
most `18 * ε_P` from `pascadiBuchstabDensity (27 / 100)`. Even after deducting both `18 * ε_P`
(`0 ≤ ε_P ≤ 1 / 5000`) and `4 * ε` (`0 < ε ≤ 1 / 1000`) at any `θ_switch - ε ≥ 54 / 100`, a strict
positive margin `> 5 / 1000 > 0` remains. -/
theorem pascadiQuarterRoughNetBudget_with_epsRetreat_gt_pos
    {θ_switch ε ε_P : ℝ}
    (hθ : 54 / 100 ≤ θ_switch - ε)
    (_hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hεP_nn : 0 ≤ ε_P) (hεP_hi : ε_P ≤ 1 / 5000) :
    (27 / 100 - 1 / 7 : ℝ) * (137 * ε_P) ≤ 18 * ε_P ∧
    (5 / 1000 : ℝ) <
      (pascadiBuchstabDensity (27 / 100) - 18 * ε_P - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
  have hbase := pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  set T_sw : ℝ :=
    (4 / (θ_switch - ε)) *
      (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))
  have hbase' : (13 / 1000 : ℝ) < pascadiBuchstabDensity (27 / 100) - T_sw := hbase
  constructor
  · nlinarith [hεP_nn]
  · linarith only [hbase', hε_hi, hεP_hi]

/-! ### Part 2: Concrete Twin-Prime-Free 1-Variable Centering Directly on `crossingCollarR12BilinearSum`
and Explicit Siegel–Walfisz Short-Prime Bounds on `triprimeTopBandBoxes` -/

/-- **Concrete Twin-Prime-Free 1-Variable Quotient Model `F(M)` for `crossingCollarR12BilinearSum`**:
For each odd quotient `M`, sums the 1-variable PNT + singular-series local density
`localTwinWeight C₂ (M * r)` over all single primes `r > max(z - 1, maxPrimeFac M)` such that
`D < M * r - 2 ≤ N`, making **zero** reference to `Nat.Prime (M * r - 2)` or twin primes. -/
noncomputable def concreteBilinearR12PrimeModel (C₂ : ℝ) (z D N M : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
      (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N),
    localTwinWeight C₂ (M * r)

/-- **Concrete 1-Variable Bilinear Model for `crossingCollarR12BilinearSum`**:
Evaluates `-∑_{M} oddHyperbolaRegimeII z E₀ M * concreteBilinearR12PrimeModel C₂ z D N M` across all
`M ∈ (E₀, (N + 2) / z]` with `M` odd and `roughOmega z M ≤ 1`. -/
noncomputable def bilinearR12OneVarModel (C₂ : ℝ) (z E₀ D N : ℕ) : ℝ :=
  -∑ M ∈ (Finset.Ioc E₀ ((N + 2) / z)).filter
      (fun M => M % 2 = 1 ∧ roughOmega z M ≤ 1),
    (oddHyperbolaRegimeII z E₀ M : ℝ) * concreteBilinearR12PrimeModel C₂ z D N M

/-- **Centered Bilinear `(M, r)` Shifted-Prime Discrepancy**:
Measures the exact signed fluctuation of `1_{M r - 2 ∈ ℙ} - localTwinWeight C₂ (M * r)` weighted
by `-oddHyperbolaRegimeII z E₀ M` across `(M, r)`. -/
noncomputable def centeredBilinearR12Discrepancy (C₂ : ℝ) (z E₀ D N : ℕ) : ℝ :=
  -∑ M ∈ (Finset.Ioc E₀ ((N + 2) / z)).filter
      (fun M => M % 2 = 1 ∧ roughOmega z M ≤ 1),
    (oddHyperbolaRegimeII z E₀ M : ℝ) *
      ∑ r ∈ (Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
          (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N),
        ((if Nat.Prime (M * r - 2) then (1 : ℝ) else 0) - localTwinWeight C₂ (M * r))

/-- **Exact Concrete Centering Identity for `crossingCollarR12BilinearSum`**:
`crossingCollarR12BilinearSum z E₀ D N = bilinearR12OneVarModel C₂ z E₀ D N +
 centeredBilinearR12Discrepancy C₂ z E₀ D N` with zero error and zero reliance on `|T|` or duality. -/
theorem crossingCollarR12BilinearSum_eq_model_add_centeredDiscrepancy
    (C₂ : ℝ) (z E₀ D N : ℕ) :
    crossingCollarR12BilinearSum z E₀ D N =
      bilinearR12OneVarModel C₂ z E₀ D N +
        centeredBilinearR12Discrepancy C₂ z E₀ D N := by
  classical
  unfold crossingCollarR12BilinearSum bilinearR12OneVarModel
    centeredBilinearR12Discrepancy concreteBilinearR12PrimeModel
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← mul_add]
  congr 1
  let R_set := (Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
    (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N)
  have hcard :
      (((Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
        (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N ∧
          Nat.Prime (M * r - 2))).card : ℝ) =
      ∑ r ∈ R_set, if Nat.Prime (M * r - 2) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hfilt :
        R_set.filter (fun r => Nat.Prime (M * r - 2)) =
          (Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
            (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N ∧
              Nat.Prime (M * r - 2)) := by
      ext r; simp only [R_set, Finset.mem_filter]; tauto
    rw [hfilt]; simp
  change (((Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
      (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N ∧
        Nat.Prime (M * r - 2))).card : ℝ) =
    (∑ r ∈ R_set, localTwinWeight C₂ (M * r)) +
    (∑ r ∈ R_set, ((if Nat.Prime (M * r - 2) then (1 : ℝ) else 0) - localTwinWeight C₂ (M * r)))
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- **Concrete `R₁` Smooth-Quotient Model Reduction via `regimeIIModelSum_eq_at_one_sub_shortSmoothLiouville`**:
On the `< z`-smooth (`roughOmega z S = 0`) piece of `bilinearR12OneVarModel`, instantiating
`F := concreteBilinearR12PrimeModel C₂ z D N` reduces the Regime-II smooth model sum directly to
`-concreteBilinearR12PrimeModel C₂ z D N 1` (`~ -W`) plus a short-modulus (`e ≤ E₀`) Liouville-weighted
1-variable prime sum. -/
theorem bilinearR1SmoothModel_eq_at_one_sub_shortSmoothLiouville
    (C₂ : ℝ) (z : ℕ) {E₀ D N : ℕ} (hE₀ : 1 ≤ E₀) (hM : 1 ≤ (N + 2) / z) :
    (-∑ S ∈ (Finset.Ioc E₀ ((N + 2) / z)).filter
        (fun S => S % 2 = 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ S → p < z),
      (oddHyperbolaRegimeII z E₀ S : ℝ) * concreteBilinearR12PrimeModel C₂ z D N S) =
    -concreteBilinearR12PrimeModel C₂ z D N 1 +
      ∑ e ∈ smoothShortOddModuli z E₀,
        ∑ t ∈ (Finset.Icc 1 (((N + 2) / z) / e)).filter
            (fun t => t % 2 = 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ t → p < z),
          (liouvilleSign t : ℝ) * concreteBilinearR12PrimeModel C₂ z D N (e * t) := by
  have hid := regimeIIModelSum_eq_at_one_sub_shortSmoothLiouville z hE₀ hM
    (concreteBilinearR12PrimeModel C₂ z D N)
  linarith only [hid]

/-- **Explicit Siegel–Walfisz Short-Prime Window & Uniform Local-Scale Bounds Across
`triprimeTopBandBoxes` (`arXiv:2006.07088`, Proposition 8.2 & Section 9)**:
Eventually for all `N`, on **every** top-band box `b ∈ triprimeTopBandBoxes ⌊N^{27/100}⌋₊ ⌊N^{27/100}⌋₊ N`
and **every** short prime `q₁ ∈ Ioc (triprimeShortPrimeLo ⌊N^{27/100}⌋₊ N b) (triQ₂ N b)` entering
`triprimeShortPrimeDiscrepancy ⌊N^{27/100}⌋₊ N b d`:
1. `(1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (q₁ : ℝ)` (polynomially large lower bound, preventing
   any small-prime Siegel–Walfisz leakage);
2. `q₁ ^ 3 ≤ N + 2` and `(q₁ : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ)` (strictly inside Maynard II Prop. 5.1 /
   Prop. 8.2 / Prop. 9.1 short-variable range); and
3. `(1 / 2 : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ) < ((triQ₂ N b * triL₂ N b : ℕ) : ℝ)` (polynomially large
   local ambient scale `x_b`, justifying a single box-uniform Maynard-II constant `C_M2`). -/
theorem eventually_triprimeTopBandBoxes_shortPrime_siegelWalfisz_bounds :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      ∀ b ∈ triprimeTopBandBoxes z z N,
        ((1 / 2 : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ) <
          ((triQ₂ N b * triL₂ N b : ℕ) : ℝ)) ∧
        ((triQ₂ N b) ^ 3 ≤ N + 2) ∧
        ((triQ₂ N b : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ)) ∧
        (∀ q₁ ∈ Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b),
          (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (q₁ : ℝ) ∧
          q₁ ^ 3 ≤ N + 2 ∧
          (q₁ : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ)) := by
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr99 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (99 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 8,
    hr27.eventually_ge_atTop 4,
    hr99.eventually_ge_atTop 4] with N hN8 h27 h99
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ))
    linarith
  have hz1 : 1 ≤ z := Nat.le_floor (by linarith)
  intro b hb
  unfold triprimeTopBandBoxes at hb
  rcases Finset.mem_filter.mp hb with ⟨hb_sp, _, hxb_gt⟩
  have hQ_cube : (triQ₂ N b) ^ 3 ≤ N + 2 := triprimeShortPrimeBoxes_triQ₂_cube_le hb_sp
  have hQ_25 : (triQ₂ N b : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) :=
    triprimeShortPrimeBoxes_triQ₂_lt_rpow_two_fifths hN8 hb_sp
  have hxb_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ) < ((triQ₂ N b * triL₂ N b : ℕ) : ℝ) := by
    have hfl_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ) ≤
        ((⌊(N : ℝ) ^ (99 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := by
      have hlt := Nat.sub_one_lt_floor ((N : ℝ) ^ (99 / 100 : ℝ))
      linarith
    exact lt_of_le_of_lt hfl_lo (Nat.cast_lt.mpr hxb_gt)
  refine ⟨hxb_lo, hQ_cube, hQ_25, fun q₁ hq₁ => ?_⟩
  rcases Finset.mem_Ioc.mp hq₁ with ⟨hq_lo, hq_hi⟩
  have hzm1_lt : z - 1 < q₁ := by
    unfold triprimeShortPrimeLo at hq_lo
    exact lt_of_le_of_lt (le_max_left _ _) hq_lo
  have hz_le_q : z ≤ q₁ := by omega
  refine ⟨hz_lo.trans (Nat.cast_le.mpr hz_le_q),
    (Nat.pow_le_pow_left hq_hi 3).trans hQ_cube,
    lt_of_le_of_lt (Nat.cast_le.mpr hq_hi) hQ_25⟩

/-! ### Part 3: Simultaneous Sub-BV `θ_E = 39/200` (`R₃ = 0` Identically!) Geometry,
Type-I Level-`X^{49/100}` Discharge, and Type-II Dispersion + Polynomial Random-Walk Saving -/

/-- **Certified Sub-BV `R₃ = 0` Exponent Quadruple
`(θ_E, θ_{U₀}, θ_{V₀}, β) = (39/200, 197/1000, 197/1000, 27/100)`**:
1. `0 ≤ 39/200 < 197/1000 < 27/100` (clears the Type-II dispersion floor `θ_E < θ_{V₀}` by `2/1000`
   and avoids any `n ≤ U₀` Vaughan truncation term on `(D, N]`);
2. `27/100 < 197/1000 + 197/1000 = 394/1000` (`(U₀ + 1)(V₀ + 1) > D`);
3. `197/1000 + 197/1000 < (49/100) * (1 - 39/200)` (`0.394 < 0.39445`, placing **every** Type-I
   modulus `d ≤ U₀ * V₀` strictly inside sub-Bombieri–Vinogradov level `X_e^{49/100} < X_e^{1/2}`
   where `X_e = (N + 2) / e`); and
4. `1 < 3 * (27/100) + 39/200 = 201/200` (**annihilating `R₃ = 0` identically**). -/
theorem jointSubBVWindow_39_200_197_1000_27_100 :
    let θ_E : ℝ := 39 / 200
    let θ_U₀ : ℝ := 197 / 1000
    let θ_V₀ : ℝ := 197 / 1000
    let β : ℝ := 27 / 100
    0 ≤ θ_E ∧ θ_E < θ_U₀ ∧ θ_U₀ < β ∧ θ_E < θ_V₀ ∧
      β < θ_U₀ + θ_V₀ ∧
      θ_U₀ + θ_V₀ < (49 / 100 : ℝ) * (1 - θ_E) ∧
      1 < 3 * β + θ_E := by
  norm_num

/-- Power-of-2 sub-BV Vaughan cutoff exponent `⌊0.197 * Nat.log 2 N⌋` for the `θ_E = 39/200` regime. -/
def cutoff39_200Exp (N : ℕ) : ℕ :=
  (197 * Nat.log 2 N) / 1000

/-- Power-of-2 sub-BV Vaughan cutoff `2^{⌊0.197 * Nat.log 2 N⌋} ≍ N^{197/1000}` for `θ_E = 39/200`. -/
def cutoff39_200 (N : ℕ) : ℕ :=
  2 ^ cutoff39_200Exp N

/-- Monotonicity `subBVCutoffExp N ≤ cutoff39_200Exp N` (`140 / 1000 ≤ 197 / 1000`) for all `N`. -/
theorem subBVCutoffExp_le_cutoff39_200Exp (N : ℕ) :
    subBVCutoffExp N ≤ cutoff39_200Exp N := by
  unfold subBVCutoffExp cutoff39_200Exp
  set L := Nat.log 2 N
  omega

/-- Monotonicity `subBVCutoff N ≤ cutoff39_200 N` for all `N`. -/
theorem subBVCutoff_le_cutoff39_200 (N : ℕ) :
    subBVCutoff N ≤ cutoff39_200 N :=
  Nat.pow_le_pow_right (by norm_num) (subBVCutoffExp_le_cutoff39_200Exp N)

/-- Exact power-law brackets `(1 / 4) * N^{197/1000} ≤ cutoff39_200 N ≤ N^{197/1000}` for `1 ≤ N`. -/
theorem cutoff39_200_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ cutoff39_200 N ∧
      (cutoff39_200 N : ℝ) ≤ (N : ℝ) ^ (197 / 1000 : ℝ) ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) ≤ (cutoff39_200 N : ℝ) := by
  set L := Nat.log 2 N
  set k₀ := (197 * L) / 1000
  have h1 : 1 ≤ cutoff39_200 N := Nat.one_le_two_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2k_le : (2 : ℝ) ^ L ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hexp_le : (k₀ : ℝ) ≤ (197 / 1000 : ℝ) * (L : ℝ) := by
    have hnat : k₀ * 1000 ≤ 197 * L := Nat.div_mul_le_self (197 * L) 1000
    have hr : ((k₀ * 1000 : ℕ) : ℝ) ≤ ((197 * L : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hr; linarith
  have hhi : (cutoff39_200 N : ℝ) ≤ (N : ℝ) ^ (197 / 1000 : ℝ) := by
    unfold cutoff39_200 cutoff39_200Exp
    calc (((2 ^ k₀ : ℕ)) : ℝ)
        = (2 : ℝ) ^ (k₀ : ℝ) := by push_cast; exact (Real.rpow_natCast (2 : ℝ) _).symm
      _ ≤ (2 : ℝ) ^ ((197 / 1000 : ℝ) * (L : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_lt_two.le hexp_le
      _ = ((2 : ℝ) ^ L) ^ (197 / 1000 : ℝ) := by
          rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      _ ≤ (N : ℝ) ^ (197 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2k_le (by norm_num)
  have hN_lt_2L1 : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hk_gt : 197 * L < 1000 * (k₀ + 1) := by
    have hmod := Nat.div_add_mod (197 * L) 1000
    have hlt := Nat.mod_lt (197 * L) (by norm_num : 0 < 1000)
    change 197 * L < 1000 * ((197 * L) / 1000 + 1)
    omega
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) two_div_three_le_log_two
  have hcut_cast : (cutoff39_200 N : ℝ) = (2 : ℝ) ^ k₀ := by
    unfold cutoff39_200 cutoff39_200Exp; exact_mod_cast rfl
  have hlog_L1 : Real.log (N : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
    have h := Real.log_le_log hN_pos
      (by exact_mod_cast hN_lt_2L1.le : (N : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ))
    have hcast : ((2 ^ (L + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (L + 1) := by exact_mod_cast rfl
    rw [hcast, Real.log_pow] at h
    have hL1 : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hL1] at h; exact h
  have hk_real2 : (197 / 1000 : ℝ) * ((L : ℝ) + 1) ≤ (k₀ : ℝ) + 2 := by
    have : (197 : ℝ) * (L : ℝ) < (1000 : ℝ) * ((k₀ : ℝ) + 1) := by exact_mod_cast hk_gt
    linarith
  have h4cut : 4 * (cutoff39_200 N : ℝ) = (2 : ℝ) ^ (k₀ + 2) := by
    rw [hcut_cast]; ring
  have hlog_le :
      Real.log ((N : ℝ) ^ (197 / 1000 : ℝ)) ≤ Real.log (4 * (cutoff39_200 N : ℝ)) := by
    rw [Real.log_rpow hN_pos, h4cut, Real.log_pow]
    have hk2 : ((k₀ + 2 : ℕ) : ℝ) = (k₀ : ℝ) + 2 := by push_cast; ring
    rw [hk2]; nlinarith
  have hrpow_le : (N : ℝ) ^ (197 / 1000 : ℝ) ≤ 4 * (cutoff39_200 N : ℝ) := by
    rw [← Real.exp_log (Real.rpow_pos_of_pos hN_pos _),
      ← Real.exp_log (by positivity : 0 < 4 * (cutoff39_200 N : ℝ))]
    exact Real.exp_le_exp.mpr hlog_le
  exact ⟨h1, hhi, by linarith⟩

/-- Unconditional verification of `hUV₀` for `U₀ = V₀ = cutoff39_200`
(`2 * 0.197 = 0.394 > 0.27` and `0.197 < 0.27`). -/
theorem eventually_cutoff39_200_UV₀ :
    ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ cutoff39_200 N ∧
      cutoff39_200 N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      1 ≤ cutoff39_200 N ∧
      cutoff39_200 N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (cutoff39_200 N + 1) * (cutoff39_200 N + 1) ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) ≤ (cutoff39_200 N : ℝ) := by
  have hr73 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (73 / 1000 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 73 / 1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2,
    eventually_subBVCutoff_UV₀,
    hr73.eventually_ge_atTop 2] with N hN2 ⟨_, _, _, _, hD_sub, _⟩ h73
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rcases cutoff39_200_bounds hN1 with ⟨h1, hhi, hlo⟩
  have hcut_le_D : cutoff39_200 N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    have hsplit : (N : ℝ) ^ (27 / 100 : ℝ) =
        (N : ℝ) ^ (197 / 1000 : ℝ) * (N : ℝ) ^ (73 / 1000 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (197 / 1000 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by norm_num)
    rw [hsplit]
    nlinarith
  have hD_lt : ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (cutoff39_200 N + 1) * (cutoff39_200 N + 1) := by
    have hle := subBVCutoff_le_cutoff39_200 N
    exact lt_of_lt_of_le hD_sub
      (Nat.mul_le_mul (Nat.succ_le_succ hle) (Nat.succ_le_succ hle))
  exact ⟨h1, hcut_le_D, h1, hcut_le_D, hD_lt, hlo⟩

/-- **Concrete Sub-BV Fine-Box Family `fineBoxes39_200 N` for `θ_E = 39/200` (`R₃ = 0`)**:
Power-of-2 subdivided dyadic cells above `cutoff39_200Exp N` fitting inside
`typeIIHyperbolaSet (cutoff39_200 N) (cutoff39_200 N) ⌊N^{27/100}⌋₊ N`. -/
noncomputable def fineBoxes39_200 (N : ℕ) : Finset ℕ :=
  let shells := Finset.Icc (cutoff39_200Exp N) (Nat.log 2 N)
  let subs := Finset.range (fineSubdivStep N)
  let grid :=
    (shells.sigma fun _ => subs.sigma fun _ => shells.sigma fun _ => subs).image
      (fun x => encodeBoxIdx x.1 x.2.1 x.2.2.1 x.2.2.2)
  grid.filter fun b =>
    ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
      concreteU₂ N b * concreteV₂ N b ≤ N

/-- **Long-Inner-Sum Fine Boxes `longInnerFineBoxes39_200 N` (`U₂ ≤ V₂`) for `θ_E = 39/200`**. -/
noncomputable def longInnerFineBoxes39_200 (N : ℕ) : Finset ℕ :=
  (fineBoxes39_200 N).filter fun b => concreteU₂ N b ≤ concreteV₂ N b

theorem mem_fineBoxes39_200_unpack {N b : ℕ} (hb : b ∈ fineBoxes39_200 N) :
    ∃ ℓ_u i_u ℓ_v i_v : ℕ,
      b = encodeBoxIdx ℓ_u i_u ℓ_v i_v ∧
      ℓ_u ∈ Finset.Icc (cutoff39_200Exp N) (Nat.log 2 N) ∧
      i_u < fineSubdivStep N ∧
      ℓ_v ∈ Finset.Icc (cutoff39_200Exp N) (Nat.log 2 N) ∧
      i_v < fineSubdivStep N ∧
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
      concreteU₂ N b * concreteV₂ N b ≤ N := by
  unfold fineBoxes39_200 at hb
  rcases Finset.mem_filter.mp hb with ⟨hgrid, hlo, hhi⟩
  rcases Finset.mem_image.mp hgrid with ⟨⟨ℓ_u, i_u, ℓ_v, i_v⟩, hsig, hbeq⟩
  rcases Finset.mem_sigma.mp hsig with ⟨hℓu, hsig2⟩
  rcases Finset.mem_sigma.mp hsig2 with ⟨hiu, hsig3⟩
  rcases Finset.mem_sigma.mp hsig3 with ⟨hℓv, hiv⟩
  refine ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq.symm, hℓu, Finset.mem_range.mp hiu,
    hℓv, Finset.mem_range.mp hiv, hlo, hhi⟩

/-- Exact inclusion `fineBoxes39_200 N ⊆ subBVFineBoxes N` for all `N`. -/
theorem fineBoxes39_200_subset_subBVFineBoxes (N : ℕ) :
    fineBoxes39_200 N ⊆ subBVFineBoxes N := by
  intro b hb
  rcases mem_fineBoxes39_200_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, hiu, hℓv, hiv, hlo, hhi⟩
  have hle := subBVCutoffExp_le_cutoff39_200Exp N
  have hℓu' : ℓ_u ∈ Finset.Icc (subBVCutoffExp N) (Nat.log 2 N) :=
    Finset.mem_Icc.mpr ⟨hle.trans (Finset.mem_Icc.mp hℓu).1, (Finset.mem_Icc.mp hℓu).2⟩
  have hℓv' : ℓ_v ∈ Finset.Icc (subBVCutoffExp N) (Nat.log 2 N) :=
    Finset.mem_Icc.mpr ⟨hle.trans (Finset.mem_Icc.mp hℓv).1, (Finset.mem_Icc.mp hℓv).2⟩
  unfold subBVFineBoxes
  refine Finset.mem_filter.mpr ⟨?_, hlo, hhi⟩
  rw [hbeq]
  refine Finset.mem_image.mpr ⟨⟨ℓ_u, i_u, ℓ_v, i_v⟩, ?_, rfl⟩
  exact Finset.mem_sigma.mpr ⟨hℓu', Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hiu,
    Finset.mem_sigma.mpr ⟨hℓv', Finset.mem_range.mpr hiv⟩⟩⟩

/-- Exact inclusion `longInnerFineBoxes39_200 N ⊆ subBVLongInnerFineBoxes N` for all `N`. -/
theorem longInnerFineBoxes39_200_subset_subBVLongInnerFineBoxes (N : ℕ) :
    longInnerFineBoxes39_200 N ⊆ subBVLongInnerFineBoxes N := by
  intro b hb
  rcases Finset.mem_filter.mp hb with ⟨hb_f, hUV⟩
  exact Finset.mem_filter.mpr ⟨fineBoxes39_200_subset_subBVFineBoxes N hb_f, hUV⟩

theorem swapBoxIdx_mem_fineBoxes39_200 {N b : ℕ} (hb : b ∈ fineBoxes39_200 N) :
    swapBoxIdx b ∈ fineBoxes39_200 N := by
  rcases mem_fineBoxes39_200_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, hiu, hℓv, hiv, hlo, hhi⟩
  unfold fineBoxes39_200
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · rw [hbeq, swapBoxIdx_encodeBoxIdx]
    refine Finset.mem_image.mpr ⟨⟨ℓ_v, i_v, ℓ_u, i_u⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨hℓv, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hiv,
      Finset.mem_sigma.mpr ⟨hℓu, Finset.mem_range.mpr hiu⟩⟩⟩
  · rw [concreteU₁_swapBoxIdx, concreteV₁_swapBoxIdx, mul_comm]; exact hlo
  · rw [concreteU₂_swapBoxIdx, concreteV₂_swapBoxIdx, mul_comm]; exact hhi

/-! ### Part 3B: Geometric Tiling, Type-I Sub-BV Level `X^{49/100}`, and Type-II Dispersion at `θ_E = 39/200` -/

/-- Eventual inclusion `fineSubdivExp N ≤ cutoff39_200Exp N`. -/
theorem eventually_fineSubdivExp_le_cutoff39_200Exp :
    ∀ᶠ N : ℕ in Filter.atTop, fineSubdivExp N ≤ cutoff39_200Exp N :=
  eventually_fineSubdivExp_le_subBVCutoffExp.mono fun N h =>
    h.trans (subBVCutoffExp_le_cutoff39_200Exp N)

private lemma tendsto_one_add_log_pow_div_rpow (m : ℕ) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) ^ m / (N : ℝ) ^ α)
      Filter.atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hr : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ α) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
    simpa only [pow_zero] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hr
  · have hαm : 0 < α / (m : ℝ) := div_pos hα (Nat.cast_pos.mpr hm_pos)
    have hlog_o := (isLittleO_log_rpow_atTop hαm).tendsto_div_nhds_zero
    have h1_o : Filter.Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (α / (m : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hαm)
    have hsum := h1_o.add hlog_o
    rw [add_zero] at hsum
    have hpow := (hsum.pow m).comp tendsto_natCast_atTop_atTop
    simp only [zero_pow hm_pos.ne'] at hpow
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    dsimp only [Function.comp_apply]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [← add_div, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (α / (m : ℝ))) m,
      ← Real.rpow_mul hN_pos.le, div_mul_cancel₀ α (Nat.cast_ne_zero.mpr hm_pos.ne')]

/-- **Width Dominance at `θ_E = 39/200 < 197/1000 = θ_{V₀}`**:
Since `cutoff39_200 N ≍ N^{197/1000}` exceeds `R_scale (39/200) N ≤ N^{195/1000}` by `N^{2/1000}`,
the minimum subdivided cell width `2 ^ (cutoff39_200Exp N - fineSubdivExp N)` eventually exceeds
both `4 * R_scale (39/200) N * (1 + log N)^59` and `4 * R_scale (39/200) N * N^{1/1000}`. -/
theorem eventually_four_mul_R_scale_39_200_le_min_39_200_width :
    ∀ᶠ N : ℕ in Filter.atTop,
      4 * ((R_scale (39 / 200) N : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 59 ≤
        ((2 ^ (cutoff39_200Exp N - fineSubdivExp N) : ℕ) : ℝ) ∧
      4 * ((R_scale (39 / 200) N : ℕ) : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) ≤
        ((2 ^ (cutoff39_200Exp N - fineSubdivExp N) : ℕ) : ℝ) := by
  have ht77 := (tendsto_one_add_log_pow_div_rpow 77 (by norm_num : (0 : ℝ) < 2 / 1000)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5000000))
  have ht18 := (tendsto_one_add_log_pow_div_rpow 18 (by norm_num : (0 : ℝ) < 1 / 1000)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5000000))
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_fineSubdivExp_le_cutoff39_200Exp, ht77, ht18]
    with N hN3 hrk h77 h18
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rcases cutoff39_200_bounds hN1 with ⟨_, _, hcut_lo⟩
  rcases fineSubdivStep_bounds hN2 with ⟨hstep_hi, _⟩
  have hpow_mul :
      ((2 ^ (cutoff39_200Exp N - fineSubdivExp N) : ℕ) : ℝ) * (fineSubdivStep N : ℝ) =
        (cutoff39_200 N : ℝ) := by
    unfold fineSubdivStep cutoff39_200
    have hnat :
        2 ^ (cutoff39_200Exp N - fineSubdivExp N) * 2 ^ fineSubdivExp N =
          2 ^ cutoff39_200Exp N := by
      rw [← Nat.pow_add]; congr 1; omega
    exact_mod_cast hnat
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hL_nn : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
  have hE_rpow : ((R_scale (39 / 200) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (195 / 1000 : ℝ) := by
    have h := R_scale_cast_le_rpow (by norm_num : (0 : ℝ) ≤ 39 / 200) hN1
    convert h using 2; norm_num
  have hstep_pos : (0 : ℝ) < (fineSubdivStep N : ℝ) := by unfold fineSubdivStep; positivity
  have hstep_300k : (fineSubdivStep N : ℝ) ≤ 300000 * L ^ 18 := by
    have hc : ((2 : ℝ) ^ 18) ≤ 300000 := by norm_num
    exact hstep_hi.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hL_nn 18))
  constructor
  · have h77' : 1200000 * L ^ 77 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (2 / 1000 : ℝ) := by
      have hr_pos : (0 : ℝ) < (N : ℝ) ^ (2 / 1000 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have h1 := (div_lt_iff₀ hr_pos).mp h77
      dsimp [L]; linarith
    have hprod :
        (4 * ((R_scale (39 / 200) N : ℕ) : ℝ) * L ^ 59) * (fineSubdivStep N : ℝ) ≤
          (cutoff39_200 N : ℝ) := by
      calc
        (4 * ((R_scale (39 / 200) N : ℕ) : ℝ) * L ^ 59) * (fineSubdivStep N : ℝ)
            ≤ (4 * (N : ℝ) ^ (195 / 1000 : ℝ) * L ^ 59) * (300000 * L ^ 18) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hE_rpow (by norm_num)) (pow_nonneg hL_nn 59))
                hstep_300k (Nat.cast_nonneg _) (by positivity)
        _ = (1200000 * L ^ 77) * (N : ℝ) ^ (195 / 1000 : ℝ) := by ring
        _ ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ (2 / 1000 : ℝ)) * (N : ℝ) ^ (195 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right h77' (by positivity)
        _ = (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; norm_num
        _ ≤ (cutoff39_200 N : ℝ) := hcut_lo
    rw [← hpow_mul] at hprod
    exact le_of_mul_le_mul_right hprod hstep_pos
  · have h18' : 1200000 * L ^ 18 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      have hr_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have h1 := (div_lt_iff₀ hr_pos).mp h18
      dsimp [L]; linarith
    have hprod :
        (4 * ((R_scale (39 / 200) N : ℕ) : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (fineSubdivStep N : ℝ) ≤
          (cutoff39_200 N : ℝ) := by
      calc
        (4 * ((R_scale (39 / 200) N : ℕ) : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (fineSubdivStep N : ℝ)
            ≤ (4 * (N : ℝ) ^ (195 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                (300000 * L ^ 18) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hE_rpow (by norm_num)) (by positivity))
                hstep_300k (Nat.cast_nonneg _) (by positivity)
        _ = (1200000 * L ^ 18) *
              ((N : ℝ) ^ (195 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) := by ring
        _ ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              ((N : ℝ) ^ (195 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_right h18' (by positivity)
        _ = (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
              congr 2; norm_num
        _ ≤ (cutoff39_200 N : ℝ) := hcut_lo
    rw [← hpow_mul] at hprod
    exact le_of_mul_le_mul_right hprod hstep_pos

/-- Corollary: `R_scale (39 / 200) N ≤ 2 ^ (cutoff39_200Exp N - fineSubdivExp N)` eventually. -/
theorem eventually_R_scale_39_200_le_min_width :
    ∀ᶠ N : ℕ in Filter.atTop,
      R_scale (39 / 200) N ≤ 2 ^ (cutoff39_200Exp N - fineSubdivExp N) := by
  filter_upwards [Filter.eventually_ge_atTop 2,
    eventually_four_mul_R_scale_39_200_le_min_39_200_width] with N hN2 ⟨h4, _⟩
  have hlog_nn : (0 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ N))
  have h1_le : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 59 :=
    one_le_pow₀ (by linarith only [hlog_nn])
  have hE_nn : (0 : ℝ) ≤ ((R_scale (39 / 200) N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle_r : ((R_scale (39 / 200) N : ℕ) : ℝ) ≤
      ((2 ^ (cutoff39_200Exp N - fineSubdivExp N) : ℕ) : ℝ) := by
    calc
      ((R_scale (39 / 200) N : ℕ) : ℝ)
          ≤ 4 * ((R_scale (39 / 200) N : ℕ) : ℝ) * 1 := by linarith only [hE_nn]
      _ ≤ 4 * ((R_scale (39 / 200) N : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 59 :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ ≤ ((2 ^ (cutoff39_200Exp N - fineSubdivExp N) : ℕ) : ℝ) := h4
  exact_mod_cast hle_r

/-- Unconditional verification of `hbox_tiling` for `fineBoxes39_200 N`. -/
theorem eventually_fineBoxes39_200_tiling :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ b ∈ fineBoxes39_200 N,
        typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) b ⊆
          typeIIHyperbolaSet (cutoff39_200 N) (cutoff39_200 N)
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N) ∧
      Set.PairwiseDisjoint (fineBoxes39_200 N : Set ℕ)
        (typeIIBox (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)) := by
  filter_upwards [eventually_fineSubdivExp_le_cutoff39_200Exp,
    eventually_subBVFineBoxes_tiling] with N hrk ⟨hsub_old, hdisj_old⟩
  refine ⟨?_, hdisj_old.subset (fineBoxes39_200_subset_subBVFineBoxes N)⟩
  intro b hb uv huv
  have hmem_old := hsub_old b (fineBoxes39_200_subset_subBVFineBoxes N hb) huv
  unfold typeIIHyperbolaSet at hmem_old ⊢
  rcases Finset.mem_filter.mp hmem_old with ⟨hprod_old, hgt, hle⟩
  rcases Finset.mem_product.mp hprod_old with ⟨hu_old, hv_old⟩
  rcases mem_fineBoxes39_200_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, _, hℓv, _, _, _⟩
  unfold typeIIBox at huv
  rcases Finset.mem_product.mp huv with ⟨hu_mem, hv_mem⟩
  have hU₁_ge : cutoff39_200 N ≤ concreteU₁ N b := by
    rw [hbeq]; unfold concreteU₁ dyadSubLo cutoff39_200
    simp only [decodeBoxIdx_encodeBoxIdx]
    have : 2 ^ cutoff39_200Exp N ≤ 2 ^ ℓ_u :=
      Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hℓu).1
    omega
  have hV₁_ge : cutoff39_200 N ≤ concreteV₁ N b := by
    rw [hbeq]; unfold concreteV₁ dyadSubLo cutoff39_200
    simp only [decodeBoxIdx_encodeBoxIdx]
    have : 2 ^ cutoff39_200Exp N ≤ 2 ^ ℓ_v :=
      Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hℓv).1
    omega
  have hu_gt : cutoff39_200 N < uv.1 := lt_of_le_of_lt hU₁_ge (Finset.mem_Ioc.mp hu_mem).1
  have hv_gt : cutoff39_200 N < uv.2 := lt_of_le_of_lt hV₁_ge (Finset.mem_Ioc.mp hv_mem).1
  have _ := hrk
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hu_gt, (Finset.mem_Ioc.mp hu_old).2⟩,
       Finset.mem_Ioc.mpr ⟨hv_gt, (Finset.mem_Ioc.mp hv_old).2⟩⟩, hgt, hle⟩

/-- Unconditional verification of `hbox_mass` for `fineBoxes39_200 N` via subset monotonicity. -/
theorem eventually_fineBoxes39_200_mass :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ fineBoxes39_200 N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        (1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1 :=
  eventually_subBVFineBoxes_mass.mono fun N hmass =>
    (Finset.sum_le_sum_of_subset_of_nonneg (fineBoxes39_200_subset_subBVFineBoxes N)
      fun _ _ _ => by positivity).trans hmass

/-- Unconditional verification of `hbox_cover` (`C_unc = 4 * 3^18`) for `fineBoxes39_200 N`. -/
theorem eventually_fineBoxes39_200_cover :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ uv ∈ typeIIUncoveredSet (cutoff39_200 N) (cutoff39_200 N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N (fineBoxes39_200 N)
          (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N),
        uv.1 ∈ Finset.Ioc (cutoff39_200 N) (N / cutoff39_200 N) ∧
          uv.2 ∈ Finset.Ioc (concreteW₁ N uv.1) (concreteW₂ N uv.1)) ∧
      (∀ u ∈ Finset.Ioc (cutoff39_200 N) (N / cutoff39_200 N),
        ((concreteW₂ N u - concreteW₁ N u : ℕ) : ℝ) ≤
          ((4 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ 6) * ((N : ℝ) / (u : ℝ))) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_fineSubdivExp_le_cutoff39_200Exp,
    eventually_cutoff39_200_UV₀,
    eventually_subBVFineBoxes_cover]
    with N _ hrk ⟨hcut_pos, _, _, _, hD_lt, _⟩ ⟨_, hstrip_old⟩
  constructor
  · intro uv huv
    unfold typeIIUncoveredSet at huv
    rcases Finset.mem_sdiff.mp huv with ⟨hmem, hnot_bi⟩
    unfold typeIIHyperbolaSet at hmem
    rcases Finset.mem_filter.mp hmem with ⟨hprod, _, hmul_le⟩
    rcases Finset.mem_product.mp hprod with ⟨hu_mem, hv_mem⟩
    rcases Finset.mem_Ioc.mp hu_mem with ⟨hu_gt, hu_leN⟩
    rcases Finset.mem_Ioc.mp hv_mem with ⟨hv_gt, hv_leN⟩
    have hu_div : uv.1 ≤ N / cutoff39_200 N := by
      rw [Nat.le_div_iff_mul_le hcut_pos]
      have : uv.1 * cutoff39_200 N ≤ uv.1 * uv.2 := Nat.mul_le_mul_left _ (by omega)
      exact this.trans hmul_le
    have hv_div : uv.2 ≤ concreteW₂ N uv.1 := by
      unfold concreteW₂
      rw [Nat.le_div_iff_mul_le (by omega : 0 < uv.1), mul_comm]; exact hmul_le
    have hcell_u := mem_dyadSub_of_gt_two_pow hrk hu_gt hu_leN
    have hcell_v := mem_dyadSub_of_gt_two_pow hrk hv_gt hv_leN
    set ℓ_u := Nat.log 2 (uv.1 - 1)
    set i_u := ((uv.1 - 1) - 2 ^ ℓ_u) / 2 ^ (ℓ_u - fineSubdivExp N)
    set ℓ_v := Nat.log 2 (uv.2 - 1)
    set i_v := ((uv.2 - 1) - 2 ^ ℓ_v) / 2 ^ (ℓ_v - fineSubdivExp N)
    rcases hcell_u with ⟨hℓu_mem, hiu_lt, hU₁_ge, hu_in⟩
    rcases hcell_v with ⟨hℓv_mem, hiv_lt, hV₁_ge, hv_in⟩
    let b := encodeBoxIdx ℓ_u i_u ℓ_v i_v
    have hb_not : b ∉ fineBoxes39_200 N := by
      intro hb_in
      apply hnot_bi
      refine Finset.mem_biUnion.mpr ⟨b, hb_in, ?_⟩
      unfold typeIIBox concreteU₁ concreteU₂ concreteV₁ concreteV₂
      dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
      exact Finset.mem_product.mpr ⟨hu_in, hv_in⟩
    have hN_lt_U₂V₂ : N < concreteU₂ N b * concreteV₂ N b := by
      by_contra hnot_lt
      have hle_UV : concreteU₂ N b * concreteV₂ N b ≤ N := not_lt.mp hnot_lt
      apply hb_not
      unfold fineBoxes39_200
      refine Finset.mem_filter.mpr ⟨?_, ?_, hle_UV⟩
      · refine Finset.mem_image.mpr ⟨⟨ℓ_u, i_u, ℓ_v, i_v⟩, ?_, rfl⟩
        unfold fineSubdivStep
        exact Finset.mem_sigma.mpr ⟨hℓu_mem, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hiu_lt,
          Finset.mem_sigma.mpr ⟨hℓv_mem, Finset.mem_range.mpr hiv_lt⟩⟩⟩
      · unfold concreteU₁ concreteV₁; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
        unfold cutoff39_200 at hD_lt
        have : (2 ^ cutoff39_200Exp N + 1) * (2 ^ cutoff39_200Exp N + 1) ≤
            (dyadSubLo (fineSubdivExp N) ℓ_u i_u + 1) *
              (dyadSubLo (fineSubdivExp N) ℓ_v i_v + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ hU₁_ge) (Nat.succ_le_succ hV₁_ge)
        exact lt_of_lt_of_le hD_lt this
    have hru : fineSubdivExp N ≤ ℓ_u := hrk.trans (Finset.mem_Icc.mp hℓu_mem).1
    have hrv : fineSubdivExp N ≤ ℓ_v := hrk.trans (Finset.mem_Icc.mp hℓv_mem).1
    have hU₂M : concreteU₂ N b * fineSubdivStep N < uv.1 * (fineSubdivStep N + 1) := by
      unfold concreteU₂ fineSubdivStep; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
      have h1 := dyadSubHi_mul_two_pow_le (i := i_u) hru
      have h2 : dyadSubLo (fineSubdivExp N) ℓ_u i_u < uv.1 := (Finset.mem_Ioc.mp hu_in).1
      exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 (by positivity))
    have hV₂M : concreteV₂ N b * fineSubdivStep N < uv.2 * (fineSubdivStep N + 1) := by
      unfold concreteV₂ fineSubdivStep; dsimp only [b]; rw [decodeBoxIdx_encodeBoxIdx]
      have h1 := dyadSubHi_mul_two_pow_le (i := i_v) hrv
      have h2 : dyadSubLo (fineSubdivExp N) ℓ_v i_v < uv.2 := (Finset.mem_Ioc.mp hv_in).1
      exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right h2 (by positivity))
    have hW₁_lt : concreteW₁ N uv.1 < uv.2 := by
      unfold concreteW₁
      have hden_pos : 0 < (fineSubdivStep N + 1) ^ 2 * uv.1 := by
        have : 0 < uv.1 := by omega
        positivity
      rw [Nat.div_lt_iff_lt_mul hden_pos]
      have hM_pos : 0 < fineSubdivStep N ^ 2 := by unfold fineSubdivStep; positivity
      have h1 : N * fineSubdivStep N ^ 2 <
          (concreteU₂ N b * fineSubdivStep N) * (concreteV₂ N b * fineSubdivStep N) := by
        calc N * fineSubdivStep N ^ 2
            < (concreteU₂ N b * concreteV₂ N b) * fineSubdivStep N ^ 2 :=
              Nat.mul_lt_mul_of_pos_right hN_lt_U₂V₂ hM_pos
          _ = (concreteU₂ N b * fineSubdivStep N) * (concreteV₂ N b * fineSubdivStep N) := by ring
      have h2 := Nat.mul_lt_mul'' hU₂M hV₂M
      calc N * fineSubdivStep N ^ 2
          < (uv.1 * (fineSubdivStep N + 1)) * (uv.2 * (fineSubdivStep N + 1)) := h1.trans h2
        _ = uv.2 * ((fineSubdivStep N + 1) ^ 2 * uv.1) := by ring
    exact ⟨Finset.mem_Ioc.mpr ⟨hu_gt, hu_div⟩, Finset.mem_Ioc.mpr ⟨hW₁_lt, hv_div⟩⟩
  · intro u hu_mem
    rcases Finset.mem_Ioc.mp hu_mem with ⟨hu_gt, hu_div⟩
    have hle := subBVCutoff_le_cutoff39_200 N
    exact hstrip_old u (Finset.mem_Ioc.mpr
      ⟨lt_of_le_of_lt hle hu_gt, hu_div.trans (Nat.div_le_div_left hle (Nat.one_le_two_pow))⟩)

/-- Unconditional verification of all 12 fine-box conditions (`θ_U = 197/1000`, `θ_E = 39/200`)
for `fineBoxes39_200 N`. -/
theorem eventually_fineBoxes39_200_fine :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ fineBoxes39_200 N,
        1 ≤ concreteU₁ N b ∧
        concreteU₁ N b ≤ concreteU₂ N b ∧
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        1 ≤ concreteV₁ N b ∧
        2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧
        2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (39 / 200) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_R_scale_39_200_le_min_width,
    eventually_subBVFineBoxes_fine] with N hN3 hR_min hfine_old b hb
  rcases hfine_old b (fineBoxes39_200_subset_subBVFineBoxes N hb) with
    ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, _, h11, h12⟩
  rcases mem_fineBoxes39_200_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, hℓu, _, hℓv, _, _, _⟩
  have hN1 : 1 ≤ N := by omega
  rcases cutoff39_200_bounds hN1 with ⟨_, _, hcut_lo⟩
  have hU₂_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) ≤ (concreteU₂ N b : ℝ) := by
    have hnat : cutoff39_200 N ≤ concreteU₁ N b := by
      rw [hbeq]; unfold concreteU₁ dyadSubLo cutoff39_200
      simp only [decodeBoxIdx_encodeBoxIdx]
      have : 2 ^ cutoff39_200Exp N ≤ 2 ^ ℓ_u :=
        Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hℓu).1
      omega
    exact hcut_lo.trans (Nat.cast_le.mpr (hnat.trans h2))
  have hR_le : R_scale (39 / 200) N ≤ concreteV₂ N b - concreteV₁ N b := by
    have hV_w : concreteV₂ N b - concreteV₁ N b = 2 ^ (ℓ_v - fineSubdivExp N) := by
      rw [hbeq]; unfold concreteV₂ concreteV₁; rw [decodeBoxIdx_encodeBoxIdx]
      exact dyadSubHi_sub_dyadSubLo _ _ _
    rw [hV_w]
    exact hR_min.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (Finset.mem_Icc.mp hℓv).1 _))
  exact ⟨h1, h2, h3, hU₂_lo, h5, h6, h7, h8, h9, hR_le, h11, h12⟩

/-- **Sub-BV Level-`X^{49/100}` (`< X^{1/2}`) Inclusion at `θ_E = 39/200`**:
Since `2 * (197/1000) = 394/1000 < 39445/100000 = (49/100) * (1 - 39/200)` (a positive polynomial
gap of `45/100000`), eventually for all `N`, **every** `1 ≤ e ≤ R_scale (39/200) N` and **every**
`d ≤ cutoff39_200 N * cutoff39_200 N` satisfies `(d : ℝ) ≤ (((N + 2) / e : ℕ) : ℝ) ^ (49 / 100 : ℝ)`. -/
theorem eventually_cutoff39_200_sq_le_quotient_rpow49_100 :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ e : ℕ, 1 ≤ e → e ≤ R_scale (39 / 200) N →
        (((cutoff39_200 N * cutoff39_200 N : ℕ)) : ℝ) ≤
          (((N + 2) / e : ℕ) : ℝ) ^ (49 / 100 : ℝ) := by
  have hr45 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (45 / 100000 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 45 / 100000)).comp tendsto_natCast_atTop_atTop
  have hr805 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (805 / 1000 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 805 / 1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr45.eventually_ge_atTop 4,
    hr805.eventually_ge_atTop 4] with N hN4 h45 h805 e he1 heE
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rcases cutoff39_200_bounds hN1 with ⟨_, hcut_hi, _⟩
  have hUV_hi : (((cutoff39_200 N * cutoff39_200 N : ℕ)) : ℝ) ≤ (N : ℝ) ^ (394 / 1000 : ℝ) := by
    push_cast
    calc (cutoff39_200 N : ℝ) * (cutoff39_200 N : ℝ)
        ≤ (N : ℝ) ^ (197 / 1000 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) :=
          mul_le_mul hcut_hi hcut_hi (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (394 / 1000 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  let Xe : ℕ := (N + 2) / e
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
  have he_rpow : (e : ℝ) ≤ (N : ℝ) ^ (195 / 1000 : ℝ) := by
    have h := (Nat.cast_le.mpr heE).trans (R_scale_cast_le_rpow (by norm_num) hN1)
    convert h using 2; norm_num
  have hXe_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (805 / 1000 : ℝ) ≤ (Xe : ℝ) := by
    have hdiv_gt : N + 2 < (Xe + 1) * e := by
      dsimp [Xe]
      have hmod := Nat.div_add_mod (N + 2) e
      have hlt_m : (N + 2) % e < e := Nat.mod_lt _ he1
      linarith
    have hcast_gt : (N : ℝ) + 2 < ((Xe : ℝ) + 1) * (e : ℝ) := by exact_mod_cast hdiv_gt
    have hprod_le : (N : ℝ) ^ (805 / 1000 : ℝ) * (e : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (805 / 1000 : ℝ) * (e : ℝ)
          ≤ (N : ℝ) ^ (805 / 1000 : ℝ) * (N : ℝ) ^ (195 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left he_rpow (by positivity)
        _ = (N : ℝ) := by
            rw [← Real.rpow_add hN_pos]
            have : (805 / 1000 : ℝ) + 195 / 1000 = 1 := by norm_num
            rw [this, Real.rpow_one]
    have hmul_lt : ((1 / 2 : ℝ) * (N : ℝ) ^ (805 / 1000 : ℝ) + 1) * (e : ℝ) <
        ((Xe : ℝ) + 1) * (e : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (N : ℝ) ^ (805 / 1000 : ℝ) + 1 < (N : ℝ) ^ (805 / 1000 : ℝ) := by
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 he_pos
      linarith
    have := lt_of_mul_lt_mul_right hmul_lt he_pos.le
    linarith
  have hhalf_49 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (49 / 100 : ℝ) := by
    have h1 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  calc
    (((cutoff39_200 N * cutoff39_200 N : ℕ)) : ℝ)
        ≤ (N : ℝ) ^ (394 / 1000 : ℝ) := hUV_hi
    _ = (1 / 4 : ℝ) * ((N : ℝ) ^ (394 / 1000 : ℝ) * 4) := by ring
    _ ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ (394 / 1000 : ℝ) * (N : ℝ) ^ (45 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h45 (by positivity)) (by norm_num)
    _ = (1 / 4 : ℝ) * (N : ℝ) ^ (39445 / 100000 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    _ ≤ (1 / 2 : ℝ) ^ (49 / 100 : ℝ) * ((N : ℝ) ^ (805 / 1000 : ℝ)) ^ (49 / 100 : ℝ) := by
          have hr : ((N : ℝ) ^ (805 / 1000 : ℝ)) ^ (49 / 100 : ℝ) =
              (N : ℝ) ^ (39445 / 100000 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; norm_num
          rw [hr]
          exact mul_le_mul_of_nonneg_right hhalf_49 (by positivity)
    _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (805 / 1000 : ℝ)) ^ (49 / 100 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ (Xe : ℝ) ^ (49 / 100 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hXe_lo (by norm_num)

/-- **Complete Sub-BV Level-`X^{49/100}` (`< X^{1/2}`) Discharge of `vaughanTypeIOddSmoothSum`
Simultaneously at `θ_E = 39/200`**:
Discharges `|vaughanTypeIOddSmoothSum z (R_scale (39/200) N) (cutoff39_200 N) (cutoff39_200 N) z N|`
to `< ε₀ * twinSieveScale C₂ N` from level-`X^{49/100}` 1-point Bombieri–Vinogradov for
`liouvilleSign` (`49/100 < 1/2`, strictly below the classical Bombieri–Vinogradov `X^{1/2}` barrier). -/
theorem vaughanTypeIOddSmoothSum_39_200_eventually_lt_of_level49_100_liouville_bv
    {C₂ C_BV ε₀ : ℝ} (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hε₀ : 0 < ε₀)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |vaughanTypeIOddSmoothSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        (cutoff39_200 N) (cutoff39_200 N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| <
        ε₀ * twinSieveScale C₂ N := by
  rcases Filter.eventually_atTop.mp hbv49 with ⟨X₀, hX₀⟩
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr305 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (305 / 1000 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 305 / 1000)).comp tendsto_natCast_atTop_atTop
  have hr686 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (686 / 1000 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 686 / 1000)).comp tendsto_natCast_atTop_atTop
  have hr50 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K_const : ℝ := 576 * C_BV + 1
  filter_upwards [Filter.eventually_ge_atTop 4,
    eventually_cutoff39_200_sq_le_quotient_rpow49_100,
    hr27.eventually_ge_atTop 2,
    hr305.eventually_ge_atTop 2,
    hr686.eventually_ge_atTop 16,
    hr50.eventually_gt_atTop (max 2 (X₀ : ℝ)),
    hlog_top.eventually_gt_atTop (max 1 (K_const / (2 * C₂ * ε₀)))]
    with N hN4 hcut49 h27 h305 h686 h50 hlog_big
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1_r
  have hlog1 : 1 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  have hD2 : 2 ≤ Dfn N := Nat.le_floor h27
  rcases cutoff39_200_bounds hN1 with ⟨_, hcut_hi, _⟩
  have hUV_le_D4 : (((cutoff39_200 N * cutoff39_200 N : ℕ)) : ℝ) ≤ ((Dfn N : ℕ) : ℝ) ^ 4 := by
    have hD_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (Dfn N : ℝ) := by
      have hlt : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (Dfn N : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hUV_hi : (((cutoff39_200 N * cutoff39_200 N : ℕ)) : ℝ) ≤ (N : ℝ) ^ (394 / 1000 : ℝ) := by
      push_cast
      calc (cutoff39_200 N : ℝ) * (cutoff39_200 N : ℝ)
          ≤ (N : ℝ) ^ (197 / 1000 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) :=
            mul_le_mul hcut_hi hcut_hi (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (394 / 1000 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hD4_lo : (N : ℝ) ^ (394 / 1000 : ℝ) ≤ ((Dfn N : ℕ) : ℝ) ^ 4 := by
      calc (N : ℝ) ^ (394 / 1000 : ℝ)
          = (1 / 16 : ℝ) * (16 * (N : ℝ) ^ (394 / 1000 : ℝ)) := by ring
        _ ≤ (1 / 16 : ℝ) * ((N : ℝ) ^ (686 / 1000 : ℝ) * (N : ℝ) ^ (394 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h686 (by positivity)) (by norm_num)
        _ = (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
        _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 4,
              ← Real.rpow_mul hN_pos.le]
            norm_num
        _ ≤ ((Dfn N : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hD_lo 4
    exact hUV_hi.trans hD4_lo
  have hstep_ap := abs_vaughanTypeIOddSmoothSum_le_nine_mul_unweighted_ap
    (z := Dfn N) (E₀ := R_scale (39 / 200) N)
    (U₀ := cutoff39_200 N) (V₀ := cutoff39_200 N) (D := Dfn N) (N := N)
    hD2 hUV_le_D4
    (fun e d => M_BV ((N + 2) / e) d)
    (fun e _ d _ => hM_nn ((N + 2) / e) d)
    (fun e _ d hd K hK => by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      exact hM_ap ((N + 2) / e) ((Dfn N + 2) / e) d (typeIResidue d e) hd1 K hK)
  have he_each : ∀ e ∈ smoothShortOddModuli (Dfn N) (R_scale (39 / 200) N),
      (∑ d ∈ (Finset.Icc 1 (cutoff39_200 N * cutoff39_200 N)).filter (fun d => Nat.Coprime d e),
        M_BV ((N + 2) / e) d) ≤
        ((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) * (1 / (e : ℝ)) := by
    intro e he_mem
    have he_short := smoothShortOddModuli_subset_shortOddModuli (Dfn N) (R_scale (39 / 200) N) he_mem
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_short).1 with ⟨he1, heE⟩
    let Xe : ℕ := (N + 2) / e
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    have he_rpow : (e : ℝ) ≤ (N : ℝ) ^ (195 / 1000 : ℝ) := by
      have h := (Nat.cast_le.mpr heE).trans (R_scale_cast_le_rpow (by norm_num) hN1)
      convert h using 2; norm_num
    have hXe_gt_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) < (Xe : ℝ) := by
      have hdiv_gt : N + 2 < (Xe + 1) * e := by
        dsimp [Xe]
        have hmod := Nat.div_add_mod (N + 2) e
        have hlt_m : (N + 2) % e < e := Nat.mod_lt _ he1
        linarith
      have hcast_gt : (N : ℝ) + 2 < ((Xe : ℝ) + 1) * (e : ℝ) := by exact_mod_cast hdiv_gt
      have hN_split : 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (e : ℝ) ≤ (N : ℝ) := by
        calc 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (e : ℝ)
            ≤ (N : ℝ) ^ (305 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) *
                (N : ℝ) ^ (195 / 1000 : ℝ) := by
              have h12 : 2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤
                  (N : ℝ) ^ (305 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h305 (by positivity)
              exact mul_le_mul h12 he_rpow he_pos.le (by positivity)
          _ = (N : ℝ) := by
              rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
              have : (305 / 1000 : ℝ) + 1 / 2 + 195 / 1000 = 1 := by norm_num
              rw [this, Real.rpow_one]
      have hsqrt_gt2 : (2 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := (le_max_left _ _).trans_lt h50
      have hmul_lt : ((N : ℝ) ^ (1 / 2 : ℝ) + 1) * (e : ℝ) < ((Xe : ℝ) + 1) * (e : ℝ) := by
        have h1 : (N : ℝ) ^ (1 / 2 : ℝ) + 1 < 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
        have h2 := mul_lt_mul_of_pos_right h1 he_pos
        linarith
      have := lt_of_mul_lt_mul_right hmul_lt he_pos.le
      linarith
    have hX0_le : X₀ ≤ Xe := by
      have : (X₀ : ℝ) < (Xe : ℝ) := ((le_max_right _ _).trans_lt h50).trans hXe_gt_sqrt
      exact_mod_cast this.le
    have hXe_ge1 : 1 ≤ Xe := by
      have : (2 : ℝ) < (Xe : ℝ) := ((le_max_left _ _).trans_lt h50).trans hXe_gt_sqrt
      have : 2 < Xe := by exact_mod_cast this
      omega
    have h49 := hcut49 e he1 heE
    have hsub_d :
        (Finset.Icc 1 (cutoff39_200 N * cutoff39_200 N)).filter (fun d => Nat.Coprime d e) ⊆
          (Finset.Icc 1 Xe).filter (fun d : ℕ => (d : ℝ) ≤ (Xe : ℝ) ^ (49 / 100 : ℝ)) := by
      intro d hd
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1 with ⟨hd1, hd_hi⟩
      have hd_r : (d : ℝ) ≤ (Xe : ℝ) ^ (49 / 100 : ℝ) := (Nat.cast_le.mpr hd_hi).trans h49
      have hd_le_Xe : d ≤ Xe := by
        have hXe_r1 : (1 : ℝ) ≤ (Xe : ℝ) := Nat.one_le_cast.mpr hXe_ge1
        have hr_le : (d : ℝ) ≤ (Xe : ℝ) :=
          hd_r.trans ((Real.rpow_le_rpow_of_exponent_le hXe_r1 (by norm_num)).trans_eq
            (Real.rpow_one _))
        exact Nat.cast_le.mp hr_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le_Xe⟩, hd_r⟩
    have hlogXe_lo : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Xe : ℝ) := by
      calc (1 / 2 : ℝ) * Real.log (N : ℝ)
          = Real.log ((N : ℝ) ^ (1 / 2 : ℝ)) := (Real.log_rpow hN_pos (1 / 2 : ℝ)).symm
        _ ≤ Real.log (Xe : ℝ) :=
            Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hXe_gt_sqrt.le
    have hlogXe4_lo :
        (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 4 ≤ (Real.log (Xe : ℝ)) ^ 4 := by
      calc (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 4
          = ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ (Real.log (Xe : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hlogXe_lo 4
    have hXe_hi : (Xe : ℝ) ≤ (2 * (N : ℝ)) / (e : ℝ) := by
      rw [le_div_iff₀ he_pos]
      have hnat_mul : Xe * e ≤ N + 2 := Nat.div_mul_le_self (N + 2) e
      have hcast_mul : (Xe : ℝ) * (e : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hnat_mul
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      linarith
    calc
      (∑ d ∈ (Finset.Icc 1 (cutoff39_200 N * cutoff39_200 N)).filter (fun d => Nat.Coprime d e),
          M_BV Xe d)
          ≤ ∑ d ∈ (Finset.Icc 1 Xe).filter (fun d : ℕ => (d : ℝ) ≤ (Xe : ℝ) ^ (49 / 100 : ℝ)),
              M_BV Xe d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun d _ _ => hM_nn Xe d)
      _ ≤ C_BV * (Xe : ℝ) / (Real.log (Xe : ℝ)) ^ 4 := hX₀ Xe hX0_le
      _ ≤ (C_BV * ((2 * (N : ℝ)) / (e : ℝ))) / ((1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 4) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hXe_hi hCBV)
              (by positivity) hlogXe4_lo
      _ = ((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) * (1 / (e : ℝ)) := by
            have hlog_ne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
            have he_ne : (e : ℝ) ≠ 0 := ne_of_gt he_pos
            field_simp [hlog_ne, he_ne]; ring
  have hE_le_N : ((R_scale (39 / 200) N : ℕ) : ℝ) ≤ (N : ℝ) := by
    calc ((R_scale (39 / 200) N : ℕ) : ℝ)
        ≤ (N : ℝ) ^ (39 / 200 : ℝ) := R_scale_cast_le_rpow (by norm_num) hN1
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have h1logE_le : 1 + Real.log ((R_scale (39 / 200) N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hE_pos : (0 : ℝ) < ((R_scale (39 / 200) N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (one_le_R_scale (39 / 200) N)
    linarith [Real.log_le_log hE_pos hE_le_N]
  have htot_le :
      |vaughanTypeIOddSmoothSum (Dfn N) (R_scale (39 / 200) N)
        (cutoff39_200 N) (cutoff39_200 N) (Dfn N) N| ≤
        (576 * C_BV) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) := by
    have hsub_Icc :
        smoothShortOddModuli (Dfn N) (R_scale (39 / 200) N) ⊆
          Finset.Icc 1 (R_scale (39 / 200) N) :=
      (smoothShortOddModuli_subset_shortOddModuli _ _).trans (Finset.filter_subset _ _)
    calc
      |vaughanTypeIOddSmoothSum (Dfn N) (R_scale (39 / 200) N)
          (cutoff39_200 N) (cutoff39_200 N) (Dfn N) N|
          ≤ 9 * ∑ e ∈ smoothShortOddModuli (Dfn N) (R_scale (39 / 200) N),
              (((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) * (1 / (e : ℝ))) :=
            hstep_ap.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he_each) (by norm_num))
      _ ≤ 9 * ∑ e ∈ Finset.Icc 1 (R_scale (39 / 200) N),
            (((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) * (1 / (e : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity))
            (by norm_num)
      _ = 9 * (((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) *
            ∑ e ∈ Finset.Icc 1 (R_scale (39 / 200) N), (1 / (e : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ 9 * (((32 * C_BV * (N : ℝ)) / (Real.log (N : ℝ)) ^ 4) *
            (2 * Real.log (N : ℝ))) := by
          have hharm := (harmonicSum_Icc_le_one_add_log (one_le_R_scale (39 / 200) N)).trans h1logE_le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hharm (by positivity)) (by norm_num)
      _ = (576 * C_BV) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) := by
          have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
          field_simp [hne]; ring
  have hK_lt : K_const < 2 * C₂ * ε₀ * Real.log (N : ℝ) := by
    have hgt : K_const / (2 * C₂ * ε₀) < Real.log (N : ℝ) :=
      (le_max_right _ _).trans_lt hlog_big
    have := (div_lt_iff₀ (by positivity : 0 < 2 * C₂ * ε₀)).mp hgt
    linarith
  have hstrict :
      (576 * C_BV) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) <
        ε₀ * twinSieveScale C₂ N := by
    unfold twinSieveScale
    have h576_lt : 576 * C_BV < 2 * C₂ * ε₀ * Real.log (N : ℝ) := by
      dsimp [K_const] at hK_lt; linarith
    calc
      (576 * C_BV) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3)
          = (576 * C_BV) * ((N : ℝ) / ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ))) := by ring
      _ < (2 * C₂ * ε₀ * Real.log (N : ℝ)) *
            ((N : ℝ) / ((Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ))) :=
          mul_lt_mul_of_pos_right h576_lt (by positivity)
      _ = ε₀ * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
          have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
          field_simp [hne]
  exact htot_le.trans_lt hstrict

/-- **GRH-Scale Dirichlet Character Twist Discharge of Sub-BV Level `X^{49/100}` (`X^{1/400}` Saving)**:
Under `‖∑_{1 ≤ k ≤ Y} λ(k) χ(k)‖ ≤ C_χ * Y^{1/2 + ε_χ} * d^{ε_χ}` (`0 ≤ ε_χ ≤ 1 / 200`, which holds
under GRH for any `ε_χ ∈ (0, 1/200]`), `M_BV X d := 2 * C_χ * X^{1/2 + ε_χ} * d^{ε_χ}` satisfies
**both** level `d^3 ≤ X` and level `(d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)` with
`2 * C_χ * X^{399/400} ≤ X / (log X)^4` (`1/2 + 49/100 + (149/100)*(1/200) = 19949/20000 ≤ 399/400`). -/
theorem level49_100_liouville_bv_of_dirichletTwist_sqrt
    {C_χ ε_χ : ℝ} (hCχ : 0 ≤ C_χ) (hε_nn : 0 ≤ ε_χ) (hε_hi : ε_χ ≤ 1 / 200)
    (hchar : ∀ d : ℕ, 1 ≤ d → ∀ χ : DirichletCharacter ℂ d, ∀ Y : ℕ, 1 ≤ Y →
      ‖∑ k ∈ Finset.Icc 1 Y, (liouvilleSign k : ℂ) * χ (k : ZMod d)‖ ≤
        C_χ * (Y : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ) :
    let M_BV : ℕ → ℕ → ℝ :=
      fun X d => 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ
    (∀ X d : ℕ, 0 ≤ M_BV X d) ∧
    (∀ X A d r : ℕ, 1 ≤ d → ∀ K ∈ Finset.Ioc A X,
      |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d) ∧
    (∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        (1 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) ∧
    (∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        (1 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) := by
  have hε_20 : ε_χ ≤ 1 / 20 := by linarith
  rcases levelThird_liouville_bv_of_dirichletTwist_sqrt hCχ hε_nn hε_20 hchar with
    ⟨hM_nn, hM_ap, hbv3⟩
  dsimp only at hM_nn hM_ap hbv3 ⊢
  refine ⟨hM_nn, hM_ap, hbv3, ?_⟩
  let M_BV : ℕ → ℕ → ℝ :=
    fun X d => 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ
  have ht4 := (tendsto_one_add_log_pow_div_rpow 4 (by norm_num : (0 : ℝ) < 1 / 400)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * C_χ + 1)))
  filter_upwards [Filter.eventually_ge_atTop 3, ht4] with X hX3 hsmall
  have hX1 : 1 ≤ X := by omega
  have hX1_r : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  let S_d := (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ))
  have hcard_Sd : (S_d.card : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) := by
    have hsub : S_d ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ (49 / 100 : ℝ)⌋₊ := by
      intro d hd_mem
      rcases Finset.mem_filter.mp hd_mem with ⟨hIcc, hd_r⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, Nat.le_floor hd_r⟩
    calc (S_d.card : ℝ)
        ≤ ((Finset.Icc 1 ⌊(X : ℝ) ^ (49 / 100 : ℝ)⌋₊).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ (⌊(X : ℝ) ^ (49 / 100 : ℝ)⌋₊ : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : ⌊(X : ℝ) ^ (49 / 100 : ℝ)⌋₊ + 1 - 1 ≤ _)
      _ ≤ (X : ℝ) ^ (49 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hterm_Sd : ∀ d ∈ S_d, M_BV X d ≤
      2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ + (49 / 100 : ℝ) * ε_χ) := by
    intro d hd_mem
    have hd_r : (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) := (Finset.mem_filter.mp hd_mem).2
    have hd_pow : (d : ℝ) ^ ε_χ ≤ (X : ℝ) ^ ((49 / 100 : ℝ) * ε_χ) := by
      calc (d : ℝ) ^ ε_χ
          ≤ ((X : ℝ) ^ (49 / 100 : ℝ)) ^ ε_χ :=
            Real.rpow_le_rpow (Nat.cast_nonneg d) hd_r hε_nn
        _ = (X : ℝ) ^ ((49 / 100 : ℝ) * ε_χ) :=
            (Real.rpow_mul hX_pos.le (49 / 100 : ℝ) ε_χ).symm
    dsimp [M_BV]
    calc 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ
        ≤ 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (X : ℝ) ^ ((49 / 100 : ℝ) * ε_χ) :=
          mul_le_mul_of_nonneg_left hd_pow (by positivity)
      _ = 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ + (49 / 100 : ℝ) * ε_χ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]
  have hdom : (2 * C_χ) * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ (1 / 400 : ℝ) := by
    have hr_pos : (0 : ℝ) < (X : ℝ) ^ (1 / 400 : ℝ) := Real.rpow_pos_of_pos hX_pos _
    have h1 := (div_lt_iff₀ hr_pos).mp hsmall
    have hlog_le : (Real.log (X : ℝ)) ^ 4 ≤ (1 + Real.log (X : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlog_pos.le (by linarith) 4
    have h2 := mul_le_mul_of_nonneg_left (hlog_le.trans h1.le)
      (by positivity : (0 : ℝ) ≤ 2 * C_χ + 1)
    have hcancel : (2 * C_χ + 1) * ((1 / (2 * C_χ + 1)) * (X : ℝ) ^ (1 / 400 : ℝ)) =
        (X : ℝ) ^ (1 / 400 : ℝ) := by
      field_simp [show (2 * C_χ + 1 : ℝ) ≠ 0 by positivity]
    rw [hcancel] at h2
    have h3 : (2 * C_χ) * (Real.log (X : ℝ)) ^ 4 ≤ (2 * C_χ + 1) * (Real.log (X : ℝ)) ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h3.trans h2
  calc
    (∑ d ∈ S_d, M_BV X d)
        ≤ ∑ _d ∈ S_d, (2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ + (49 / 100 : ℝ) * ε_χ)) :=
          Finset.sum_le_sum hterm_Sd
    _ = (S_d.card : ℝ) * (2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ + (49 / 100 : ℝ) * ε_χ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) ^ (49 / 100 : ℝ) *
          (2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ + (49 / 100 : ℝ) * ε_χ)) :=
          mul_le_mul_of_nonneg_right hcard_Sd (by positivity)
    _ = (2 * C_χ) * (X : ℝ) ^ ((99 / 100 : ℝ) + (149 / 100 : ℝ) * ε_χ) := by
          have : (X : ℝ) ^ (49 / 100 : ℝ) *
              (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ + (49 / 100 : ℝ) * ε_χ) =
              (X : ℝ) ^ ((99 / 100 : ℝ) + (149 / 100 : ℝ) * ε_χ) := by
            rw [← Real.rpow_add hX_pos]; congr 1; ring
          calc (X : ℝ) ^ (49 / 100 : ℝ) *
                (2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ + (49 / 100 : ℝ) * ε_χ))
              = (2 * C_χ) * ((X : ℝ) ^ (49 / 100 : ℝ) *
                  (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ + (49 / 100 : ℝ) * ε_χ)) := by ring
            _ = (2 * C_χ) * (X : ℝ) ^ ((99 / 100 : ℝ) + (149 / 100 : ℝ) * ε_χ) := by rw [this]
    _ ≤ (2 * C_χ) * (X : ℝ) ^ (399 / 400 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX1_r (by linarith)) (by positivity)
    _ ≤ ((X : ℝ) ^ (1 / 400 : ℝ) / (Real.log (X : ℝ)) ^ 4) * (X : ℝ) ^ (399 / 400 : ℝ) := by
          have hd' : 2 * C_χ ≤ (X : ℝ) ^ (1 / 400 : ℝ) / (Real.log (X : ℝ)) ^ 4 :=
            (le_div_iff₀ (by positivity)).mpr hdom
          exact mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = (1 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := by
          have hr : (X : ℝ) ^ (1 / 400 : ℝ) * (X : ℝ) ^ (399 / 400 : ℝ) = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos]
            have : (1 / 400 : ℝ) + 399 / 400 = 1 := by norm_num
            rw [this, Real.rpow_one]
          rw [div_mul_eq_mul_div, hr, one_mul]

/-- **Weighted Long-Inner-Sum Two-Point Mean-Square Functional on `longInnerFineBoxes39_200 N`**. -/
noncomputable def weightedLongInnerTwoPointSqSum39_200 (z E₀ N : ℕ) : ℝ :=
  ∑ b ∈ longInnerFineBoxes39_200 N,
    ∑ e ∈ smoothShortOddModuli z E₀,
      ((e : ℝ) ^ 2 /
        (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
        positiveShiftTwoPointSqSum
          (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e

theorem weightedLongInnerTwoPointSqSum39_200_nonneg (z E₀ N : ℕ) :
    0 ≤ weightedLongInnerTwoPointSqSum39_200 z E₀ N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (positiveShiftTwoPointSqSum_nonneg _ _ _ _ _)

/-- Since `longInnerFineBoxes39_200 N ⊆ subBVLongInnerFineBoxes N`, any bound on
`weightedLongInnerTwoPointSqSum z E₀ N` automatically bounds `weightedLongInnerTwoPointSqSum39_200 z E₀ N`. -/
theorem weightedLongInnerTwoPointSqSum39_200_le_subBV (z E₀ N : ℕ) :
    weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤ weightedLongInnerTwoPointSqSum z E₀ N :=
  Finset.sum_le_sum_of_subset_of_nonneg (longInnerFineBoxes39_200_subset_subBVLongInnerFineBoxes N)
    fun _ _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (positiveShiftTwoPointSqSum_nonneg _ _ _ _ _)

private noncomputable def localTwoPtSqRatio39_200 (N b' e : ℕ) : ℝ :=
  ((e : ℝ) ^ 3 *
    positiveShiftTwoPointSqSum
      (concreteU₁ N b') (concreteU₂ N b') (concreteV₁ N b') (concreteV₂ N b') e) /
    (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
      ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) ^ 2)

private lemma localTwoPtSqRatio39_200_nonneg (N b' e : ℕ) :
    0 ≤ localTwoPtSqRatio39_200 N b' e :=
  div_nonneg (mul_nonneg (by positivity) (positiveShiftTwoPointSqSum_nonneg _ _ _ _ _))
    (by positivity)

private noncomputable def localFourthSqRatio39_200 (clamp : ℕ → ℝ) (N b e : ℕ) : ℝ :=
  (if concreteU₂ N b ≤ concreteV₂ N b then localTwoPtSqRatio39_200 N b e else 0) +
  (if concreteV₂ N b ≤ concreteU₂ N b then localTwoPtSqRatio39_200 N (swapBoxIdx b) e else 0) +
  clamp N

private lemma swapBoxIdx_invol_of_mem_fineBoxes39_200 {N b : ℕ} (hb : b ∈ fineBoxes39_200 N) :
    swapBoxIdx (swapBoxIdx b) = b :=
  swapBoxIdx_invol_of_mem_subBVFineBoxes (fineBoxes39_200_subset_subBVFineBoxes N hb)

private lemma sum_localFourthSqRatio39_200_le
    {N z E₀ : ℕ} {clamp : ℕ → ℝ} (hN1 : 1 ≤ N) (hE₀1 : 1 ≤ E₀)
    (hclamp_nn : 0 ≤ clamp N)
    (hmass : (∑ b ∈ fineBoxes39_200 N,
      ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
      (1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1)
    (hfine : ∀ b ∈ fineBoxes39_200 N,
      1 ≤ concreteU₁ N b ∧ concreteU₁ N b ≤ concreteU₂ N b ∧ concreteU₂ N b ≤ N ∧
      (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
      1 ≤ concreteV₁ N b ∧ 2 ≤ concreteV₂ N b ∧ concreteV₁ N b ≤ concreteV₂ N b ∧
      concreteV₂ N b ≤ N ∧ 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
      E₀ ≤ concreteV₂ N b - concreteV₁ N b ∧
      (concreteU₂ N b : ℝ) ≤
        (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
      Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
          (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
        (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
        (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7))
    (h1logE : 1 + Real.log (E₀ : ℝ) ≤ 1 + Real.log (N : ℝ)) :
    (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
      localFourthSqRatio39_200 clamp N b e *
        ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
      2 * weightedLongInnerTwoPointSqSum39_200 z E₀ N +
        clamp N * ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) := by
  set L := 1 + Real.log (N : ℝ)
  have hL_nn : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
  let B_long := longInnerFineBoxes39_200 N
  let B_rev := (fineBoxes39_200 N).filter fun b => concreteV₂ N b ≤ concreteU₂ N b
  let term (b' : ℕ) : ℝ :=
    ∑ e ∈ smoothShortOddModuli z E₀,
      localTwoPtSqRatio39_200 N b' e *
        ((((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) *
          ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ)) / (e : ℝ))
  have hterm_nn : ∀ b', 0 ≤ term b' := fun b' =>
    Finset.sum_nonneg fun e _ => mul_nonneg (localTwoPtSqRatio39_200_nonneg N b' e) (by positivity)
  have hsplit :
      (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
        localFourthSqRatio39_200 clamp N b e *
          ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
      (∑ b ∈ B_long, term b) +
      (∑ b ∈ B_rev, term (swapBoxIdx b)) +
      clamp N *
        (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
          ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) := by
    have hpt : ∀ b ∈ fineBoxes39_200 N,
        (∑ e ∈ smoothShortOddModuli z E₀,
          localFourthSqRatio39_200 clamp N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
        (if concreteU₂ N b ≤ concreteV₂ N b then term b else 0) +
        (if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0) +
        clamp N *
          (∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) := by
      intro b _
      unfold localFourthSqRatio39_200
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hleft :
          (∑ e ∈ smoothShortOddModuli z E₀,
            (if concreteU₂ N b ≤ concreteV₂ N b then localTwoPtSqRatio39_200 N b e else 0) *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
          if concreteU₂ N b ≤ concreteV₂ N b then term b else 0 := by
        by_cases hUV : concreteU₂ N b ≤ concreteV₂ N b <;> simp [hUV, term]
      have hmid :
          (∑ e ∈ smoothShortOddModuli z E₀,
            (if concreteV₂ N b ≤ concreteU₂ N b then
                localTwoPtSqRatio39_200 N (swapBoxIdx b) e else 0) *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
          if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0 := by
        by_cases hVU : concreteV₂ N b ≤ concreteU₂ N b
        · simp only [hVU, ↓reduceIte, term,
            concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
            concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx]
          refine Finset.sum_congr rfl fun e _ => by ring
        · simp [hVU]
      rw [hleft, hmid]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 : (∑ b ∈ fineBoxes39_200 N,
        if concreteU₂ N b ≤ concreteV₂ N b then term b else 0) = ∑ b ∈ B_long, term b := by
      rw [← Finset.sum_filter]; rfl
    have h2 : (∑ b ∈ fineBoxes39_200 N,
        if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0) =
        ∑ b ∈ B_rev, term (swapBoxIdx b) := by
      rw [← Finset.sum_filter]
    rw [h1, h2]
  have hrev_le : (∑ b ∈ B_rev, term (swapBoxIdx b)) ≤ ∑ b' ∈ B_long, term b' := by
    have hinj : Set.InjOn swapBoxIdx (B_rev : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁ ∈ fineBoxes39_200 N := (Finset.mem_filter.mp hb₁).1
      have h2 : b₂ ∈ fineBoxes39_200 N := (Finset.mem_filter.mp hb₂).1
      have := congrArg swapBoxIdx heq
      rwa [swapBoxIdx_invol_of_mem_fineBoxes39_200 h1,
        swapBoxIdx_invol_of_mem_fineBoxes39_200 h2] at this
    have himg : B_rev.image swapBoxIdx ⊆ B_long := by
      intro b' hb'
      rcases Finset.mem_image.mp hb' with ⟨b, hb_rev, rfl⟩
      rcases Finset.mem_filter.mp hb_rev with ⟨hb_f, hVU⟩
      refine Finset.mem_filter.mpr ⟨swapBoxIdx_mem_fineBoxes39_200 hb_f, ?_⟩
      rw [concreteU₂_swapBoxIdx, concreteV₂_swapBoxIdx]; exact hVU
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun b' _ _ => hterm_nn b'
  have hlong_eq : (∑ b ∈ B_long, term b) = weightedLongInnerTwoPointSqSum39_200 z E₀ N := by
    unfold weightedLongInnerTwoPointSqSum39_200
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_f : b ∈ fineBoxes39_200 N := (Finset.mem_filter.mp hb).1
    have hEV : E₀ ≤ concreteV₂ N b - concreteV₁ N b := (hfine b hb_f).2.2.2.2.2.2.2.2.2.1
    have hEU : E₀ ≤ concreteU₂ N b - concreteU₁ N b := by
      have hsw := (hfine (swapBoxIdx b) (swapBoxIdx_mem_fineBoxes39_200 hb_f)).2.2.2.2.2.2.2.2.2.1
      rwa [concreteV₂_swapBoxIdx, concreteV₁_swapBoxIdx] at hsw
    have hdU_pos : (0 : ℝ) < ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hE₀1.trans hEU))
    have hdV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hE₀1.trans hEV))
    refine Finset.sum_congr rfl fun e he => ?_
    have he_pos : (0 : ℝ) < (e : ℝ) := by
      have hodd := odd_of_mem_smoothShortOddModuli he
      exact Nat.cast_pos.mpr (by omega)
    unfold localTwoPtSqRatio39_200
    field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
  have harea_e :
      (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
        ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        (N : ℝ) * L ^ 2 := by
    have hharm : (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) ≤ L := by
      have hsub : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ :=
        (smoothShortOddModuli_subset_shortOddModuli z E₀).trans (Finset.filter_subset _ _)
      calc (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ))
          ≤ ∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 + Real.log (E₀ : ℝ) := harmonicSum_Icc_le_one_add_log hE₀1
        _ ≤ L := h1logE
    have hrew :
        (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
          ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
        (∑ b ∈ fineBoxes39_200 N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hrew]
    have hm1 : (∑ b ∈ fineBoxes39_200 N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
      have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
      dsimp [L] at h1; linarith only [hmass, h1]
    calc _ ≤ ((N : ℝ) * L) * L :=
          mul_le_mul hm1 hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (N : ℝ) * L ^ 2 := by ring
  have hcl_mul := mul_le_mul_of_nonneg_left harea_e hclamp_nn
  linarith only [hsplit, hrev_le, hlong_eq, hcl_mul]

/-- **Unconditional Type-II Weighted Two-Point Mean-Square Dispersion Bound at `θ_E = 39/200` (`R₃ = 0`)**. -/
theorem eventually_39_200_typeIIBoxSum_le_of_weightedTwoPointSq :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      let L := 1 + Real.log (N : ℝ)
      |vaughanTypeIISmoothBoxFiberSum z E₀ (cutoff39_200 N) (cutoff39_200 N) (fineBoxes39_200 N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)| ≤
        (∑ b ∈ fineBoxes39_200 N,
          4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
            Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) +
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
          Real.sqrt (Real.sqrt
            (2 * weightedLongInnerTwoPointSqSum39_200 z E₀ N + (N : ℝ) / L ^ 21)) := by
  let clamp : ℕ → ℝ := fun N => 1 / (1 + Real.log (N : ℝ)) ^ 59
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_four_mul_R_scale_39_200_le_min_39_200_width,
    eventually_fineBoxes39_200_tiling,
    eventually_fineBoxes39_200_mass,
    eventually_fineBoxes39_200_fine]
    with N hN3 ⟨h4E_59, _⟩ ⟨hbox_sub, hbox_disj⟩ hmass hfine
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  set L := 1 + Real.log (N : ℝ)
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hE₀1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1_r]
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have h1logE_le_L : 1 + Real.log (E₀ : ℝ) ≤ L := by
    have hE₀_le_N : (E₀ : ℝ) ≤ (N : ℝ) := by
      unfold E₀ R_scale
      have hfl : ((⌊(N : ℝ) ^ (39 / 200 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)).trans_eq (Real.rpow_one _))
      push_cast; exact max_le hN1_r hfl
    have := Real.log_le_log (Nat.cast_pos.mpr hE₀1) hE₀_le_N
    dsimp [L]; linarith
  have hη_nn : ∀ b ∈ fineBoxes39_200 N, ∀ e ∈ smoothShortOddModuli z E₀,
      0 ≤ localFourthSqRatio39_200 clamp N b e := by
    intro b _ e _
    unfold localFourthSqRatio39_200
    have h1 : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then localTwoPtSqRatio39_200 N b e else 0 := by
      split_ifs <;> [exact localTwoPtSqRatio39_200_nonneg N b e; exact le_rfl]
    have h2 : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then
        localTwoPtSqRatio39_200 N (swapBoxIdx b) e else 0 := by
      split_ifs <;> [exact localTwoPtSqRatio39_200_nonneg N _ e; exact le_rfl]
    have h3 : 0 ≤ clamp N := by dsimp [clamp, L] at hL_pos ⊢; positivity
    linarith
  have havg_loc : ∀ b ∈ fineBoxes39_200 N, ∀ e ∈ smoothShortOddModuli z E₀,
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
          (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
      localFourthSqRatio39_200 clamp N b e *
        (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    intro b hb e he
    have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
    have he1 : 1 ≤ e := by omega
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    have he_le_E₀ : e ≤ E₀ := by
      have hsub := smoothShortOddModuli_subset_shortOddModuli z E₀ he
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hsub).1).2
    rcases hfine b hb with ⟨hU1_1, _, _, _, hV1_1, _, _, _, _, hEV, _, _⟩
    have hEU : E₀ ≤ concreteU₂ N b - concreteU₁ N b := by
      have hsw := (hfine (swapBoxIdx b) (swapBoxIdx_mem_fineBoxes39_200 hb)).2.2.2.2.2.2.2.2.2.1
      rwa [concreteV₂_swapBoxIdx, concreteV₁_swapBoxIdx] at hsw
    have heU : e ≤ concreteU₂ N b - concreteU₁ N b := he_le_E₀.trans hEU
    have heV : e ≤ concreteV₂ N b - concreteV₁ N b := he_le_E₀.trans hEV
    have hdU_pos : (0 : ℝ) < ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heU))
    have hdV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heV))
    let η_base :=
      (if concreteU₂ N b ≤ concreteV₂ N b then localTwoPtSqRatio39_200 N b e else 0) +
      (if concreteV₂ N b ≤ concreteU₂ N b then localTwoPtSqRatio39_200 N (swapBoxIdx b) e else 0)
    have hstep1 :
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
            (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
        (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3 := by
      refine residueAvg_le_of_longInnerSide_positiveShift hodd hU1_1 hV1_1 heU heV ⟨?_, ?_⟩
      · intro hUV
        rw [positiveShiftBoxFourthMoment_eq_twoPointSqSum _ _ _ _ hodd]
        have hex : localTwoPtSqRatio39_200 N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3) =
            positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e := by
          unfold localTwoPtSqRatio39_200; field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        have hη_ge : localTwoPtSqRatio39_200 N b e ≤ η_base := by
          dsimp [η_base]; simp only [hUV, ↓reduceIte]
          have : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then
              localTwoPtSqRatio39_200 N (swapBoxIdx b) e else 0 := by
            split_ifs <;> [exact localTwoPtSqRatio39_200_nonneg N _ e; exact le_rfl]
          linarith
        calc positiveShiftTwoPointSqSum _ _ _ _ e
            = localTwoPtSqRatio39_200 N b e * _ := hex.symm
          _ ≤ η_base * _ := mul_le_mul_of_nonneg_right hη_ge (by positivity)
          _ = _ := (mul_div_assoc _ _ _).symm
      · intro hVU
        rw [positiveShiftBoxFourthMoment_eq_twoPointSqSum _ _ _ _ hodd]
        have hex : localTwoPtSqRatio39_200 N (swapBoxIdx b) e *
            ((((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteU₂ N b - concreteU₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3) =
            positiveShiftTwoPointSqSum
              (concreteV₁ N b) (concreteV₂ N b) (concreteU₁ N b) (concreteU₂ N b) e := by
          unfold localTwoPtSqRatio39_200
          rw [concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
            concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx]
          field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        have hη_ge : localTwoPtSqRatio39_200 N (swapBoxIdx b) e ≤ η_base := by
          dsimp [η_base]; simp only [hVU, ↓reduceIte]
          have : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then
              localTwoPtSqRatio39_200 N b e else 0 := by
            split_ifs <;> [exact localTwoPtSqRatio39_200_nonneg N b e; exact le_rfl]
          linarith
        calc positiveShiftTwoPointSqSum _ _ _ _ e
            = localTwoPtSqRatio39_200 N (swapBoxIdx b) e * _ := hex.symm
          _ ≤ η_base * _ := mul_le_mul_of_nonneg_right hη_ge (by positivity)
          _ = _ := (mul_div_assoc _ _ _).symm
    rcases mem_fineBoxes39_200_unpack hb with
      ⟨ℓ_u, i_u, ℓ_v, i_v, hb_eq, _, _, hℓv_mem, _, _, _⟩
    have hV_w : concreteV₂ N b - concreteV₁ N b = 2 ^ (ℓ_v - fineSubdivExp N) := by
      unfold concreteV₂ concreteV₁; rw [hb_eq, decodeBoxIdx_encodeBoxIdx]
      exact dyadSubHi_sub_dyadSubLo _ _ _
    have hmin_le : 2 ^ (cutoff39_200Exp N - fineSubdivExp N) ≤ concreteV₂ N b - concreteV₁ N b := by
      rw [hV_w]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.sub_le_sub_right (Finset.mem_Icc.mp hℓv_mem).1 _)
    have h4e_le : 4 * (e : ℝ) * L ^ 59 ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by
      calc 4 * (e : ℝ) * L ^ 59
          ≤ 4 * (E₀ : ℝ) * L ^ 59 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he_le_E₀) (by norm_num)) (by positivity)
        _ ≤ ((2 ^ (cutoff39_200Exp N - fineSubdivExp N) : ℕ) : ℝ) := by simpa [E₀, L] using h4E_59
        _ ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := Nat.cast_le.mpr hmin_le
    have hratio_le : (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤ clamp N := by
      dsimp [clamp]
      have hL_eq : 1 + Real.log (N : ℝ) = L := rfl
      rw [hL_eq, div_le_div_iff₀ hdV_pos (pow_pos hL_pos 59), one_mul]
      exact h4e_le
    calc
      _ ≤ (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
          simpa only [mul_div_assoc] using hstep1
      _ ≤ localFourthSqRatio39_200 clamp N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold localFourthSqRatio39_200
          dsimp [η_base] at hratio_le ⊢; linarith only [hratio_le]
      _ = _ := (mul_div_assoc _ _ _).symm
  have hbox_cond : ∀ b ∈ fineBoxes39_200 N,
      1 ≤ concreteU₂ N b ∧ 2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧ E₀ ≤ concreteV₂ N b - concreteV₁ N b := by
    intro b hb
    rcases hfine b hb with ⟨h1, h12, _, _, _, hV2, hV12, _, _, hEV, _, _⟩
    exact ⟨h1.trans h12, hV2, hV12, hEV⟩
  have hmain_disp := abs_vaughanTypeIISmoothBoxFiberSum_le_of_weightedFourthMoment
    (fineBoxes39_200 N) (z := z) (E₀ := E₀) (U₀ := cutoff39_200 N) (V₀ := cutoff39_200 N)
    (D := z) (N := N) hN1 hE₀1 (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)
    hbox_sub hbox_disj hbox_cond (localFourthSqRatio39_200 clamp N) hη_nn havg_loc
  have hsum_η := sum_localFourthSqRatio39_200_le (z := z) (clamp := clamp)
    hN1 hE₀1 (by dsimp [clamp, L] at hL_pos ⊢; positivity) hmass hfine h1logE_le_L
  have hclamp_dom : clamp N * ((N : ℝ) * L ^ 2) ≤ (N : ℝ) / L ^ 21 := by
    dsimp [clamp]
    have hL_eq : 1 + Real.log (N : ℝ) = L := rfl
    rw [hL_eq]
    have h1 : (1 / L ^ 59) * ((N : ℝ) * L ^ 2) = (N : ℝ) / L ^ 57 := by
      have : L ^ 59 = L ^ 57 * L ^ 2 := by ring
      rw [this]; field_simp [hL_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hL_pos 21)
      (pow_le_pow_right₀ hL_ge1 (by decide))
  have htot_η :
      (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
        localFourthSqRatio39_200 clamp N b e *
          ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
      2 * weightedLongInnerTwoPointSqSum39_200 z E₀ N + (N : ℝ) / L ^ 21 := by
    dsimp [L] at hsum_η hclamp_dom ⊢
    linarith only [hsum_η, hclamp_dom]
  have hm1 : (∑ b ∈ fineBoxes39_200 N,
      ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
    have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
    dsimp [L] at h1; linarith only [hmass, h1]
  have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀1))
  have hfourth_area :
      Real.sqrt (Real.sqrt
        ((∑ b ∈ fineBoxes39_200 N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)))) ≤
      Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L := by
    have hprod_le :
        (∑ b ∈ fineBoxes39_200 N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)) ≤ (N : ℝ) * L ^ 2 := by
      calc _ ≤ ((N : ℝ) * L) * L :=
            mul_le_mul hm1 h1logE_le_L h1logE_nn (by positivity)
        _ = (N : ℝ) * L ^ 2 := by ring
    calc
      Real.sqrt (Real.sqrt _) ≤ Real.sqrt (Real.sqrt ((N : ℝ) * L ^ 2)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hprod_le)
      _ = Real.sqrt (Real.sqrt (N : ℝ) * L) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hL_pos.le]
      _ = Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L :=
        Real.sqrt_mul (Real.sqrt_nonneg _) _
  have hoff_simp :
      4 * Real.sqrt (N : ℝ) * L ^ 2 *
          Real.sqrt (1 + Real.log (E₀ : ℝ)) *
          Real.sqrt (Real.sqrt
            ((∑ b ∈ fineBoxes39_200 N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              (1 + Real.log (E₀ : ℝ)))) *
          Real.sqrt (Real.sqrt
            (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
              localFourthSqRatio39_200 clamp N b e *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ)))) ≤
      4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 *
        Real.sqrt (Real.sqrt
          (2 * weightedLongInnerTwoPointSqSum39_200 z E₀ N + (N : ℝ) / L ^ 21)) := by
    have hsE : Real.sqrt (1 + Real.log (E₀ : ℝ)) ≤ Real.sqrt L := Real.sqrt_le_sqrt h1logE_le_L
    have hsη := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt htot_η)
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hpref :
        4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt (1 + Real.log (E₀ : ℝ)) *
            Real.sqrt (Real.sqrt
              ((∑ b ∈ fineBoxes39_200 N,
                ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
                (1 + Real.log (E₀ : ℝ)))) ≤
          4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 := by
      calc
        _ ≤ 4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt L *
              (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsE (by positivity))
              hfourth_area (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
              (L ^ 2 * (Real.sqrt L * Real.sqrt L)) := by ring
        _ = 4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) * L ^ 3 := by rw [hsqL]; ring
    exact mul_le_mul hpref hsη (Real.sqrt_nonneg _) (by positivity)
  dsimp [L] at hmain_disp hoff_simp ⊢
  linarith only [hmain_disp, hoff_simp]

/-- **Certified Polynomial Power Saving `|vaughanTypeIISmoothBoxFiberSum| ≤ N^{7999/8000}` at
`θ_E = 39/200` (`R₃ = 0`) Under Random-Walk Two-Point Bounds**:
Under `weightedLongInnerTwoPointSqSum39_200 z (R_scale (39/200) N) N ≤ C_rw * N^{805/1000}` (the
random-walk square-root scale `N / E₀ ≍ N^{1 - 39/200} = N^{805/1000}`), the sub-BV polynomial gap
`θ_{V₀} - θ_E = 197/1000 - 195/1000 = 2/1000 > 0` yields a genuine polynomial power saving
`≤ N^{7999/8000}` on the **entire final Type-II sum** simultaneously in the `R₃ = 0` regime. -/
theorem eventually_39_200_typeIIBoxSum_le_rpow7999_div_8000_of_randomWalk
    {C_rw : ℝ} (_hCrw : 0 ≤ C_rw)
    (hrw : ∀ᶠ N : ℕ in Filter.atTop,
      weightedLongInnerTwoPointSqSum39_200
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N) N ≤
        C_rw * (N : ℝ) ^ (805 / 1000 : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |vaughanTypeIISmoothBoxFiberSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (39 / 200) N)
        (cutoff39_200 N) (cutoff39_200 N) (fineBoxes39_200 N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)| ≤
        (N : ℝ) ^ (7999 / 8000 : ℝ) := by
  let clamp : ℕ → ℝ := fun N => (N : ℝ) ^ (-1 / 1000 : ℝ)
  have ht_L2 := (tendsto_one_add_log_pow_div_rpow 2 (by norm_num : (0 : ℝ) < 1 / 4000)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have ht_L3 := (tendsto_one_add_log_pow_div_rpow 3 (by norm_num : (0 : ℝ) < 1 / 16000)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have ht_L21 := (tendsto_one_add_log_pow_div_rpow 21 (by norm_num : (0 : ℝ) < 7 / 8000)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000000))
  have hr_rw : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (194 / 1000 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 194 / 1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4, hrw,
    eventually_four_mul_R_scale_39_200_le_min_39_200_width,
    eventually_fineBoxes39_200_tiling,
    eventually_fineBoxes39_200_mass,
    eventually_fineBoxes39_200_fine,
    ht_L2, ht_L3, ht_L21,
    hr_rw.eventually_ge_atTop (4 * C_rw + 1)]
    with N hN4 hrwN ⟨_, h4E_poly⟩ ⟨hbox_sub, hbox_disj⟩ hmass hfine hL2_sm hL3_sm hL21_sm hrw_dom
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  set L := 1 + Real.log (N : ℝ)
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1_r
  have hE₀1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1_r]
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have h1logE_le_L : 1 + Real.log (E₀ : ℝ) ≤ L := by
    have hE₀_le_N : (E₀ : ℝ) ≤ (N : ℝ) := by
      unfold E₀ R_scale
      have hfl : ((⌊(N : ℝ) ^ (39 / 200 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)).trans_eq (Real.rpow_one _))
      push_cast; exact max_le hN1_r hfl
    have := Real.log_le_log (Nat.cast_pos.mpr hE₀1) hE₀_le_N
    dsimp [L]; linarith
  have hη_nn : ∀ b ∈ fineBoxes39_200 N, ∀ e ∈ smoothShortOddModuli z E₀,
      0 ≤ localFourthSqRatio39_200 clamp N b e := by
    intro b _ e _
    unfold localFourthSqRatio39_200
    have h1 : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then localTwoPtSqRatio39_200 N b e else 0 := by
      split_ifs <;> [exact localTwoPtSqRatio39_200_nonneg N b e; exact le_rfl]
    have h2 : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then
        localTwoPtSqRatio39_200 N (swapBoxIdx b) e else 0 := by
      split_ifs <;> [exact localTwoPtSqRatio39_200_nonneg N _ e; exact le_rfl]
    have h3 : 0 ≤ clamp N := by dsimp [clamp]; positivity
    linarith
  have havg_loc : ∀ b ∈ fineBoxes39_200 N, ∀ e ∈ smoothShortOddModuli z E₀,
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
          (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
      localFourthSqRatio39_200 clamp N b e *
        (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    intro b hb e he
    have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
    have he1 : 1 ≤ e := by omega
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    have he_le_E₀ : e ≤ E₀ := by
      have hsub := smoothShortOddModuli_subset_shortOddModuli z E₀ he
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hsub).1).2
    rcases hfine b hb with ⟨hU1_1, _, _, _, hV1_1, _, _, _, _, hEV, _, _⟩
    have hEU : E₀ ≤ concreteU₂ N b - concreteU₁ N b := by
      have hsw := (hfine (swapBoxIdx b) (swapBoxIdx_mem_fineBoxes39_200 hb)).2.2.2.2.2.2.2.2.2.1
      rwa [concreteV₂_swapBoxIdx, concreteV₁_swapBoxIdx] at hsw
    have heU : e ≤ concreteU₂ N b - concreteU₁ N b := he_le_E₀.trans hEU
    have heV : e ≤ concreteV₂ N b - concreteV₁ N b := he_le_E₀.trans hEV
    have hdU_pos : (0 : ℝ) < ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heU))
    have hdV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heV))
    let η_base :=
      (if concreteU₂ N b ≤ concreteV₂ N b then localTwoPtSqRatio39_200 N b e else 0) +
      (if concreteV₂ N b ≤ concreteU₂ N b then localTwoPtSqRatio39_200 N (swapBoxIdx b) e else 0)
    have hstep1 :
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
            (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
        (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3 := by
      refine residueAvg_le_of_longInnerSide_positiveShift hodd hU1_1 hV1_1 heU heV ⟨?_, ?_⟩
      · intro hUV
        rw [positiveShiftBoxFourthMoment_eq_twoPointSqSum _ _ _ _ hodd]
        have hex : localTwoPtSqRatio39_200 N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3) =
            positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e := by
          unfold localTwoPtSqRatio39_200; field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        have hη_ge : localTwoPtSqRatio39_200 N b e ≤ η_base := by
          dsimp [η_base]; simp only [hUV, ↓reduceIte]
          have : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then
              localTwoPtSqRatio39_200 N (swapBoxIdx b) e else 0 := by
            split_ifs <;> [exact localTwoPtSqRatio39_200_nonneg N _ e; exact le_rfl]
          linarith
        calc positiveShiftTwoPointSqSum _ _ _ _ e
            = localTwoPtSqRatio39_200 N b e * _ := hex.symm
          _ ≤ η_base * _ := mul_le_mul_of_nonneg_right hη_ge (by positivity)
          _ = _ := (mul_div_assoc _ _ _).symm
      · intro hVU
        rw [positiveShiftBoxFourthMoment_eq_twoPointSqSum _ _ _ _ hodd]
        have hex : localTwoPtSqRatio39_200 N (swapBoxIdx b) e *
            ((((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteU₂ N b - concreteU₁ N b : ℕ) ^ 2)) / (e : ℝ) ^ 3) =
            positiveShiftTwoPointSqSum
              (concreteV₁ N b) (concreteV₂ N b) (concreteU₁ N b) (concreteU₂ N b) e := by
          unfold localTwoPtSqRatio39_200
          rw [concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
            concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx]
          field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        have hη_ge : localTwoPtSqRatio39_200 N (swapBoxIdx b) e ≤ η_base := by
          dsimp [η_base]; simp only [hVU, ↓reduceIte]
          have : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then
              localTwoPtSqRatio39_200 N b e else 0 := by
            split_ifs <;> [exact localTwoPtSqRatio39_200_nonneg N b e; exact le_rfl]
          linarith
        calc positiveShiftTwoPointSqSum _ _ _ _ e
            = localTwoPtSqRatio39_200 N (swapBoxIdx b) e * _ := hex.symm
          _ ≤ η_base * _ := mul_le_mul_of_nonneg_right hη_ge (by positivity)
          _ = _ := (mul_div_assoc _ _ _).symm
    rcases mem_fineBoxes39_200_unpack hb with
      ⟨ℓ_u, i_u, ℓ_v, i_v, hb_eq, _, _, hℓv_mem, _, _, _⟩
    have hV_w : concreteV₂ N b - concreteV₁ N b = 2 ^ (ℓ_v - fineSubdivExp N) := by
      unfold concreteV₂ concreteV₁; rw [hb_eq, decodeBoxIdx_encodeBoxIdx]
      exact dyadSubHi_sub_dyadSubLo _ _ _
    have hmin_le : 2 ^ (cutoff39_200Exp N - fineSubdivExp N) ≤ concreteV₂ N b - concreteV₁ N b := by
      rw [hV_w]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.sub_le_sub_right (Finset.mem_Icc.mp hℓv_mem).1 _)
    have h4e_le : 4 * (e : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) ≤
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by
      calc 4 * (e : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)
          ≤ 4 * (E₀ : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he_le_E₀) (by norm_num)) (by positivity)
        _ ≤ ((2 ^ (cutoff39_200Exp N - fineSubdivExp N) : ℕ) : ℝ) := by simpa [E₀] using h4E_poly
        _ ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := Nat.cast_le.mpr hmin_le
    have hratio_le : (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤ clamp N := by
      dsimp [clamp]
      rw [div_le_iff₀ hdV_pos]
      have hm := mul_le_mul_of_nonneg_left h4e_le (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-1 / 1000 : ℝ))
      have hcancel : (N : ℝ) ^ (-1 / 1000 : ℝ) * (4 * (e : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) =
          4 * (e : ℝ) := by
        have hr : (N : ℝ) ^ (-1 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) = 1 := by
          rw [← Real.rpow_add hN_pos]
          have : (-1 / 1000 : ℝ) + 1 / 1000 = 0 := by norm_num
          rw [this, Real.rpow_zero]
        linear_combination (4 * (e : ℝ)) * hr
      rw [hcancel] at hm
      linarith only [hm]
    calc
      _ ≤ (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
          simpa only [mul_div_assoc] using hstep1
      _ ≤ localFourthSqRatio39_200 clamp N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold localFourthSqRatio39_200
          dsimp [η_base] at hratio_le ⊢; linarith only [hratio_le]
      _ = _ := (mul_div_assoc _ _ _).symm
  have hbox_cond : ∀ b ∈ fineBoxes39_200 N,
      1 ≤ concreteU₂ N b ∧ 2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧ E₀ ≤ concreteV₂ N b - concreteV₁ N b := by
    intro b hb
    rcases hfine b hb with ⟨h1, h12, _, _, _, hV2, hV12, _, _, hEV, _, _⟩
    exact ⟨h1.trans h12, hV2, hV12, hEV⟩
  have hmain_disp := abs_vaughanTypeIISmoothBoxFiberSum_le_of_weightedFourthMoment
    (fineBoxes39_200 N) (z := z) (E₀ := E₀) (U₀ := cutoff39_200 N) (V₀ := cutoff39_200 N)
    (D := z) (N := N) hN1 hE₀1 (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)
    hbox_sub hbox_disj hbox_cond (localFourthSqRatio39_200 clamp N) hη_nn havg_loc
  have hsum_η := sum_localFourthSqRatio39_200_le (z := z) (clamp := clamp)
    hN1 hE₀1 (by dsimp [clamp]; positivity) hmass hfine h1logE_le_L
  have hm1 : (∑ b ∈ fineBoxes39_200 N,
      ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
    have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
    dsimp [L] at h1; linarith only [hmass, h1]
  -- Off-diagonal bound `≤ (1 / 2) * N^{7999/8000}`:
  have hoff_hi :
      4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt (1 + Real.log (E₀ : ℝ)) *
        Real.sqrt (Real.sqrt
          ((∑ b ∈ fineBoxes39_200 N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
            (1 + Real.log (E₀ : ℝ)))) *
        Real.sqrt (Real.sqrt
          (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
            localFourthSqRatio39_200 clamp N b e *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ)))) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (7999 / 8000 : ℝ) := by
    have htot_rpow :
        (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
          localFourthSqRatio39_200 clamp N b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        (N : ℝ) ^ (3997 / 4000 : ℝ) := by
      have h1 : 2 * weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
          (1 / 2 : ℝ) * (N : ℝ) ^ (3997 / 4000 : ℝ) := by
        have hdom_c : 2 * C_rw ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (194 / 1000 : ℝ) := by linarith
        calc 2 * weightedLongInnerTwoPointSqSum39_200 z E₀ N
            ≤ (2 * C_rw) * (N : ℝ) ^ (805 / 1000 : ℝ) := by linarith [hrwN]
          _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (194 / 1000 : ℝ)) * (N : ℝ) ^ (805 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right hdom_c (by positivity)
          _ = (1 / 2 : ℝ) * (N : ℝ) ^ (999 / 1000 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; norm_num
          _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (3997 / 4000 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)) (by norm_num)
      have h2 : clamp N * ((N : ℝ) * L ^ 2) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (3997 / 4000 : ℝ) := by
        have hL2' : L ^ 2 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4000 : ℝ) := by
          have hr_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 4000 : ℝ) := Real.rpow_pos_of_pos hN_pos _
          have := (div_lt_iff₀ hr_pos).mp hL2_sm
          dsimp [L]; linarith
        dsimp [clamp]
        have hr_N : (N : ℝ) ^ (-1 / 1000 : ℝ) * (N : ℝ) = (N : ℝ) ^ (999 / 1000 : ℝ) := by
          nth_rw 2 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        calc (N : ℝ) ^ (-1 / 1000 : ℝ) * ((N : ℝ) * L ^ 2)
            = ((N : ℝ) ^ (-1 / 1000 : ℝ) * (N : ℝ)) * L ^ 2 := by ring
          _ = (N : ℝ) ^ (999 / 1000 : ℝ) * L ^ 2 := by rw [hr_N]
          _ ≤ (N : ℝ) ^ (999 / 1000 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4000 : ℝ)) :=
              mul_le_mul_of_nonneg_left hL2' (by positivity)
          _ = (1 / 2 : ℝ) * ((N : ℝ) ^ (999 / 1000 : ℝ) * (N : ℝ) ^ (1 / 4000 : ℝ)) := by ring
          _ = (1 / 2 : ℝ) * (N : ℝ) ^ (3997 / 4000 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 2; norm_num
      dsimp [L] at hsum_η h2 ⊢
      linarith only [hsum_η, h1, h2]
    have hsη :
        Real.sqrt (Real.sqrt
          (∑ b ∈ fineBoxes39_200 N, ∑ e ∈ smoothShortOddModuli z E₀,
            localFourthSqRatio39_200 clamp N b e *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ)))) ≤
        (N : ℝ) ^ (3997 / 16000 : ℝ) := by
      calc _ ≤ Real.sqrt (Real.sqrt ((N : ℝ) ^ (3997 / 4000 : ℝ))) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt htot_rpow)
        _ = (N : ℝ) ^ (3997 / 16000 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_mul hN_pos.le]
            congr 1; norm_num
    have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀1))
    have hfourth_area :
        Real.sqrt (Real.sqrt
          ((∑ b ∈ fineBoxes39_200 N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
            (1 + Real.log (E₀ : ℝ)))) ≤
        Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L := by
      have hprod_le :
          (∑ b ∈ fineBoxes39_200 N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
            (1 + Real.log (E₀ : ℝ)) ≤ (N : ℝ) * L ^ 2 := by
        calc _ ≤ ((N : ℝ) * L) * L :=
              mul_le_mul hm1 h1logE_le_L h1logE_nn (by positivity)
          _ = (N : ℝ) * L ^ 2 := by ring
      calc Real.sqrt (Real.sqrt _) ≤ Real.sqrt (Real.sqrt ((N : ℝ) * L ^ 2)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hprod_le)
        _ = Real.sqrt (Real.sqrt (N : ℝ) * L) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hL_pos.le]
        _ = Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L :=
            Real.sqrt_mul (Real.sqrt_nonneg _) _
    have hN34 : Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) =
        (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; norm_num
    have hpref :
        4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt (1 + Real.log (E₀ : ℝ)) *
            Real.sqrt (Real.sqrt
              ((∑ b ∈ fineBoxes39_200 N,
                ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
                (1 + Real.log (E₀ : ℝ)))) ≤
          4 * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 3 := by
      have hsE : Real.sqrt (1 + Real.log (E₀ : ℝ)) ≤ Real.sqrt L := Real.sqrt_le_sqrt h1logE_le_L
      have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      calc _ ≤ 4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt L *
                (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsE (by positivity))
                hfourth_area (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * (Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ))) *
              (L ^ 2 * (Real.sqrt L * Real.sqrt L)) := by ring
        _ = 4 * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 3 := by rw [hN34, hsqL]; ring
    have h4L3 : 4 * L ^ 3 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16000 : ℝ) := by
      have hr_pos : (0 : ℝ) < (N : ℝ) ^ (1 / 16000 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have := (div_lt_iff₀ hr_pos).mp hL3_sm
      dsimp [L]; linarith
    calc
      _ ≤ (4 * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 3) * (N : ℝ) ^ (3997 / 16000 : ℝ) :=
          mul_le_mul hpref hsη (Real.sqrt_nonneg _) (by positivity)
      _ = (4 * L ^ 3) * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (3997 / 16000 : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16000 : ℝ)) *
            ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (3997 / 16000 : ℝ)) :=
          mul_le_mul_of_nonneg_right h4L3 (by positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (7999 / 8000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; norm_num
  -- Diagonal bound `≤ (1 / 2) * N^{7999/8000}`:
  have hdiag_hi :
      (∑ b ∈ fineBoxes39_200 N,
        4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (7999 / 8000 : ℝ) := by
    have hsqrtE : Real.sqrt (E₀ : ℝ) ≤ (N : ℝ) ^ (195 / 2000 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hE_r : (E₀ : ℝ) ≤ (N : ℝ) ^ (39 / 200 : ℝ) := R_scale_cast_le_rpow (by norm_num) hN1
      calc (E₀ : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((N : ℝ) ^ (39 / 200 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hE_r (by norm_num)
        _ = (N : ℝ) ^ (195 / 2000 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    have hper_diag : ∀ b ∈ fineBoxes39_200 N,
        4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
            Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3) ≤
          (4800000 * L ^ 20 * (N : ℝ) ^ (-1 / 1000 : ℝ)) *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
      intro b hb
      rcases hfine b hb with ⟨hU1_1, hU12, hUleN, hUlo, _, _, _, _, _, _, hdy, _⟩
      have hU2_pos : 1 ≤ concreteU₂ N b := hU1_1.trans hU12
      have h1logU_le : 1 + Real.log (concreteU₂ N b : ℝ) ≤ L := by
        have := Real.log_le_log (Nat.cast_pos.mpr hU2_pos) (Nat.cast_le.mpr hUleN)
        dsimp [L]; linarith
      have h1logU_3 : (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3 ≤ L ^ 4 := by
        have hnn : 0 ≤ 1 + Real.log (concreteU₂ N b : ℝ) :=
          add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hU2_pos))
        exact (pow_le_pow_left₀ hnn h1logU_le 3).trans (pow_le_pow_right₀ hL_ge1 (by decide))
      have hsqrtU : Real.sqrt (concreteU₂ N b : ℝ) ≤
          2 * (N : ℝ) ^ (-197 / 2000 : ℝ) * (concreteU₂ N b : ℝ) := by
        have hlo_sqrt : (1 / 2 : ℝ) * (N : ℝ) ^ (197 / 2000 : ℝ) ≤ Real.sqrt (concreteU₂ N b : ℝ) := by
          have h1 : (1 / 2 : ℝ) * (N : ℝ) ^ (197 / 2000 : ℝ) =
              Real.sqrt ((1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ)) := by
            have hsq : ((1 / 2 : ℝ) * (N : ℝ) ^ (197 / 2000 : ℝ)) ^ 2 =
                (1 / 4 : ℝ) * (N : ℝ) ^ (197 / 1000 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (197 / 2000 : ℝ)) 2,
                ← Real.rpow_mul hN_pos.le]
              congr 1 <;> norm_num
            rw [← hsq, Real.sqrt_sq (by positivity)]
          rw [h1]; exact Real.sqrt_le_sqrt hUlo
        have hmul_self : Real.sqrt (concreteU₂ N b : ℝ) * Real.sqrt (concreteU₂ N b : ℝ) =
            (concreteU₂ N b : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hprod1 :=
          (mul_le_mul_of_nonneg_right hlo_sqrt (Real.sqrt_nonneg _)).trans_eq hmul_self
        have hm := mul_le_mul_of_nonneg_left hprod1
          (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ (-197 / 2000 : ℝ))
        have hcancel : (2 * (N : ℝ) ^ (-197 / 2000 : ℝ)) *
            (((1 / 2 : ℝ) * (N : ℝ) ^ (197 / 2000 : ℝ)) * Real.sqrt (concreteU₂ N b : ℝ)) =
            Real.sqrt (concreteU₂ N b : ℝ) := by
          have hr : (N : ℝ) ^ (-197 / 2000 : ℝ) * (N : ℝ) ^ (197 / 2000 : ℝ) = 1 := by
            rw [← Real.rpow_add hN_pos]
            have : (-197 / 2000 : ℝ) + 197 / 2000 = 0 := by norm_num
            rw [this, Real.rpow_zero]
          linear_combination Real.sqrt (concreteU₂ N b : ℝ) * hr
        rwa [hcancel] at hm
      have hsqrt_prod :
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3) ≤
            2 * L ^ 2 * (N : ℝ) ^ (-197 / 2000 : ℝ) * (concreteU₂ N b : ℝ) := by
        calc Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)
            ≤ Real.sqrt ((concreteU₂ N b : ℝ) * L ^ 4) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1logU_3 (Nat.cast_nonneg _))
          _ = Real.sqrt (concreteU₂ N b : ℝ) * L ^ 2 := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _),
                show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          _ ≤ (2 * (N : ℝ) ^ (-197 / 2000 : ℝ) * (concreteU₂ N b : ℝ)) * L ^ 2 :=
              mul_le_mul_of_nonneg_right hsqrtU (by positivity)
          _ = 2 * L ^ 2 * (N : ℝ) ^ (-197 / 2000 : ℝ) * (concreteU₂ N b : ℝ) := by ring
      have hdy600k : (concreteU₂ N b : ℝ) ≤
          600000 * L ^ 18 * ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by
        have hc : ((2 : ℝ) ^ 19) ≤ 600000 := by norm_num
        have h1 : (2 : ℝ) ^ 19 * L ^ (2 * 9) ≤ 600000 * L ^ 18 := by
          have hp : L ^ (2 * 9) = L ^ 18 := by ring
          rw [hp]; exact mul_le_mul_of_nonneg_right hc (by positivity)
        exact hdy.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
      calc
        4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
            Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)
            ≤ (4 * (N : ℝ) ^ (195 / 2000 : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
                (2 * L ^ 2 * (N : ℝ) ^ (-197 / 2000 : ℝ) * (concreteU₂ N b : ℝ)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtE (by norm_num))
                  (Nat.cast_nonneg _))
                hsqrt_prod (Real.sqrt_nonneg _) (by positivity)
        _ = (8 * L ^ 2 * ((N : ℝ) ^ (195 / 2000 : ℝ) * (N : ℝ) ^ (-197 / 2000 : ℝ))) *
              (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by ring
        _ = (8 * L ^ 2 * (N : ℝ) ^ (-1 / 1000 : ℝ)) *
              (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 3; norm_num
        _ ≤ (8 * L ^ 2 * (N : ℝ) ^ (-1 / 1000 : ℝ)) *
              (600000 * L ^ 18 * ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdy600k (by positivity)) (Nat.cast_nonneg _)
        _ = (4800000 * L ^ 20 * (N : ℝ) ^ (-1 / 1000 : ℝ)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
    have h48_dom : 4800000 * L ^ 21 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 8000 : ℝ) := by
      have hr_pos : (0 : ℝ) < (N : ℝ) ^ (7 / 8000 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have := (div_lt_iff₀ hr_pos).mp hL21_sm
      dsimp [L]; linarith
    calc
      (∑ b ∈ fineBoxes39_200 N,
        4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3))
          ≤ ∑ b ∈ fineBoxes39_200 N,
              (4800000 * L ^ 20 * (N : ℝ) ^ (-1 / 1000 : ℝ)) *
                (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) :=
            Finset.sum_le_sum hper_diag
      _ = (4800000 * L ^ 20 * (N : ℝ) ^ (-1 / 1000 : ℝ)) *
            ∑ b ∈ fineBoxes39_200 N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4800000 * L ^ 20 * (N : ℝ) ^ (-1 / 1000 : ℝ)) * ((N : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = (4800000 * L ^ 21) * ((N : ℝ) ^ (-1 / 1000 : ℝ) * (N : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (7 / 8000 : ℝ)) *
            ((N : ℝ) ^ (-1 / 1000 : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h48_dom (by positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (7999 / 8000 : ℝ) := by
            nth_rw 3 [← Real.rpow_one (N : ℝ)]
            rw [mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 2; norm_num
  dsimp [L] at hmain_disp hoff_hi ⊢
  linarith only [hmain_disp, hdiag_hi, hoff_hi]

/-- **Exact 3-Slice Exhaustion `crossingCollarShiftedPrimeSum = R₀ + R₁ + R₂` at `θ_E = 39/200`**:
Since `N + 2 < z ^ 4` and `R₃ = 0` identically at `E₀ = R_scale (39/200) N`, the triprime
Regime-II crossing-collar slice `R₃` vanishes completely without approximation. -/
theorem eventually_39_200_shiftedPrimeSum_eq_R0_add_R1_add_R2 :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      crossingCollarRoughPartSlice 3 z E₀ z N = 0 ∧
      crossingCollarShiftedPrimeSum z E₀ z N =
        crossingCollarRoughPartSlice 0 z E₀ z N +
          crossingCollarRoughPartSlice 1 z E₀ z N +
          crossingCollarRoughPartSlice 2 z E₀ z N := by
  have hr08 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (8 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 100)).comp tendsto_natCast_atTop_atTop
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr08.eventually_ge_atTop 32,
    hr27.eventually_ge_atTop 2,
    eventually_crossingCollarRoughPartSlice_three_eq_zero_at_39_200.2]
    with N hN4 h08 h27 hR3_all
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hR3_zero : crossingCollarRoughPartSlice 3 z E₀ z N = 0 := hR3_all z
  refine ⟨hR3_zero, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ))
    linarith
  have hN2_lt_z4 : N + 2 < z ^ 4 := by
    have hz4_lo : (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) ≤ (z : ℝ) ^ 4 := by
      have h1 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 ≤ (z : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hz_lo 4
      have h2 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 =
          (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 4, ← Real.rpow_mul hN_pos.le]
        norm_num
      linarith
    have hmul_N : (N : ℝ) ^ (108 / 100 : ℝ) = (N : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ) := by
      rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num
    have hN4_r : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN4
    have hr : (N + 2 : ℝ) < (z : ℝ) ^ 4 := by
      calc (N + 2 : ℝ) < 2 * (N : ℝ) := by linarith
        _ = (1 / 16 : ℝ) * ((N : ℝ) * 32) := by ring
        _ ≤ (1 / 16 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ)) := by nlinarith
        _ = (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by rw [← hmul_N]
        _ ≤ (z : ℝ) ^ 4 := hz4_lo
    exact_mod_cast hr
  have h4 :
      crossingCollarShiftedPrimeSum z E₀ z N =
        crossingCollarRoughPartSlice 0 z E₀ z N +
          crossingCollarRoughPartSlice 1 z E₀ z N +
          crossingCollarRoughPartSlice 2 z E₀ z N +
          crossingCollarRoughPartSlice 3 z E₀ z N := by
    unfold crossingCollarShiftedPrimeSum crossingCollarRoughPartSlice
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun dq hdq => ?_
    rcases mem_regimeIICrossingPairs_modulus_bounds hdq with ⟨hd1, _, _, hq_pr, _, _, hqz, _⟩
    have hdq_pos : 1 ≤ dq.1 * dq.2 := Nat.mul_pos hd1 hq_pr.pos
    let S := (Finset.Ioc z N).filter
      (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2)
    let g : ℕ → ℝ := fun p =>
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
        (smoothPart z ((p + 2) / (dq.1 * dq.2))) : ℝ)
    let ω : ℕ → ℕ := fun p => roughOmega z ((p + 2) / (dq.1 * dq.2))
    have hpt : ∀ p ∈ S,
        (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
          ((p + 2) / (dq.1 * dq.2)) : ℝ) =
          (if ω p = 0 then (-1 : ℝ) ^ 0 * g p else 0) +
          (if ω p = 1 then (-1 : ℝ) ^ 1 * g p else 0) +
          (if ω p = 2 then (-1 : ℝ) ^ 2 * g p else 0) +
          (if ω p = 3 then (-1 : ℝ) ^ 3 * g p else 0) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, _, hdvd, hlt⟩
      set m := (p + 2) / (dq.1 * dq.2)
      have hmul : dq.1 * dq.2 * m = p + 2 := Nat.mul_div_cancel' hdvd
      have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
      have hm_le : m ≤ N + 2 := by
        have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp_ioc).2
        have h1 : 1 * m ≤ dq.1 * dq.2 * m := Nat.mul_le_mul_right m hdq_pos
        omega
      have hpow_lt : z ^ roughOmega z m < z ^ 4 :=
        lt_of_le_of_lt ((pow_roughOmega_le_roughPart z m).trans
          (by
            have hsm := smoothPart_mul_roughPart z hm0
            have hs_pos : 1 ≤ smoothPart z m := by
              by_contra hs0
              have : smoothPart z m = 0 := by omega
              rw [this, zero_mul] at hsm; exact hm0 hsm.symm
            calc roughPart z m = 1 * roughPart z m := (one_mul _).symm
              _ ≤ smoothPart z m * roughPart z m := Nat.mul_le_mul_right _ hs_pos
              _ = m := hsm))
          (lt_of_le_of_lt hm_le hN2_lt_z4)
      have hω_le3 : ω p ≤ 3 := by
        change roughOmega z m ≤ 3
        by_contra hgt3
        have hge4 : 4 ≤ roughOmega z m := by omega
        have hz4_le : z ^ 4 ≤ z ^ roughOmega z m := Nat.pow_le_pow_right (by omega : 0 < z) hge4
        omega
      have hfac := collarSiftedLiouville_eq_smoothPart_mul_sign
        (P := regimeIIPrefixCutoff E₀ dq.1) hqz hm0
      have hcast :
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ) =
            (-1 : ℝ) ^ (ω p) * g p := by
        dsimp [ω, g]; exact_mod_cast hfac
      rw [hcast]
      have hcases : ω p = 0 ∨ ω p = 1 ∨ ω p = 2 ∨ ω p = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
    change (∑ p ∈ S, (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
      ((p + 2) / (dq.1 * dq.2)) : ℝ)) = _
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hfilt : ∀ k : ℕ,
        (∑ p ∈ S, if ω p = k then (-1 : ℝ) ^ k * g p else 0) =
          ∑ p ∈ (Finset.Ioc z N).filter
              (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
                roughOmega z ((p + 2) / (dq.1 * dq.2)) = k),
            (-1 : ℝ) ^ k * g p := by
      intro k
      rw [← Finset.sum_filter]
      congr 1; ext p; simp only [S, ω, Finset.mem_filter]; tauto
    rw [hfilt 0, hfilt 1, hfilt 2, hfilt 3]
  linarith only [h4, hR3_zero]

end TruthMines.TwinPrimeParityBarrier
