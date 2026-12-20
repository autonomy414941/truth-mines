module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.YangMills4DMassGap.PositiveLyapunovAndArbitraryDensityPatchShellBridge

/-!
# Perron–Schur Positive-Vector Matrix Criteria (`164713Z` §2), Reversible Feynman–Kac Occupation Bounds (`172419Z` §2), and Volume-Free Two-Box Marginal Comparison for `(U)` (`163334Z` §2)

Formalizes three complementary non-perturbative and UV-comparison bridges closing structural
reduction gaps on **both** open inputs `(J)` (`HasJointPatchShellCoercivity`) and `(U)`
(`osCorrelator` lower bound on `smoothedMarginalRankWitness`) in `#504`:

1. **Two-Sided Perron–Schur Diagonal-Scaling Sum-of-Squares Certificate & Pairwise Residual Cosine
   Coercivity for `(J)` (`164713Z` §§1–2, `172419Z` §3)**
   (`perronSchur_quadratic_eq_sum_squares`,
   `perronSchur_quadratic_nonneg_of_pos_residuals`,
   `perronSchur_quadratic_neg_of_neg_residuals`,
   `rad6WeightW_pos_of_le_five`,
   `activePatchBlockFinset`,
   `hasJointPatchShellCoercivity_of_perronSchur_certificate`,
   `hasCenteredGaugeInvariantSlabCovarianceDecay_of_perronSchur_certificate`):
   - Proves the exact algebraic Perron–Schur sum-of-squares identity without numerical eigensolver
     hypotheses: for any finite index set `S`, diagonal `D_i`, symmetric matrix `R_{ij}`, and
     strictly positive test vector `v_i > 0`,
     `∑_i D_i x_i² - ∑_{i, j} R_{ij} x_i x_j = ∑_i (D_i v_i - ∑_j R_{ij} v_j) (x_i² / v_i) + (1/2) ∑_{i, j} R_{ij} v_i v_j (x_i / v_i - x_j / v_j)²`;
   - Formalizes both directions of `164713Z` §2's rational sign-enclosure method: strictly non-negative
     row residuals prove positive semi-definiteness across all nonlinear observables `f`, while
     strictly negative row residuals certify a strictly negative Rayleigh witness at `x = v`;
   - Connects off-diagonal block conditional-residual correlation bounds
     `P_{R_z}((Q_i f)(Q_j f)) ≥ -R_{ij} √(P_{R_z}((Q_i f)²)) √(P_{R_z}((Q_j f)²))` on the `4,651`
     active blocks `r(i - z) ≤ 5` (together with any non-negative shell mixed-energy diagonal lift
     `σ_i ≥ 0`) directly to `HasJointPatchShellCoercivity N L k β θ` and 4D bulk slab exponential
     covariance decay.

2. **Reversible Sub-Markov `L^∞ → L²` Feynman–Kac Semigroup Contraction & Certified Occupation
   Chord Lower Bound (`172419Z` §2 Criterion 2)**
   (`IsWilsonSubMarkovSymmetric`,
   `isWilsonSubMarkovSymmetric_regionGibbsProject`,
   `IsWilsonSubMarkovSymmetric.potentialSandwich`,
   `IsWilsonSubMarkovSymmetric.comp`,
   `IsWilsonSubMarkovSymmetric.iterate`,
   `IsWilsonSubMarkovSymmetric.l2_sq_le_of_sup_one_le`,
   `IsWilsonSubMarkovSymmetric.dirichlet_ge_of_sup_one_le`,
   `exp_neg_le_chord_on_interval`,
   `occupationChordLowerBound`,
   `occupationChordLowerBound_three_quarter_gt`):
   - Proves that every reversible positivity-preserving sub-Markov operator `T` satisfying pointwise
     Cauchy–Schwarz `(T f)² ≤ (T 1) · T(f²)` (including conditional Gibbs projections, potential-killed
     sandwiches `q · T(q · -)` for `0 ≤ q ≤ 1`, and `n`-step discrete Feynman–Kac iterates `T^[n]`)
     obeys `𝔼_β[(T f)²] ≤ ρ² 𝔼_β[f²]` and `𝔼_β[f (f - T f)] ≥ (1 - ρ) 𝔼_β[f²]` whenever `T 1 ≤ ρ`;
   - Proves the convex exponential chord bound `exp(-x) ≤ 1 - ((1 - exp(-M)) / M) x` on `[0, M]`
     and certifies `172419Z` §2's exact radius-6 occupation benchmark at `T = 3`, `τ = 1 / 4`,
     `m_3 ≥ 75 / 1000`:
     `57 / 1000 < 5743 / 100000 < -(1 / 3) * log (1 - ((1 - exp(-3 / 4)) / (1 / 4)) * (75 / 1000))`.

3. **Analytic Lower-Bound, `L¹` Observable-Approximation, Volume-Free Two-Box Marginal Comparison,
   and Threshold Concordance Bridge for `(U)` (`163334Z` §2)**
   (`osCorrelator_smoothedMarginalRankWitness_eq_expectation`,
   `abs_smoothedMarginalRankWitness_le_sqrt_three`,
   `abs_smoothedMarginalRankWitness_sub_le`,
   `abs_osCorrelator_smoothedMarginalRankWitness_sub_le_of_l1`,
   `osCorrelator_smoothedMarginalRankWitness_ge_of_approx_observable`,
   `weightedGlobalExpectation`,
   `weightedSmoothedMarginalRankWitness`,
   `weightedReflectedShiftedCorrelator`,
   `osCorrelator_smoothedMarginalRankWitness_ge_of_twoBox_marginal_tv`,
   `osCorrelator_smoothedMarginalRankWitness_ge_of_threshold_concordance`,
   `exists_continuum_osQuotient_massGap_of_perronSchur_and_twoBoxComparison`):
   - Proves `|F_ε(U)| ≤ √3` and global Lipschitz continuity `|F_ε(U₁) - F_ε(U₂)| ≤ (√3 / ε) |Y(U₁) - Y(U₂)|`,
     reducing `osCorrelator` on `smoothedMarginalRankWitness` identically to the centered product
     expectation `𝔼_β[F_ε(Θ U) F_ε(T_τ U)]`;
   - Establishes `L¹` observable-perturbation transfer with explicit constant `12 / ε`, **4D-volume-free
     two-box marginal total-variation transfer** (`≥ C_{ε, W}(τ) - 9 δ_2box` depending ONLY on
     expectations of bounded functions localized on the single/double open-box link supports),
     intrinsic median/threshold quadrant concordance lower bounds, and the upgraded two-scale
     continuum OS Hilbert space master theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Filter Topology

/-! ## Section 1: Two-Sided Perron–Schur Diagonal-Scaling Sum-of-Squares Certificate (`164713Z` §2) -/

/-- **Exact Perron–Schur Diagonal-Scaling Sum-of-Squares Identity (`164713Z` §2)**:
For any finite index set `S`, diagonal coefficients `D : ι → ℝ`, symmetric matrix `R : ι → ι → ℝ`
on `S`, and strictly positive test vector `v : ι → ℝ` (`∀ i ∈ S, 0 < v i`), every real vector
`x : ι → ℝ` satisfies
`(∑_{i ∈ S} D_i x_i²) - ∑_{i ∈ S} ∑_{j ∈ S} R_{ij} x_i x_j`
`= ∑_{i ∈ S} (D_i v_i - ∑_{j ∈ S} R_{ij} v_j) (x_i² / v_i) + (1 / 2) ∑_{i ∈ S} ∑_{j ∈ S} R_{ij} v_i v_j (x_i / v_i - x_j / v_j)²`.
No eigensolver approximation or spectral decomposition is required. -/
theorem perronSchur_quadratic_eq_sum_squares
    {ι : Type*} (S : Finset ι) (D : ι → ℝ) (R : ι → ι → ℝ)
    (hR_symm : ∀ i ∈ S, ∀ j ∈ S, R i j = R j i)
    (v : ι → ℝ) (hv_pos : ∀ i ∈ S, 0 < v i) (x : ι → ℝ) :
    (∑ i ∈ S, D i * (x i) ^ 2) - (∑ i ∈ S, ∑ j ∈ S, R i j * x i * x j) =
      (∑ i ∈ S, (D i * v i - ∑ j ∈ S, R i j * v j) * ((x i) ^ 2 / v i)) +
        ((1 : ℝ) / 2) *
          ∑ i ∈ S, ∑ j ∈ S, R i j * v i * v j * (x i / v i - x j / v j) ^ 2 := by
  have hterm :
      ∀ i ∈ S, ∀ j ∈ S,
        R i j * v i * v j * (x i / v i - x j / v j) ^ 2 =
          R i j * v j * ((x i) ^ 2 / v i) - (2 : ℝ) * (R i j * x i * x j) +
            R i j * v i * ((x j) ^ 2 / v j) := by
    intro i hi j hj
    have hvi : v i ≠ 0 := ne_of_gt (hv_pos i hi)
    have hvj : v j ≠ 0 := ne_of_gt (hv_pos j hj)
    field_simp [hvi, hvj]
    ring
  have hsq_expand :
      (∑ i ∈ S, ∑ j ∈ S, R i j * v i * v j * (x i / v i - x j / v j) ^ 2) =
        (∑ i ∈ S, ∑ j ∈ S, R i j * v j * ((x i) ^ 2 / v i)) -
          (2 : ℝ) * (∑ i ∈ S, ∑ j ∈ S, R i j * x i * x j) +
          (∑ i ∈ S, ∑ j ∈ S, R i j * v i * ((x j) ^ 2 / v j)) := by
    have hcongr :
        (∑ i ∈ S, ∑ j ∈ S, R i j * v i * v j * (x i / v i - x j / v j) ^ 2) =
          ∑ i ∈ S, ∑ j ∈ S,
            (R i j * v j * ((x i) ^ 2 / v i) - (2 : ℝ) * (R i j * x i * x j) +
              R i j * v i * ((x j) ^ 2 / v j)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      exact Finset.sum_congr rfl fun j hj => hterm i hi j hj
    rw [hcongr]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap :
      (∑ i ∈ S, ∑ j ∈ S, R i j * v i * ((x j) ^ 2 / v j)) =
        ∑ i ∈ S, ∑ j ∈ S, R i j * v j * ((x i) ^ 2 / v i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hR_symm i hi j hj]
  have hrow_factor :
      (∑ i ∈ S, ∑ j ∈ S, R i j * v j * ((x i) ^ 2 / v i)) =
        ∑ i ∈ S, (∑ j ∈ S, R i j * v j) * ((x i) ^ 2 / v i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  have hfirst_expand :
      (∑ i ∈ S, (D i * v i - ∑ j ∈ S, R i j * v j) * ((x i) ^ 2 / v i)) =
        (∑ i ∈ S, D i * (x i) ^ 2) -
          ∑ i ∈ S, (∑ j ∈ S, R i j * v j) * ((x i) ^ 2 / v i) := by
    have hpt :
        ∀ i ∈ S,
          (D i * v i - ∑ j ∈ S, R i j * v j) * ((x i) ^ 2 / v i) =
            D i * (x i) ^ 2 - (∑ j ∈ S, R i j * v j) * ((x i) ^ 2 / v i) := by
      intro i hi
      have hvi : v i ≠ 0 := ne_of_gt (hv_pos i hi)
      rw [sub_mul]
      congr 1
      field_simp [hvi]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
  rw [hsq_expand, hswap, hrow_factor, hfirst_expand]
  ring

/-- **Lower Sign-Enclosure Direction (`164713Z` §2)**:
If `R_{ij} ≥ 0` is symmetric on `S` and `v_i > 0` has non-negative row residuals
`0 ≤ D_i v_i - ∑_{j ∈ S} R_{ij} v_j` for all `i ∈ S`, then
`∑_{i ∈ S} ∑_{j ∈ S} R_{ij} x_i x_j ≤ ∑_{i ∈ S} D_i x_i²` for every `x : ι → ℝ`. -/
theorem perronSchur_quadratic_nonneg_of_pos_residuals
    {ι : Type*} (S : Finset ι) (D : ι → ℝ) (R : ι → ι → ℝ)
    (hR_symm : ∀ i ∈ S, ∀ j ∈ S, R i j = R j i)
    (hR_nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ R i j)
    (v : ι → ℝ) (hv_pos : ∀ i ∈ S, 0 < v i)
    (hres : ∀ i ∈ S, 0 ≤ D i * v i - ∑ j ∈ S, R i j * v j)
    (x : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, R i j * x i * x j) ≤ ∑ i ∈ S, D i * (x i) ^ 2 := by
  suffices h0 : 0 ≤ (∑ i ∈ S, D i * (x i) ^ 2) - (∑ i ∈ S, ∑ j ∈ S, R i j * x i * x j) by
    linarith
  rw [perronSchur_quadratic_eq_sum_squares S D R hR_symm v hv_pos x]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i hi => ?_
    exact mul_nonneg (hres i hi) (div_nonneg (sq_nonneg _) (le_of_lt (hv_pos i hi)))
  · refine mul_nonneg (by norm_num) ?_
    refine Finset.sum_nonneg fun i hi => ?_
    refine Finset.sum_nonneg fun j hj => ?_
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (hR_nn i hi j hj) (le_of_lt (hv_pos i hi)))
        (le_of_lt (hv_pos j hj)))
      (sq_nonneg _)

/-- **Upper Sign-Enclosure / Negative-Witness Direction (`164713Z` §2)**:
If `S` is nonempty and `v_i > 0` has strictly negative row residuals
`D_i v_i - ∑_{j ∈ S} R_{ij} v_j < 0` on `S`, then evaluating at `x = v` yields a strictly negative
quadratic form `(∑_{i ∈ S} D_i v_i²) - ∑_{i ∈ S} ∑_{j ∈ S} R_{ij} v_i v_j < 0`. -/
theorem perronSchur_quadratic_neg_of_neg_residuals
    {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (D : ι → ℝ) (R : ι → ι → ℝ)
    (hR_symm : ∀ i ∈ S, ∀ j ∈ S, R i j = R j i)
    (v : ι → ℝ) (hv_pos : ∀ i ∈ S, 0 < v i)
    (hres : ∀ i ∈ S, D i * v i - ∑ j ∈ S, R i j * v j < 0) :
    (∑ i ∈ S, D i * (v i) ^ 2) - (∑ i ∈ S, ∑ j ∈ S, R i j * v i * v j) < 0 := by
  rw [perronSchur_quadratic_eq_sum_squares S D R hR_symm v hv_pos v]
  have hzero_sq :
      ∑ i ∈ S, ∑ j ∈ S, R i j * v i * v j * (v i / v i - v j / v j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    refine Finset.sum_eq_zero fun j hj => ?_
    have hvi : v i ≠ 0 := ne_of_gt (hv_pos i hi)
    have hvj : v j ≠ 0 := ne_of_gt (hv_pos j hj)
    rw [div_self hvi, div_self hvj, sub_self]
    ring
  rw [hzero_sq, mul_zero, add_zero]
  refine Finset.sum_neg (fun i hi => ?_) hS
  have hpos_div : 0 < (v i) ^ 2 / v i := div_pos (sq_pos_of_pos (hv_pos i hi)) (hv_pos i hi)
  exact mul_neg_of_neg_of_pos (hres i hi) hpos_div

/-- Strict positivity of the active radius-6 radial weights `rad6WeightW r` for `r ≤ 5`. -/
theorem rad6WeightW_pos_of_le_five {r : ℕ} (hr : r ≤ 5) : 0 < rad6WeightW r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    unfold rad6WeightW rad6WeightWInt
    norm_num
  | r' + 6 => omega

/-- Active radius-5 block center subset `B_5(z) = {i ∈ BlockGrid4D k : gridRangeDist (i - z) ≤ 5}`
(`4,651` blocks when `k μ ≥ 11`). -/
noncomputable def activePatchBlockFinset {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (z : BlockGrid4D k) : Finset (BlockGrid4D k) := by
  classical
  exact Finset.univ.filter (fun i : BlockGrid4D k => gridRangeDist (i - z) ≤ 5)

/-- **Perron–Schur Pairwise Residual-Cosine Coercivity Theorem for `(J)` (`164713Z` §§1–2)**:
Suppose for every center `z ∈ BlockGrid4D k` and exterior configuration `U` there exist:
- a symmetric non-negative off-diagonal pairwise residual correlation bound `R z U : BlockGrid4D k → BlockGrid4D k → ℝ`
  with `R z U i i = 0` such that for every continuous gauge-invariant `f` and `i ≠ j` in `B_5(z)`,
  `P_{R_z}((Q_i f)(Q_j f))(U) ≥ -R_{ij} √(P_{R_z}((Q_i f)²)(U)) √(P_{R_z}((Q_j f)²)(U))`;
- non-negative shell diagonal lifts `σ z U : BlockGrid4D k → ℝ` (`σ_i ≥ 0`) lower-bounding the
  radius-6 shell mixed term `(5922871 / 8682000) P_{R_z}(patchShellMixedQuad)(U) ≥ ∑_{i ∈ B_5(z)} σ_i w_i² P_{R_z}((Q_i f)²)(U)`;
- and a strictly positive test vector `v z U : BlockGrid4D k → ℝ` (`v_i > 0` on `B_5(z)`) satisfying
  the rational/real Perron–Schur row-residual inequalities
  `0 ≤ (1 + 1 / (1000 w_i) + σ_i - θ y_i / w_i²) v_i - ∑_{j ∈ B_5(z)} R_{ij} v_j`.
Then `HasJointPatchShellCoercivity N L k β θ` holds across all nonlinear continuous gauge-invariant
observables `f : GaugeConfig N L → ℝ`. -/
theorem hasJointPatchShellCoercivity_of_perronSchur_certificate
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β θ : ℝ}
    (R : BlockGrid4D k → GaugeConfig N L → BlockGrid4D k → BlockGrid4D k → ℝ)
    (σ : BlockGrid4D k → GaugeConfig N L → BlockGrid4D k → ℝ)
    (v : BlockGrid4D k → GaugeConfig N L → BlockGrid4D k → ℝ)
    (hR_symm : ∀ z U, ∀ i ∈ activePatchBlockFinset z, ∀ j ∈ activePatchBlockFinset z,
      R z U i j = R z U j i)
    (hR_nn : ∀ z U, ∀ i ∈ activePatchBlockFinset z, ∀ j ∈ activePatchBlockFinset z,
      0 ≤ R z U i j)
    (hR_diag : ∀ z U, ∀ i ∈ activePatchBlockFinset z, R z U i i = 0)
    (hv_pos : ∀ z U, ∀ i ∈ activePatchBlockFinset z, 0 < v z U i)
    (hrow : ∀ z U, ∀ i ∈ activePatchBlockFinset z,
      0 ≤
        ((1 : ℝ) +
          ((1 : ℝ) / 1000) / rad6WeightW (gridRangeDist (i - z)) +
          σ z U i -
          θ * (rad6WeightY (gridRangeDist (i - z)) /
            (rad6WeightW (gridRangeDist (i - z))) ^ 2)) * v z U i -
          ∑ j ∈ activePatchBlockFinset z, R z U i j * v z U j)
    (hcos : ∀ (f : GaugeConfig N L → ℝ), Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      ∀ z U, ∀ i ∈ activePatchBlockFinset z, ∀ j ∈ activePatchBlockFinset z, i ≠ j →
        -(R z U i j *
            Real.sqrt
              (regionGibbsProject (patchShellLinks L k z) β
                (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U) *
            Real.sqrt
              (regionGibbsProject (patchShellLinks L k z) β
                (fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β f U') ^ 2) U)) ≤
          regionGibbsProject (patchShellLinks L k z) β
            (fun U' =>
              regionGibbsResidual (overlapBlockLinks L k i) β f U' *
                regionGibbsResidual (overlapBlockLinks L k j) β f U') U)
    (hmix : ∀ (f : GaugeConfig N L → ℝ), Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      ∀ z U,
        (∑ i ∈ activePatchBlockFinset z,
          σ z U i * (rad6WeightW (gridRangeDist (i - z))) ^ 2 *
            regionGibbsProject (patchShellLinks L k z) β
              (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U) ≤
          ((5922871 : ℝ) / 8682000) *
            regionGibbsProject (patchShellLinks L k z) β (patchShellMixedQuad L k β z f) U) :
    HasJointPatchShellCoercivity N L k β θ := by
  classical
  intro f hf hfg z U
  let S := activePatchBlockFinset z
  let Rz := patchShellLinks L k z
  let qSq : BlockGrid4D k → ℝ := fun i =>
    regionGibbsProject Rz β
      (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U
  have hqSq_nn : ∀ i, 0 ≤ qSq i := fun i =>
    regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
  let x : BlockGrid4D k → ℝ := fun i =>
    rad6WeightW (gridRangeDist (i - z)) * Real.sqrt (qSq i)
  have hx_nn : ∀ i, 0 ≤ x i := fun i =>
    mul_nonneg (rad6WeightW_nonneg _) (Real.sqrt_nonneg _)
  have hx_sq : ∀ i, (x i) ^ 2 = (rad6WeightW (gridRangeDist (i - z))) ^ 2 * qSq i := by
    intro i
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt (hqSq_nn i)]
  have hw_pos : ∀ i ∈ S, 0 < rad6WeightW (gridRangeDist (i - z)) := by
    intro i hi
    exact rad6WeightW_pos_of_le_five (Finset.mem_filter.mp hi).2
  -- Restrict `patchOpX`, `patchQuadX`, and `patchQuadY` to `S = activePatchBlockFinset z`
  have hX_restrict : ∀ U',
      patchOpX L k β z f U' =
        ∑ i ∈ S,
          rad6WeightW (gridRangeDist (i - z)) *
            regionGibbsResidual (overlapBlockLinks L k i) β f U' := by
    intro U'
    unfold patchOpX
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi_not => ?_
    have hgt : 6 ≤ gridRangeDist (i - z) := by
      have hnot : ¬ gridRangeDist (i - z) ≤ 5 := fun hle =>
        hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      omega
    rw [rad6WeightW_eq_zero_of_ge_six hgt, zero_mul]
  have hQuadX_restrict : ∀ U',
      patchQuadX L k β z f U' =
        ∑ i ∈ S,
          rad6WeightW (gridRangeDist (i - z)) *
            (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2 := by
    intro U'
    unfold patchQuadX
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi_not => ?_
    have hgt : 6 ≤ gridRangeDist (i - z) := by
      have hnot : ¬ gridRangeDist (i - z) ≤ 5 := fun hle =>
        hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      omega
    rw [rad6WeightW_eq_zero_of_ge_six hgt, zero_mul]
  have hQuadY_restrict : ∀ U',
      patchQuadY L k β z f U' =
        ∑ i ∈ S,
          rad6WeightY (gridRangeDist (i - z)) *
            (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2 := by
    intro U'
    unfold patchQuadY
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi_not => ?_
    have hgt : 5 ≤ gridRangeDist (i - z) := by
      have hnot : ¬ gridRangeDist (i - z) ≤ 5 := fun hle =>
        hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      omega
    rw [rad6WeightY_eq_zero_of_ge_five hgt, zero_mul]
  -- Evaluate `P_{R_z}(patchQuadX)` and `P_{R_z}(patchQuadY)` in terms of `(x i)²`
  have hPX_eq :
      regionGibbsProject Rz β (patchQuadX L k β z f) U =
        ∑ i ∈ S, ((1 : ℝ) / rad6WeightW (gridRangeDist (i - z))) * (x i) ^ 2 := by
    have hfun : patchQuadX L k β z f =
        fun U' => ∑ i ∈ S,
          rad6WeightW (gridRangeDist (i - z)) *
            (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2 :=
      funext hQuadX_restrict
    rw [hfun, regionGibbsProject_finsetSum Rz β S
      (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
      (fun i _ => continuous_const.mul
        ((continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf).pow 2)) U]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [regionGibbsProject_const_mul Rz β (rad6WeightW (gridRangeDist (i - z)))
      (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U]
    have hwi : rad6WeightW (gridRangeDist (i - z)) ≠ 0 := ne_of_gt (hw_pos i hi)
    change rad6WeightW (gridRangeDist (i - z)) * qSq i =
      ((1 : ℝ) / rad6WeightW (gridRangeDist (i - z))) * (x i) ^ 2
    rw [hx_sq i]
    field_simp [hwi]
  have hPY_eq :
      regionGibbsProject Rz β (patchQuadY L k β z f) U =
        ∑ i ∈ S,
          (rad6WeightY (gridRangeDist (i - z)) /
            (rad6WeightW (gridRangeDist (i - z))) ^ 2) * (x i) ^ 2 := by
    have hfun : patchQuadY L k β z f =
        fun U' => ∑ i ∈ S,
          rad6WeightY (gridRangeDist (i - z)) *
            (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2 :=
      funext hQuadY_restrict
    rw [hfun, regionGibbsProject_finsetSum Rz β S
      (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
        (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
      (fun i _ => continuous_const.mul
        ((continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf).pow 2)) U]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [regionGibbsProject_const_mul Rz β (rad6WeightY (gridRangeDist (i - z)))
      (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U]
    have hwi : rad6WeightW (gridRangeDist (i - z)) ≠ 0 := ne_of_gt (hw_pos i hi)
    change rad6WeightY (gridRangeDist (i - z)) * qSq i =
      (rad6WeightY (gridRangeDist (i - z)) /
        (rad6WeightW (gridRangeDist (i - z))) ^ 2) * (x i) ^ 2
    rw [hx_sq i]
    field_simp [hwi]
  -- Expand `P_{R_z}((patchOpX)²) ≥ ∑_{i ∈ S} (x i)² - ∑_{i ∈ S} ∑_{j ∈ S} R_{ij} x_i x_j`
  have hX2_ge :
      (∑ i ∈ S, (x i) ^ 2) - (∑ i ∈ S, ∑ j ∈ S, R z U i j * x i * x j) ≤
        regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U := by
    have hfun :
        (fun U' => (patchOpX L k β z f U') ^ 2) =
          fun U' =>
            ∑ i ∈ S, ∑ j ∈ S,
              (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
                (regionGibbsResidual (overlapBlockLinks L k i) β f U' *
                  regionGibbsResidual (overlapBlockLinks L k j) β f U') := by
      funext U'
      rw [hX_restrict U', sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfun, regionGibbsProject_finsetSum Rz β S
      (fun i U' => ∑ j ∈ S,
        (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
          (regionGibbsResidual (overlapBlockLinks L k i) β f U' *
            regionGibbsResidual (overlapBlockLinks L k j) β f U'))
      (fun i _ => continuous_finsetSum S fun j _ =>
        continuous_const.mul
          ((continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf).mul
            (continuous_regionGibbsResidual (overlapBlockLinks L k j) β hf))) U]
    have hinner :
        ∀ i ∈ S,
          regionGibbsProject Rz β
            (fun U' => ∑ j ∈ S,
              (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
                (regionGibbsResidual (overlapBlockLinks L k i) β f U' *
                  regionGibbsResidual (overlapBlockLinks L k j) β f U')) U =
            ∑ j ∈ S,
              (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
                regionGibbsProject Rz β
                  (fun U' =>
                    regionGibbsResidual (overlapBlockLinks L k i) β f U' *
                      regionGibbsResidual (overlapBlockLinks L k j) β f U') U := by
      intro i _
      rw [regionGibbsProject_finsetSum Rz β S
        (fun j U' => (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
          (regionGibbsResidual (overlapBlockLinks L k i) β f U' *
            regionGibbsResidual (overlapBlockLinks L k j) β f U'))
        (fun j _ => continuous_const.mul
          ((continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf).mul
            (continuous_regionGibbsResidual (overlapBlockLinks L k j) β hf))) U]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact regionGibbsProject_const_mul Rz β
        (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z)))
        (fun U' => regionGibbsResidual (overlapBlockLinks L k i) β f U' *
          regionGibbsResidual (overlapBlockLinks L k j) β f U') U
    rw [Finset.sum_congr rfl hinner]
    have hdiag_split :
        (∑ i ∈ S, (x i) ^ 2) - (∑ i ∈ S, ∑ j ∈ S, R z U i j * x i * x j) =
          ∑ i ∈ S, ∑ j ∈ S,
            ((if j = i then (x i) ^ 2 else 0) - R z U i j * x i * x j) := by
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_ite_eq' S i (fun _ => (x i) ^ 2)]
      simp only [hi, ↓reduceIte]
    rw [hdiag_split]
    refine Finset.sum_le_sum fun i hi => ?_
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, hR_diag z U j hj, zero_mul, sub_zero, hx_sq j]
      have hsq_eq :
          (fun U' =>
            regionGibbsResidual (overlapBlockLinks L k j) β f U' *
              regionGibbsResidual (overlapBlockLinks L k j) β f U') =
            fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β f U') ^ 2 := by
        funext U'; ring
      rw [hsq_eq]
      exact le_of_eq (by dsimp [qSq]; ring)
    · simp only [hji, ↓reduceIte, zero_sub]
      have hij : i ≠ j := fun h => hji h.symm
      have hpair := hcos f hf hfg z U i hi j hj hij
      have hw_nn : 0 ≤ rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z)) :=
        mul_nonneg (rad6WeightW_nonneg _) (rad6WeightW_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hpair hw_nn
      have hlhs_eq :
          -(R z U i j * x i * x j) =
            (rad6WeightW (gridRangeDist (i - z)) * rad6WeightW (gridRangeDist (j - z))) *
              (-(R z U i j * Real.sqrt (qSq i) * Real.sqrt (qSq j))) := by
        dsimp [x]; ring
      rw [hlhs_eq]
      exact hmul
  -- Combine all four pieces and invoke `perronSchur_quadratic_nonneg_of_pos_residuals`
  have hRHS_split :
      regionGibbsProject Rz β
        (fun U' =>
          (patchOpX L k β z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U =
        regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
          ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U +
          ((5922871 : ℝ) / 8682000) *
            regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    let cEta : ℝ := (1 : ℝ) / 1000
    let cL : ℝ := (5922871 : ℝ) / 8682000
    have hc1 : Continuous (fun U' => (patchOpX L k β z f U') ^ 2) :=
      (continuous_patchOpX L k β z hf).pow 2
    have hc2 : Continuous (fun U' => cEta * patchQuadX L k β z f U') :=
      continuous_const.mul (continuous_patchQuadX L k β z hf)
    have hc3 : Continuous (fun U' => cL * patchShellMixedQuad L k β z f U') :=
      continuous_const.mul (continuous_patchShellMixedQuad L k β z hf)
    change regionGibbsProject Rz β
        (fun U' =>
          ((patchOpX L k β z f U') ^ 2 + cEta * patchQuadX L k β z f U') +
            cL * patchShellMixedQuad L k β z f U') U =
      regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
        cEta * regionGibbsProject Rz β (patchQuadX L k β z f) U +
        cL * regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U
    rw [regionGibbsProject_add Rz β
      (f := fun U' => (patchOpX L k β z f U') ^ 2 + cEta * patchQuadX L k β z f U')
      (g := fun U' => cL * patchShellMixedQuad L k β z f U')
      (hc1.add hc2) hc3 U,
      regionGibbsProject_add Rz β
        (f := fun U' => (patchOpX L k β z f U') ^ 2)
        (g := fun U' => cEta * patchQuadX L k β z f U') hc1 hc2 U,
      regionGibbsProject_const_mul Rz β cEta (patchQuadX L k β z f) U,
      regionGibbsProject_const_mul Rz β cL (patchShellMixedQuad L k β z f) U]
  rw [hRHS_split, hPX_eq, hPY_eq]
  have hmix_x :
      (∑ i ∈ S, σ z U i * (x i) ^ 2) ≤
        ((5922871 : ℝ) / 8682000) *
          regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    refine le_trans ?_ (hmix f hf hfg z U)
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [hx_sq i]; ring
  let D : BlockGrid4D k → ℝ := fun i =>
    (1 : ℝ) +
      ((1 : ℝ) / 1000) / rad6WeightW (gridRangeDist (i - z)) +
      σ z U i -
      θ * (rad6WeightY (gridRangeDist (i - z)) /
        (rad6WeightW (gridRangeDist (i - z))) ^ 2)
  have hps :
      (∑ i ∈ S, ∑ j ∈ S, R z U i j * x i * x j) ≤ ∑ i ∈ S, D i * (x i) ^ 2 :=
    perronSchur_quadratic_nonneg_of_pos_residuals S D (R z U)
      (hR_symm z U) (hR_nn z U) (v z U) (hv_pos z U) (hrow z U) x
  have hD_expand :
      ∑ i ∈ S, D i * (x i) ^ 2 =
        (∑ i ∈ S, (x i) ^ 2) +
          ((1 : ℝ) / 1000) *
            (∑ i ∈ S, ((1 : ℝ) / rad6WeightW (gridRangeDist (i - z))) * (x i) ^ 2) +
          (∑ i ∈ S, σ z U i * (x i) ^ 2) -
          θ *
            (∑ i ∈ S,
              (rad6WeightY (gridRangeDist (i - z)) /
                (rad6WeightW (gridRangeDist (i - z))) ^ 2) * (x i) ^ 2) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [D]
    ring
  linarith

/-- **4D Bulk Slab Exponential Covariance Decay from a Perron–Schur Pairwise Residual Certificate**:
At target threshold `θ = 57 / 1000`, a Perron–Schur positive-vector certificate on `B_5(z)` yields
`HasCenteredGaugeInvariantSlabCovarianceDecay` with contraction factor
`jointPatchShellCollarContraction (57 / 1000) < 1`. -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_perronSchur_certificate
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {M ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ)
    (hsep : 9 * L 0 < 5 * k 0 * ℓ)
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (hscale : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    {β : ℝ}
    (R : BlockGrid4D k → GaugeConfig N L → BlockGrid4D k → BlockGrid4D k → ℝ)
    (σ : BlockGrid4D k → GaugeConfig N L → BlockGrid4D k → ℝ)
    (v : BlockGrid4D k → GaugeConfig N L → BlockGrid4D k → ℝ)
    (hR_symm : ∀ z U, ∀ i ∈ activePatchBlockFinset z, ∀ j ∈ activePatchBlockFinset z,
      R z U i j = R z U j i)
    (hR_nn : ∀ z U, ∀ i ∈ activePatchBlockFinset z, ∀ j ∈ activePatchBlockFinset z,
      0 ≤ R z U i j)
    (hR_diag : ∀ z U, ∀ i ∈ activePatchBlockFinset z, R z U i i = 0)
    (hv_pos : ∀ z U, ∀ i ∈ activePatchBlockFinset z, 0 < v z U i)
    (hrow : ∀ z U, ∀ i ∈ activePatchBlockFinset z,
      0 ≤
        ((1 : ℝ) +
          ((1 : ℝ) / 1000) / rad6WeightW (gridRangeDist (i - z)) +
          σ z U i -
          ((57 : ℝ) / 1000) * (rad6WeightY (gridRangeDist (i - z)) /
            (rad6WeightW (gridRangeDist (i - z))) ^ 2)) * v z U i -
          ∑ j ∈ activePatchBlockFinset z, R z U i j * v z U j)
    (hcos : ∀ (f : GaugeConfig N L → ℝ), Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      ∀ z U, ∀ i ∈ activePatchBlockFinset z, ∀ j ∈ activePatchBlockFinset z, i ≠ j →
        -(R z U i j *
            Real.sqrt
              (regionGibbsProject (patchShellLinks L k z) β
                (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U) *
            Real.sqrt
              (regionGibbsProject (patchShellLinks L k z) β
                (fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β f U') ^ 2) U)) ≤
          regionGibbsProject (patchShellLinks L k z) β
            (fun U' =>
              regionGibbsResidual (overlapBlockLinks L k i) β f U' *
                regionGibbsResidual (overlapBlockLinks L k j) β f U') U)
    (hmix : ∀ (f : GaugeConfig N L → ℝ), Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      ∀ z U,
        (∑ i ∈ activePatchBlockFinset z,
          σ z U i * (rad6WeightW (gridRangeDist (i - z))) ^ 2 *
            regionGibbsProject (patchShellLinks L k z) β
              (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U) ≤
          ((5922871 : ℝ) / 8682000) *
            regionGibbsProject (patchShellLinks L k z) β (patchShellMixedQuad L k β z f) U) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (jointPatchShellCollarContraction ((57 : ℝ) / 1000)) :=
  hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell
    heven hℓ hsep hk hdvd hscale
    (hasJointPatchShellCoercivity_of_perronSchur_certificate R σ v
      hR_symm hR_nn hR_diag hv_pos hrow hcos hmix)
    jointPatchShellGap_target_pos

/-! ## Section 2: Reversible Sub-Markov `L^∞ → L²` Feynman–Kac Contraction & Certified Occupation Chord Bound (`172419Z` §2 Criterion 2) -/

private theorem wExp_const_m59
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β c : ℝ) :
    wilsonExpectation N L β (fun _ => c) = c := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun _ => c) U₀,
    regionGibbsProject_const Finset.univ β c U₀]

private theorem wExp_const_mul_m59
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β c : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => c * f U) = c * wilsonExpectation N L β f := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => c * f U) U₀,
    regionGibbsProject_const_mul Finset.univ β c f U₀,
    regionGibbsProject_univ_eq_wilsonExpectation β f U₀]

private theorem wExp_add_m59
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U + g U) =
      wilsonExpectation N L β f + wilsonExpectation N L β g := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => f U + g U) U₀,
    regionGibbsProject_add Finset.univ β (f := f) (g := g) hf hg U₀,
    regionGibbsProject_univ_eq_wilsonExpectation β f U₀,
    regionGibbsProject_univ_eq_wilsonExpectation β g U₀]

private theorem wExp_sub_m59
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U - g U) =
      wilsonExpectation N L β f - wilsonExpectation N L β g := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β (fun U => f U - g U) U₀,
    regionGibbsProject_sub Finset.univ β (f := f) (g := g) hf hg U₀,
    regionGibbsProject_univ_eq_wilsonExpectation β f U₀,
    regionGibbsProject_univ_eq_wilsonExpectation β g U₀]

private theorem wExp_mono_m59
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  let U₀ : GaugeConfig N L := fun _ => 1
  rw [← regionGibbsProject_univ_eq_wilsonExpectation β f U₀,
    ← regionGibbsProject_univ_eq_wilsonExpectation β g U₀]
  exact regionGibbsProject_mono Finset.univ β hf hg U₀ (fun _ => hle _)

/-- **Reversible Linear Positivity-Preserving Operator on `L²(μ_β)` (`172419Z` §2 Criterion 2)**:
Packages continuous-function preservation, linearity (`map_add`, `map_const_mul`), positivity
preservation (`f ≥ 0 → T f ≥ 0`), and `wilsonExpectation` symmetry `𝔼_β[f · T g] = 𝔼_β[T f · g]`.
Pointwise two-function Cauchy–Schwarz `(T(u · v))² ≤ T(u²) · T(v²)` and `(T f)² ≤ (T 1) · T(f²)`
follow automatically from linearity and positivity. -/
structure IsWilsonSubMarkovSymmetric
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ)
    (T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)) : Prop where
  maps_cont : ∀ f : GaugeConfig N L → ℝ, Continuous f → Continuous (T f)
  map_add : ∀ f g : GaugeConfig N L → ℝ, Continuous f → Continuous g → ∀ U,
    T (fun U' => f U' + g U') U = T f U + T g U
  map_const_mul : ∀ (c : ℝ) (f : GaugeConfig N L → ℝ), Continuous f → ∀ U,
    T (fun U' => c * f U') U = c * T f U
  nonneg_preserve : ∀ f : GaugeConfig N L → ℝ, Continuous f → (∀ U, 0 ≤ f U) → ∀ U, 0 ≤ T f U
  symmetric : ∀ f g : GaugeConfig N L → ℝ, Continuous f → Continuous g →
    wilsonExpectation N L β (fun U => f U * T g U) =
      wilsonExpectation N L β (fun U => T f U * g U)

theorem IsWilsonSubMarkovSymmetric.mono
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ}
    {T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)}
    (hT : IsWilsonSubMarkovSymmetric N L β T)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ U, f U ≤ g U) (U : GaugeConfig N L) :
    T f U ≤ T g U := by
  have hdiff_nn : 0 ≤ T (fun U' => g U' + (-1 : ℝ) * f U') U :=
    hT.nonneg_preserve (fun U' => g U' + (-1 : ℝ) * f U') (hg.add (continuous_const.mul hf))
      (fun U' => by linarith [hfg U']) U
  rw [hT.map_add g (fun U' => (-1 : ℝ) * f U') hg (continuous_const.mul hf) U,
    hT.map_const_mul (-1 : ℝ) f hf U] at hdiff_nn
  linarith

/-- Automatic pointwise two-function Cauchy–Schwarz `(T(u · v)(U))² ≤ T(u²)(U) · T(v²)(U)` for any
linear positivity-preserving operator `T`. -/
theorem IsWilsonSubMarkovSymmetric.pointwise_mul_cs
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ}
    {T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)}
    (hT : IsWilsonSubMarkovSymmetric N L β T)
    {u v : GaugeConfig N L → ℝ} (hu : Continuous u) (hv_cont : Continuous v)
    (U : GaugeConfig N L) :
    (T (fun U' => u U' * v U') U) ^ 2 ≤
      T (fun U' => (u U') ^ 2) U * T (fun U' => (v U') ^ 2) U := by
  have hquad : ∀ t : ℝ,
      0 ≤ T (fun U' => (u U') ^ 2) U +
        ((2 : ℝ) * t) * T (fun U' => u U' * v U') U +
        (t ^ 2) * T (fun U' => (v U') ^ 2) U := by
    intro t
    have hnn : 0 ≤ T (fun U' => (u U' + t * v U') ^ 2) U :=
      hT.nonneg_preserve _ ((hu.add (continuous_const.mul hv_cont)).pow 2)
        (fun _ => sq_nonneg _) U
    have hexp :
        (fun U' => (u U' + t * v U') ^ 2) =
          fun U' =>
            ((u U') ^ 2 + ((2 : ℝ) * t) * (u U' * v U')) + (t ^ 2) * (v U') ^ 2 := by
      funext U'; ring
    rw [hexp,
      hT.map_add (fun U' => (u U') ^ 2 + ((2 : ℝ) * t) * (u U' * v U'))
        (fun U' => (t ^ 2) * (v U') ^ 2)
        ((hu.pow 2).add (continuous_const.mul (hu.mul hv_cont)))
        (continuous_const.mul (hv_cont.pow 2)) U,
      hT.map_add (fun U' => (u U') ^ 2) (fun U' => ((2 : ℝ) * t) * (u U' * v U'))
        (hu.pow 2) (continuous_const.mul (hu.mul hv_cont)) U,
      hT.map_const_mul ((2 : ℝ) * t) (fun U' => u U' * v U') (hu.mul hv_cont) U,
      hT.map_const_mul (t ^ 2) (fun U' => (v U') ^ 2) (hv_cont.pow 2) U] at hnn
    exact hnn
  have hBv_nn : 0 ≤ T (fun U' => (v U') ^ 2) U :=
    hT.nonneg_preserve _ (hv_cont.pow 2) (fun _ => sq_nonneg _) U
  rcases eq_or_lt_of_le hBv_nn with hBv0 | hBv_pos
  · rw [← hBv0, mul_zero]
    have hC0 : T (fun U' => u U' * v U') U = 0 := by
      by_contra hne
      let A := T (fun U' => (u U') ^ 2) U
      let C := T (fun U' => u U' * v U') U
      have hq := hquad (-(A + 1) / ((2 : ℝ) * C))
      rw [← hBv0, mul_zero, add_zero] at hq
      have hcancel : ((2 : ℝ) * (-(A + 1) / ((2 : ℝ) * C))) * C = -(A + 1) := by
        have h2C : (2 : ℝ) * C ≠ 0 := mul_ne_zero two_ne_zero hne
        calc
          ((2 : ℝ) * (-(A + 1) / ((2 : ℝ) * C))) * C
              = (-(A + 1) / ((2 : ℝ) * C)) * ((2 : ℝ) * C) := by ring
          _ = -(A + 1) := div_mul_cancel₀ (-(A + 1)) h2C
      change 0 ≤ A + ((2 : ℝ) * (-(A + 1) / ((2 : ℝ) * C))) * C at hq
      rw [hcancel] at hq
      linarith
    rw [hC0]; norm_num
  · let B := T (fun U' => (v U') ^ 2) U
    let C := T (fun U' => u U' * v U') U
    have hB_ne : B ≠ 0 := ne_of_gt hBv_pos
    have hq := hquad (-C / B)
    have hmul := mul_le_mul_of_nonneg_right hq (le_of_lt hBv_pos)
    rw [zero_mul] at hmul
    have hid :
        (T (fun U' => (u U') ^ 2) U + ((2 : ℝ) * (-C / B)) * C + ((-C / B) ^ 2) * B) * B =
          T (fun U' => (u U') ^ 2) U * B - C ^ 2 := by
      field_simp [hB_ne]
      ring
    change 0 ≤ (T (fun U' => (u U') ^ 2) U + ((2 : ℝ) * (-C / B)) * C + ((-C / B) ^ 2) * B) * B
      at hmul
    rw [hid] at hmul
    dsimp [B, C] at hmul
    linarith

theorem IsWilsonSubMarkovSymmetric.pointwise_cs
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ}
    {T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)}
    (hT : IsWilsonSubMarkovSymmetric N L β T)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    (T f U) ^ 2 ≤ T (fun _ => (1 : ℝ)) U * T (fun U' => (f U') ^ 2) U := by
  have h := hT.pointwise_mul_cs (u := fun _ => (1 : ℝ)) (v := f) continuous_const (hv_cont := hf) U
  simpa only [one_mul, one_pow] using h

/-- Every conditional Gibbs expectation `regionGibbsProject S β` is a reversible linear
positivity-preserving operator on `GaugeConfig N L`. -/
theorem isWilsonSubMarkovSymmetric_regionGibbsProject
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) :
    IsWilsonSubMarkovSymmetric N L β (regionGibbsProject S β) where
  maps_cont _ hf := continuous_regionGibbsProject S β hf
  map_add _ _ hf hg U := regionGibbsProject_add S β hf hg U
  map_const_mul c f _ U := regionGibbsProject_const_mul S β c f U
  nonneg_preserve _ _ hf U := regionGibbsProject_nonneg S β U (fun _ => hf _)
  symmetric f g hf hg := by
    have h1 := wilsonExpectation_mul_regionGibbsProject S β hg hf
    have h2 := wilsonExpectation_mul_regionGibbsProject S β hf hg
    have hcomm1 :
        (fun U => f U * regionGibbsProject S β g U) =
          fun U => regionGibbsProject S β g U * f U := by
      funext U; ring
    have hcomm2 :
        (fun U => regionGibbsProject S β g U * regionGibbsProject S β f U) =
          fun U => regionGibbsProject S β f U * regionGibbsProject S β g U := by
      funext U; ring
    rw [hcomm1, h1, hcomm2, ← h2]

/-- Symmetric potential-damped sandwich `f ↦ q · T(q · f)` (`q ≥ 0` continuous, e.g.,
`q(U) = √(1 - δ · c_z(U))`) preserves `IsWilsonSubMarkovSymmetric`. -/
theorem IsWilsonSubMarkovSymmetric.potentialSandwich
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ}
    {T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)}
    (hT : IsWilsonSubMarkovSymmetric N L β T)
    {q : GaugeConfig N L → ℝ} (hq_cont : Continuous q)
    (hq_nn : ∀ U, 0 ≤ q U) :
    IsWilsonSubMarkovSymmetric N L β
      (fun f U => q U * T (fun U' => q U' * f U') U) where
  maps_cont f hf := hq_cont.mul (hT.maps_cont _ (hq_cont.mul hf))
  map_add f g hf hg U := by
    have heq :
        (fun U' => q U' * (f U' + g U')) =
          fun U' => q U' * f U' + q U' * g U' := by
      funext U'; ring
    rw [heq, hT.map_add (fun U' => q U' * f U') (fun U' => q U' * g U')
      (hq_cont.mul hf) (hq_cont.mul hg) U]
    ring
  map_const_mul c f hf U := by
    have heq :
        (fun U' => q U' * (c * f U')) =
          fun U' => c * (q U' * f U') := by
      funext U'; ring
    rw [heq, hT.map_const_mul c (fun U' => q U' * f U') (hq_cont.mul hf) U]
    ring
  nonneg_preserve f hf_cont hf U :=
    mul_nonneg (hq_nn U)
      (hT.nonneg_preserve _ (hq_cont.mul hf_cont)
        (fun U' => mul_nonneg (hq_nn U') (hf U')) U)
  symmetric f g hf hg := by
    have h1 :
        (fun U => f U * (q U * T (fun U' => q U' * g U') U)) =
          fun U => (q U * f U) * T (fun U' => q U' * g U') U := by
      funext U; ring
    have h2 :
        (fun U => T (fun U' => q U' * f U') U * (q U * g U)) =
          fun U => (q U * T (fun U' => q U' * f U') U) * g U := by
      funext U; ring
    rw [h1, hT.symmetric (fun U' => q U' * f U') (fun U' => q U' * g U')
      (hq_cont.mul hf) (hq_cont.mul hg), h2]

/-- Self-composition `T ∘ T` preserves `IsWilsonSubMarkovSymmetric`. -/
theorem IsWilsonSubMarkovSymmetric.comp_self
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ}
    {T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)}
    (hT : IsWilsonSubMarkovSymmetric N L β T) :
    IsWilsonSubMarkovSymmetric N L β (fun f => T (T f)) where
  maps_cont f hf := hT.maps_cont _ (hT.maps_cont f hf)
  map_add f g hf hg U := by
    have heq : T (fun U' => f U' + g U') = fun U' => T f U' + T g U' :=
      funext (hT.map_add f g hf hg)
    rw [heq, hT.map_add (T f) (T g) (hT.maps_cont f hf) (hT.maps_cont g hg) U]
  map_const_mul c f hf U := by
    have heq : T (fun U' => c * f U') = fun U' => c * T f U' :=
      funext (hT.map_const_mul c f hf)
    rw [heq, hT.map_const_mul c (T f) (hT.maps_cont f hf) U]
  nonneg_preserve f hf_cont hf U :=
    hT.nonneg_preserve _ (hT.maps_cont f hf_cont) (hT.nonneg_preserve f hf_cont hf) U
  symmetric f g hf hg := by
    rw [hT.symmetric f (T g) hf (hT.maps_cont g hg),
      hT.symmetric (T f) g (hT.maps_cont f hf) hg]

/-- `n`-step discrete Feynman–Kac semigroup iterate `T^[n]` preserves `IsWilsonSubMarkovSymmetric`
for every `n : ℕ`. -/
theorem IsWilsonSubMarkovSymmetric.iterate
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ}
    {T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)}
    (hT : IsWilsonSubMarkovSymmetric N L β T) :
    ∀ n : ℕ, IsWilsonSubMarkovSymmetric N L β (T^[n])
  | 0 =>
    { maps_cont := fun _ hf => hf
      map_add := fun _ _ _ _ _ => rfl
      map_const_mul := fun _ _ _ _ => rfl
      nonneg_preserve := fun _ _ hf U => hf U
      symmetric := fun _ _ _ _ => rfl }
  | n + 1 =>
    let hn := hT.iterate n
    { maps_cont := fun f hf => by
        simpa only [Function.iterate_succ, Function.comp_apply] using
          hn.maps_cont (T f) (hT.maps_cont f hf)
      map_add := fun f g hf hg U => by
        simp only [Function.iterate_succ, Function.comp_apply]
        have heq : T (fun U' => f U' + g U') = fun U' => T f U' + T g U' :=
          funext (hT.map_add f g hf hg)
        rw [heq, hn.map_add (T f) (T g) (hT.maps_cont f hf) (hT.maps_cont g hg) U]
      map_const_mul := fun c f hf U => by
        simp only [Function.iterate_succ, Function.comp_apply]
        have heq : T (fun U' => c * f U') = fun U' => c * T f U' :=
          funext (hT.map_const_mul c f hf)
        rw [heq, hn.map_const_mul c (T f) (hT.maps_cont f hf) U]
      nonneg_preserve := fun f hf_cont hf U => by
        simp only [Function.iterate_succ, Function.comp_apply]
        exact hn.nonneg_preserve (T f) (hT.maps_cont f hf_cont)
          (hT.nonneg_preserve f hf_cont hf) U
      symmetric := fun f g hf hg => by
        have hcomm_iter : T (T^[n] f) = T^[n] (T f) := by
          rw [← Function.iterate_succ_apply' T n f, Function.iterate_succ_apply T n f]
        simp only [Function.iterate_succ, Function.comp_apply]
        rw [hn.symmetric f (T g) hf (hT.maps_cont g hg),
          hT.symmetric (T^[n] f) g (hn.maps_cont f hf) hg, hcomm_iter] }

/-- **Schur–Feynman–Kac `L^∞ → L²` Operator Norm Bound (`172419Z` §2 Criterion 2)**:
If `T` is a reversible linear positivity-preserving operator with `∀ U, (T 1)(U) ≤ ρ` (`0 ≤ ρ`),
then `𝔼_β[(T f)²] ≤ ρ² · 𝔼_β[f²]` and `𝔼_β[f · (f - T f)] ≥ (1 - ρ) · 𝔼_β[f²]` for every continuous
`f : GaugeConfig N L → ℝ`. -/
theorem IsWilsonSubMarkovSymmetric.l2_sq_le_of_sup_one_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ}
    {T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)}
    (hT : IsWilsonSubMarkovSymmetric N L β T)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hsup : ∀ U, T (fun _ => (1 : ℝ)) U ≤ ρ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (fun U => (T f U) ^ 2) ≤
      ρ ^ 2 * wilsonExpectation N L β (fun U => (f U) ^ 2) := by
  have hpt : ∀ U, (T f U) ^ 2 ≤ ρ * ((1 : ℝ) * T (fun U' => (f U') ^ 2) U) := by
    intro U
    have hcs := hT.pointwise_cs hf U
    have hTf2_nn : 0 ≤ T (fun U' => (f U') ^ 2) U :=
      hT.nonneg_preserve _ (hf.pow 2) (fun _ => sq_nonneg _) U
    simpa only [one_mul] using le_trans hcs (mul_le_mul_of_nonneg_right (hsup U) hTf2_nn)
  have hexp_le :
      wilsonExpectation N L β (fun U => (T f U) ^ 2) ≤
        ρ * wilsonExpectation N L β (fun U => (1 : ℝ) * T (fun U' => (f U') ^ 2) U) := by
    rw [← wExp_const_mul_m59 β ρ (fun U => (1 : ℝ) * T (fun U' => (f U') ^ 2) U)]
    exact wExp_mono_m59 β ((hT.maps_cont f hf).pow 2)
      (continuous_const.mul (continuous_const.mul (hT.maps_cont _ (hf.pow 2)))) hpt
  rw [hT.symmetric (fun _ => (1 : ℝ)) (fun U' => (f U') ^ 2) continuous_const (hf.pow 2)]
    at hexp_le
  have hsym_le :
      wilsonExpectation N L β (fun U => T (fun _ => (1 : ℝ)) U * (f U) ^ 2) ≤
        ρ * wilsonExpectation N L β (fun U => (f U) ^ 2) := by
    rw [← wExp_const_mul_m59 β ρ (fun U => (f U) ^ 2)]
    exact wExp_mono_m59 β ((hT.maps_cont _ continuous_const).mul (hf.pow 2))
      (continuous_const.mul (hf.pow 2))
      (fun U => mul_le_mul_of_nonneg_right (hsup U) (sq_nonneg _))
  calc
    wilsonExpectation N L β (fun U => (T f U) ^ 2)
        ≤ ρ * wilsonExpectation N L β (fun U => T (fun _ => (1 : ℝ)) U * (f U) ^ 2) := hexp_le
    _ ≤ ρ * (ρ * wilsonExpectation N L β (fun U => (f U) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsym_le hρ_nn
    _ = ρ ^ 2 * wilsonExpectation N L β (fun U => (f U) ^ 2) := by ring

theorem IsWilsonSubMarkovSymmetric.dirichlet_ge_of_sup_one_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ}
    {T : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)}
    (hT : IsWilsonSubMarkovSymmetric N L β T)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hsup : ∀ U, T (fun _ => (1 : ℝ)) U ≤ ρ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    (1 - ρ) * wilsonExpectation N L β (fun U => (f U) ^ 2) ≤
      wilsonExpectation N L β (fun U => f U * (f U - T f U)) := by
  have hl2 := hT.l2_sq_le_of_sup_one_le hρ_nn hsup hf
  have hsplit :
      wilsonExpectation N L β (fun U => f U * (f U - T f U)) =
        wilsonExpectation N L β (fun U => (f U) ^ 2) -
          wilsonExpectation N L β (fun U => f U * T f U) := by
    have heq : (fun U => f U * (f U - T f U)) = fun U => (f U) ^ 2 - f U * T f U := by
      funext U; ring
    rw [heq, wExp_sub_m59 β (f := fun U => (f U) ^ 2) (g := fun U => f U * T f U)
      (hf.pow 2) (hf.mul (hT.maps_cont f hf))]
  rcases eq_or_lt_of_le hρ_nn with hρ0 | hρ_pos
  · subst hρ0
    have hTf0 : ∀ U, T f U = 0 := by
      intro U
      have hT1_nn : 0 ≤ T (fun _ => (1 : ℝ)) U :=
        hT.nonneg_preserve _ continuous_const (fun _ => zero_le_one) U
      have hT1_0 : T (fun _ => (1 : ℝ)) U = 0 := le_antisymm (hsup U) hT1_nn
      have hcs := hT.pointwise_cs hf U
      rw [hT1_0, zero_mul] at hcs
      exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    have hzero : (fun U => f U * T f U) = fun _ => (0 : ℝ) := by
      funext U; rw [hTf0 U, mul_zero]
    rw [hsplit, hzero, wExp_const_m59 β 0]
    linarith
  · have h2 :
        (2 : ℝ) * ρ * wilsonExpectation N L β (fun U => f U * T f U) ≤
          ρ ^ 2 * wilsonExpectation N L β (fun U => (f U) ^ 2) +
            wilsonExpectation N L β (fun U => (T f U) ^ 2) := by
      rw [← wExp_const_mul_m59 β ((2 : ℝ) * ρ) (fun U => f U * T f U),
        ← wExp_const_mul_m59 β (ρ ^ 2) (fun U => (f U) ^ 2),
        ← wExp_add_m59 β
          (f := fun U => ρ ^ 2 * (f U) ^ 2) (g := fun U => (T f U) ^ 2)
          (continuous_const.mul (hf.pow 2)) ((hT.maps_cont f hf).pow 2)]
      exact wExp_mono_m59 β (continuous_const.mul (hf.mul (hT.maps_cont f hf)))
        ((continuous_const.mul (hf.pow 2)).add ((hT.maps_cont f hf).pow 2))
        (fun U => by nlinarith [sq_nonneg (ρ * f U - T f U)])
    have hsum : (2 : ℝ) * ρ * wilsonExpectation N L β (fun U => f U * T f U) ≤
        (2 : ℝ) * ρ ^ 2 * wilsonExpectation N L β (fun U => (f U) ^ 2) := by linarith
    have hfTf_le :
        wilsonExpectation N L β (fun U => f U * T f U) ≤
          ρ * wilsonExpectation N L β (fun U => (f U) ^ 2) := by nlinarith
    linarith

/-- **Convex Exponential Chord Bound on `[0, M]` (`172419Z` §2 Criterion 2)**:
For `M > 0` and `x ∈ [0, M]`, `exp(-x) ≤ 1 - ((1 - exp(-M)) / M) * x`. -/
theorem exp_neg_le_chord_on_interval {M x : ℝ} (hM : 0 < M) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp (-x) ≤ 1 - ((1 - Real.exp (-M)) / M) * x := by
  let a : ℝ := 1 - x / M
  let b : ℝ := x / M
  have ha : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg, div_le_one hM]
    exact hxM
  have hb : 0 ≤ b := div_nonneg hx0 (le_of_lt hM)
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-M)) ha hb hab
  have harg : a • (0 : ℝ) + b • (-M) = -x := by
    dsimp [a, b]
    simp only [mul_zero, zero_add]
    have hM_ne : M ≠ 0 := ne_of_gt hM
    field_simp [hM_ne]
  rw [harg, Real.exp_zero] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  have hrhs : a + b * Real.exp (-M) = 1 - ((1 - Real.exp (-M)) / M) * x := by
    dsimp [a, b]
    ring
  linarith

/-- **Feynman–Kac Time-Occupation Chord Lower Bound Formula (`172419Z` §2 Criterion 2)**:
`-(1 / T) * log (1 - ((1 - exp(-τ * T)) / τ) * m_T)`. -/
noncomputable def occupationChordLowerBound (T τ m_T : ℝ) : ℝ :=
  -((1 : ℝ) / T) * Real.log (1 - ((1 - Real.exp (-τ * T)) / τ) * m_T)

/-- **Certified Radius-6 Occupation Benchmark (`172419Z` §2 Criterion 2)**:
At `T = 3`, `τ = 1 / 4`, and occupation average `m_3 ≥ 75 / 1000`,
`57 / 1000 < 5743 / 100000 < occupationChordLowerBound 3 (1 / 4) m_3`. -/
theorem occupationChordLowerBound_three_quarter_gt {m_3 : ℝ}
    (hm_ge : (75 : ℝ) / 1000 ≤ m_3)
    (hm_lt : ((1 - Real.exp (-(1 / 4 : ℝ) * 3)) / (1 / 4 : ℝ)) * m_3 < 1) :
    (5743 : ℝ) / 100000 < occupationChordLowerBound 3 (1 / 4) m_3 := by
  -- Step 1: Upper-bound `exp(-3 / 4)` using `truncExpPoly 6 (3 / 4) * exp(-3 / 4) ≤ 1`
  have h1 : 0 ≤ 1 - truncExpPoly 6 ((3 : ℝ) / 4) * Real.exp (-((3 : ℝ) / 4)) :=
    (one_sub_truncExpPoly_mul_exp_neg_bounds 6 (x := (3 : ℝ) / 4) (by norm_num)).1
  have hT6 : (21169 : ℝ) / 10000 < truncExpPoly 6 ((3 : ℝ) / 4) := by
    unfold truncExpPoly
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_34_le : Real.exp (-((3 : ℝ) / 4)) < (10000 : ℝ) / 21169 := by
    have hpos_exp : 0 < Real.exp (-((3 : ℝ) / 4)) := Real.exp_pos _
    have hmul1 : ((21169 : ℝ) / 10000) * Real.exp (-((3 : ℝ) / 4)) <
        truncExpPoly 6 ((3 : ℝ) / 4) * Real.exp (-((3 : ℝ) / 4)) :=
      mul_lt_mul_of_pos_right hT6 hpos_exp
    linarith
  -- Step 2: Lower-bound `exp(-17229 / 100000)` using `one_sub_truncExpPoly_mul_exp_neg_bounds 4`
  have h2 :
      1 - truncExpPoly 4 ((17229 : ℝ) / 100000) * Real.exp (-((17229 : ℝ) / 100000)) ≤
        ((17229 : ℝ) / 100000) ^ 5 / (Nat.factorial 5 : ℝ) :=
    (one_sub_truncExpPoly_mul_exp_neg_bounds 4 (x := (17229 : ℝ) / 100000) (by norm_num)).2
  have hT4_pos : 0 < truncExpPoly 4 ((17229 : ℝ) / 100000) :=
    truncExpPoly_pos 4 (by norm_num)
  have hexp_target_gt : (84173 : ℝ) / 100000 < Real.exp (-((17229 : ℝ) / 100000)) := by
    have hnum :
        ((84173 : ℝ) / 100000) * truncExpPoly 4 ((17229 : ℝ) / 100000) <
          1 - ((17229 : ℝ) / 100000) ^ 5 / (Nat.factorial 5 : ℝ) := by
      unfold truncExpPoly
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hlt_prod :
        ((84173 : ℝ) / 100000) * truncExpPoly 4 ((17229 : ℝ) / 100000) <
          truncExpPoly 4 ((17229 : ℝ) / 100000) * Real.exp (-((17229 : ℝ) / 100000)) := by
      linarith
    nlinarith
  -- Step 3: Compare `1 - ((1 - exp(-3/4)) / (1/4)) * m_3` with `exp(-17229 / 100000)`
  have harg_eq : -(1 / 4 : ℝ) * 3 = -((3 : ℝ) / 4) := by norm_num
  have hfac_pos : 0 < (1 - Real.exp (-(1 / 4 : ℝ) * 3)) / (1 / 4 : ℝ) := by
    rw [harg_eq]
    have hlt1 : Real.exp (-((3 : ℝ) / 4)) < 1 := by linarith
    positivity
  have hprod_ge :
      ((1 - Real.exp (-(1 / 4 : ℝ) * 3)) / (1 / 4 : ℝ)) * ((75 : ℝ) / 1000) ≤
        ((1 - Real.exp (-(1 / 4 : ℝ) * 3)) / (1 / 4 : ℝ)) * m_3 :=
    mul_le_mul_of_nonneg_left hm_ge (le_of_lt hfac_pos)
  have h1_sub_lt :
      1 - ((1 - Real.exp (-(1 / 4 : ℝ) * 3)) / (1 / 4 : ℝ)) * m_3 <
        Real.exp (-((17229 : ℝ) / 100000)) := by
    rw [harg_eq] at hprod_ge ⊢
    linarith
  have h1_sub_pos :
      0 < 1 - ((1 - Real.exp (-(1 / 4 : ℝ) * 3)) / (1 / 4 : ℝ)) * m_3 := by
    linarith
  have hlog_lt :
      Real.log (1 - ((1 - Real.exp (-(1 / 4 : ℝ) * 3)) / (1 / 4 : ℝ)) * m_3) <
        -((17229 : ℝ) / 100000) := by
    have h := Real.log_lt_log h1_sub_pos h1_sub_lt
    rwa [Real.log_exp] at h
  unfold occupationChordLowerBound
  linarith

/-! ## Section 3: Analytic Lower-Bound, `L¹` Perturbation, Volume-Free Two-Box Marginal Comparison, and Threshold Concordance Bridge for `(U)` (`163334Z` §2) -/

/-- Because `𝔼_β[F_ε] = 0` and Wilson expectation is invariant under `siteReflectConfig` and
`timeShiftConfig`, `osCorrelator` on `smoothedMarginalRankWitness` equals the pure product
expectation `𝔼_β[F_ε(Θ U) · F_ε(T_τ U)]`. -/
theorem osCorrelator_smoothedMarginalRankWitness_eq_expectation
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β ε : ℝ)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) (τ : ℕ) :
    osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ =
      wilsonExpectation N L β
        (fun U =>
          smoothedMarginalRankWitness N L β ε Y (siteReflectConfig U) *
            smoothedMarginalRankWitness N L β ε Y (timeShiftConfig (τ : ZMod (L 0)) U)) := by
  set F := smoothedMarginalRankWitness N L β ε Y
  have hF0 : wilsonExpectation N L β F = 0 :=
    wilsonExpectation_smoothedMarginalRankWitness_eq_zero β ε hY
  unfold osCorrelator osCrossCorrelator wilsonCovariance
  rw [wilsonExpectation_siteReflectConfig β F,
    wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0)) F, hF0]
  simp only [sub_zero]

/-- Uniform `L^∞` bound `|F_ε(U)| ≤ √3` everywhere on `GaugeConfig N L`. -/
theorem abs_smoothedMarginalRankWitness_le_sqrt_three
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β ε : ℝ) {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) (U : GaugeConfig N L) :
    |smoothedMarginalRankWitness N L β ε Y U| ≤ Real.sqrt 3 := by
  have hcont_k : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε (Y U - Y U')) :=
    (continuous_smoothRankKernel_pair ε).comp ((continuous_const.prodMk hY))
  have hle1 :
      wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U - Y U')) ≤ 1 := by
    rw [← wExp_const_m59 (N := N) (L := L) β 1]
    exact wExp_mono_m59 β hcont_k continuous_const fun _ =>
      (abs_le.mp (abs_smoothRankKernel_le_one ε _)).2
  have hge1 :
      (-1 : ℝ) ≤ wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U - Y U')) := by
    rw [← wExp_const_m59 (N := N) (L := L) β (-1)]
    exact wExp_mono_m59 β continuous_const hcont_k fun _ =>
      (abs_le.mp (abs_smoothRankKernel_le_one ε _)).1
  have habs_k :
      |wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U - Y U'))| ≤ 1 :=
    abs_le.mpr ⟨hge1, hle1⟩
  unfold smoothedMarginalRankWitness
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
  nlinarith [Real.sqrt_nonneg 3, habs_k]

/-- Global Lipschitz regularity of `smoothedMarginalRankWitness`:
`|F_ε(U₁) - F_ε(U₂)| ≤ (√3 / ε) · |Y(U₁) - Y(U₂)|` for all `U₁, U₂ ∈ GaugeConfig N L`. -/
theorem abs_smoothedMarginalRankWitness_sub_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y)
    (U₁ U₂ : GaugeConfig N L) :
    |smoothedMarginalRankWitness N L β ε Y U₁ -
        smoothedMarginalRankWitness N L β ε Y U₂| ≤
      (Real.sqrt 3 / ε) * |Y U₁ - Y U₂| := by
  have hc1 : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε (Y U₁ - Y U')) :=
    (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
  have hc2 : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε (Y U₂ - Y U')) :=
    (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
  have hpt : ∀ U' : GaugeConfig N L,
      -(|Y U₁ - Y U₂| / ε) ≤
          smoothRankKernel ε (Y U₁ - Y U') - smoothRankKernel ε (Y U₂ - Y U') ∧
        smoothRankKernel ε (Y U₁ - Y U') - smoothRankKernel ε (Y U₂ - Y U') ≤
          |Y U₁ - Y U₂| / ε := by
    intro U'
    have hlip := abs_smoothRankKernel_sub_le (a := Y U₁ - Y U') (b := Y U₂ - Y U') hε
    have hsub : (Y U₁ - Y U') - (Y U₂ - Y U') = Y U₁ - Y U₂ := by ring
    rw [hsub] at hlip
    exact abs_le.mp hlip
  have hub :
      wilsonExpectation N L β
        (fun U' => smoothRankKernel ε (Y U₁ - Y U') - smoothRankKernel ε (Y U₂ - Y U')) ≤
        |Y U₁ - Y U₂| / ε := by
    rw [← wExp_const_m59 (N := N) (L := L) β (|Y U₁ - Y U₂| / ε)]
    exact wExp_mono_m59 β (hc1.sub hc2) continuous_const fun U' => (hpt U').2
  have hlb :
      -(|Y U₁ - Y U₂| / ε) ≤
        wilsonExpectation N L β
          (fun U' => smoothRankKernel ε (Y U₁ - Y U') - smoothRankKernel ε (Y U₂ - Y U')) := by
    rw [← wExp_const_m59 (N := N) (L := L) β (-(|Y U₁ - Y U₂| / ε))]
    exact wExp_mono_m59 β continuous_const (hc1.sub hc2) fun U' => (hpt U').1
  have habs_exp :
      |wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U₁ - Y U')) -
          wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U₂ - Y U'))| ≤
        |Y U₁ - Y U₂| / ε := by
    rw [← wExp_sub_m59 β hc1 hc2]
    exact abs_le.mpr ⟨hlb, hub⟩
  unfold smoothedMarginalRankWitness
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
  calc
    Real.sqrt 3 *
        |wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U₁ - Y U')) -
          wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U₂ - Y U'))|
        ≤ Real.sqrt 3 * (|Y U₁ - Y U₂| / ε) :=
          mul_le_mul_of_nonneg_left habs_exp (Real.sqrt_nonneg 3)
    _ = (Real.sqrt 3 / ε) * |Y U₁ - Y U₂| := by ring

/-- **`L¹` Two-Observable Approximation Bound for `(U)`**:
For any two continuous observables `Y₁, Y₂ : GaugeConfig N L → ℝ` and `ε > 0`,
`|osCorrelator(F_{ε, Y₁}, τ) - osCorrelator(F_{ε, Y₂}, τ)| ≤ (12 / ε) · 𝔼_β[|Y₁ - Y₂|]`. -/
theorem abs_osCorrelator_smoothedMarginalRankWitness_sub_le_of_l1
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Y₁ Y₂ : GaugeConfig N L → ℝ} (hY₁ : Continuous Y₁) (hY₂ : Continuous Y₂) (τ : ℕ) :
    |osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y₁) τ -
        osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y₂) τ| ≤
      ((12 : ℝ) / ε) * wilsonExpectation N L β (fun U => |Y₁ U - Y₂ U|) := by
  let F₁ := smoothedMarginalRankWitness N L β ε Y₁
  let F₂ := smoothedMarginalRankWitness N L β ε Y₂
  let Δ₁ := wilsonExpectation N L β (fun U => |Y₁ U - Y₂ U|)
  have hF₁_cont : Continuous F₁ := continuous_smoothedMarginalRankWitness β hε hY₁
  have hF₂_cont : Continuous F₂ := continuous_smoothedMarginalRankWitness β hε hY₂
  have hdiff_cont : Continuous (fun U => |Y₁ U - Y₂ U|) := (hY₁.sub hY₂).abs
  -- Step 1: Pointwise `|F₁ U - F₂ U| ≤ (√3 / ε) * (|Y₁ U - Y₂ U| + Δ₁)`
  have hF_diff : ∀ U : GaugeConfig N L,
      |F₁ U - F₂ U| ≤ (Real.sqrt 3 / ε) * (|Y₁ U - Y₂ U| + Δ₁) := by
    intro U
    have hc1 : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε (Y₁ U - Y₁ U')) :=
      (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY₁)
    have hc2 : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε (Y₂ U - Y₂ U')) :=
      (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY₂)
    have hpt : ∀ U' : GaugeConfig N L,
        |smoothRankKernel ε (Y₁ U - Y₁ U') - smoothRankKernel ε (Y₂ U - Y₂ U')| ≤
          (|Y₁ U - Y₂ U| + |Y₁ U' - Y₂ U'|) / ε := by
      intro U'
      have hlip := abs_smoothRankKernel_sub_le (a := Y₁ U - Y₁ U') (b := Y₂ U - Y₂ U') hε
      have htri : |(Y₁ U - Y₁ U') - (Y₂ U - Y₂ U')| ≤ |Y₁ U - Y₂ U| + |Y₁ U' - Y₂ U'| := by
        have hid : (Y₁ U - Y₁ U') - (Y₂ U - Y₂ U') = (Y₁ U - Y₂ U) - (Y₁ U' - Y₂ U') := by ring
        rw [hid]
        exact abs_sub (Y₁ U - Y₂ U) (Y₁ U' - Y₂ U')
      exact le_trans hlip (div_le_div_of_nonneg_right htri (le_of_lt hε))
    have hrhs_eval1 :
        wilsonExpectation N L β (fun U' => (|Y₁ U - Y₂ U| + |Y₁ U' - Y₂ U'|) / ε) =
          (|Y₁ U - Y₂ U| + Δ₁) / ε := by
      have hlin :
          (fun U' => (|Y₁ U - Y₂ U| + |Y₁ U' - Y₂ U'|) / ε) =
            fun U' => (|Y₁ U - Y₂ U| / ε) + ((1 : ℝ) / ε) * |Y₁ U' - Y₂ U'| := by
        funext U'; ring
      rw [hlin,
        wExp_add_m59 β (f := fun _ => |Y₁ U - Y₂ U| / ε)
          (g := fun U' => ((1 : ℝ) / ε) * |Y₁ U' - Y₂ U'|)
          continuous_const (continuous_const.mul hdiff_cont),
        wExp_const_m59 β (|Y₁ U - Y₂ U| / ε),
        wExp_const_mul_m59 β ((1 : ℝ) / ε) (fun U' => |Y₁ U' - Y₂ U'|)]
      dsimp [Δ₁]; ring
    have hub :
        wilsonExpectation N L β
          (fun U' => smoothRankKernel ε (Y₁ U - Y₁ U') - smoothRankKernel ε (Y₂ U - Y₂ U')) ≤
          (|Y₁ U - Y₂ U| + Δ₁) / ε := by
      rw [← hrhs_eval1]
      exact wExp_mono_m59 β (hc1.sub hc2)
        ((continuous_const.add hdiff_cont).div_const ε) fun U' => (abs_le.mp (hpt U')).2
    have hlb :
        -((|Y₁ U - Y₂ U| + Δ₁) / ε) ≤
          wilsonExpectation N L β
            (fun U' => smoothRankKernel ε (Y₁ U - Y₁ U') - smoothRankKernel ε (Y₂ U - Y₂ U')) := by
      have hneg_eval :
          wilsonExpectation N L β (fun U' => (-1 : ℝ) * ((|Y₁ U - Y₂ U| + |Y₁ U' - Y₂ U'|) / ε)) =
            -((|Y₁ U - Y₂ U| + Δ₁) / ε) := by
        rw [wExp_const_mul_m59 β (-1 : ℝ) (fun U' => (|Y₁ U - Y₂ U| + |Y₁ U' - Y₂ U'|) / ε),
          hrhs_eval1]
        ring
      rw [← hneg_eval]
      exact wExp_mono_m59 β
        (continuous_const.mul ((continuous_const.add hdiff_cont).div_const ε))
        (hc1.sub hc2) fun U' => by
          have h := (abs_le.mp (hpt U')).1
          linarith
    have habs :
        |wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y₁ U - Y₁ U')) -
            wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y₂ U - Y₂ U'))| ≤
          (|Y₁ U - Y₂ U| + Δ₁) / ε := by
      rw [← wExp_sub_m59 β hc1 hc2]
      exact abs_le.mpr ⟨hlb, hub⟩
    dsimp [F₁, F₂]
    unfold smoothedMarginalRankWitness
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    calc
      Real.sqrt 3 *
          |wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y₁ U - Y₁ U')) -
            wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y₂ U - Y₂ U'))|
          ≤ Real.sqrt 3 * ((|Y₁ U - Y₂ U| + Δ₁) / ε) :=
            mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg 3)
      _ = (Real.sqrt 3 / ε) * (|Y₁ U - Y₂ U| + Δ₁) := by ring
  -- Step 2: Bound `|F₁(Θ U) F₁(T_τ U) - F₂(Θ U) F₂(T_τ U)|` pointwise and integrate
  rw [osCorrelator_smoothedMarginalRankWitness_eq_expectation β ε hY₁ τ,
    osCorrelator_smoothedMarginalRankWitness_eq_expectation β ε hY₂ τ]
  have hprod_pt : ∀ U : GaugeConfig N L,
      |F₁ (siteReflectConfig U) * F₁ (timeShiftConfig (τ : ZMod (L 0)) U) -
          F₂ (siteReflectConfig U) * F₂ (timeShiftConfig (τ : ZMod (L 0)) U)| ≤
        ((3 : ℝ) / ε) *
          (|Y₁ (siteReflectConfig U) - Y₂ (siteReflectConfig U)| +
            |Y₁ (timeShiftConfig (τ : ZMod (L 0)) U) - Y₂ (timeShiftConfig (τ : ZMod (L 0)) U)| +
            (2 : ℝ) * Δ₁) := by
    intro U
    set U_m := siteReflectConfig U
    set U_p := timeShiftConfig (τ : ZMod (L 0)) U
    have hb₁ : |F₁ U_p| ≤ Real.sqrt 3 := abs_smoothedMarginalRankWitness_le_sqrt_three β ε hY₁ U_p
    have ha₂ : |F₂ U_m| ≤ Real.sqrt 3 := abs_smoothedMarginalRankWitness_le_sqrt_three β ε hY₂ U_m
    have htri :
        |F₁ U_m * F₁ U_p - F₂ U_m * F₂ U_p| ≤
          Real.sqrt 3 * |F₁ U_m - F₂ U_m| + Real.sqrt 3 * |F₁ U_p - F₂ U_p| := by
      have hid : F₁ U_m * F₁ U_p - F₂ U_m * F₂ U_p =
          (F₁ U_m - F₂ U_m) * F₁ U_p + F₂ U_m * (F₁ U_p - F₂ U_p) := by ring
      rw [hid]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hb₁ (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ha₂ (abs_nonneg _)
    have hm_bd := hF_diff U_m
    have hp_bd := hF_diff U_p
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc
      |F₁ U_m * F₁ U_p - F₂ U_m * F₂ U_p|
          ≤ Real.sqrt 3 * ((Real.sqrt 3 / ε) * (|Y₁ U_m - Y₂ U_m| + Δ₁)) +
              Real.sqrt 3 * ((Real.sqrt 3 / ε) * (|Y₁ U_p - Y₂ U_p| + Δ₁)) := by
            refine le_trans htri (add_le_add ?_ ?_)
            · exact mul_le_mul_of_nonneg_left hm_bd (Real.sqrt_nonneg 3)
            · exact mul_le_mul_of_nonneg_left hp_bd (Real.sqrt_nonneg 3)
      _ = ((Real.sqrt 3 * Real.sqrt 3) / ε) *
            (|Y₁ U_m - Y₂ U_m| + |Y₁ U_p - Y₂ U_p| + (2 : ℝ) * Δ₁) := by ring
      _ = ((3 : ℝ) / ε) *
            (|Y₁ U_m - Y₂ U_m| + |Y₁ U_p - Y₂ U_p| + (2 : ℝ) * Δ₁) := by rw [hsq3]
  have hc_p1 : Continuous (fun U => F₁ (siteReflectConfig U) * F₁ (timeShiftConfig (τ : ZMod (L 0)) U)) :=
    (hF₁_cont.comp continuous_siteReflectConfig).mul (hF₁_cont.comp (continuous_timeShiftConfig _))
  have hc_p2 : Continuous (fun U => F₂ (siteReflectConfig U) * F₂ (timeShiftConfig (τ : ZMod (L 0)) U)) :=
    (hF₂_cont.comp continuous_siteReflectConfig).mul (hF₂_cont.comp (continuous_timeShiftConfig _))
  have hc_rhs :
      Continuous
        (fun U =>
          ((3 : ℝ) / ε) *
            (|Y₁ (siteReflectConfig U) - Y₂ (siteReflectConfig U)| +
              |Y₁ (timeShiftConfig (τ : ZMod (L 0)) U) - Y₂ (timeShiftConfig (τ : ZMod (L 0)) U)| +
              (2 : ℝ) * Δ₁)) :=
    continuous_const.mul
      (((hdiff_cont.comp continuous_siteReflectConfig).add
        (hdiff_cont.comp (continuous_timeShiftConfig _))).add continuous_const)
  have hrhs_eval :
      wilsonExpectation N L β
        (fun U =>
          ((3 : ℝ) / ε) *
            (|Y₁ (siteReflectConfig U) - Y₂ (siteReflectConfig U)| +
              |Y₁ (timeShiftConfig (τ : ZMod (L 0)) U) - Y₂ (timeShiftConfig (τ : ZMod (L 0)) U)| +
              (2 : ℝ) * Δ₁)) =
        ((12 : ℝ) / ε) * Δ₁ := by
    rw [wExp_const_mul_m59 β ((3 : ℝ) / ε)
      (fun U => |Y₁ (siteReflectConfig U) - Y₂ (siteReflectConfig U)| +
        |Y₁ (timeShiftConfig (τ : ZMod (L 0)) U) - Y₂ (timeShiftConfig (τ : ZMod (L 0)) U)| +
        (2 : ℝ) * Δ₁),
      wExp_add_m59 β
        (f := fun U => |Y₁ (siteReflectConfig U) - Y₂ (siteReflectConfig U)| +
          |Y₁ (timeShiftConfig (τ : ZMod (L 0)) U) - Y₂ (timeShiftConfig (τ : ZMod (L 0)) U)|)
        (g := fun _ => (2 : ℝ) * Δ₁)
        ((hdiff_cont.comp continuous_siteReflectConfig).add
          (hdiff_cont.comp (continuous_timeShiftConfig _)))
        continuous_const,
      wExp_add_m59 β
        (f := fun U => |Y₁ (siteReflectConfig U) - Y₂ (siteReflectConfig U)|)
        (g := fun U => |Y₁ (timeShiftConfig (τ : ZMod (L 0)) U) - Y₂ (timeShiftConfig (τ : ZMod (L 0)) U)|)
        (hdiff_cont.comp continuous_siteReflectConfig)
        (hdiff_cont.comp (continuous_timeShiftConfig _)),
      wExp_const_m59 β ((2 : ℝ) * Δ₁),
      wilsonExpectation_siteReflectConfig β (fun U => |Y₁ U - Y₂ U|),
      wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0)) (fun U => |Y₁ U - Y₂ U|)]
    dsimp [Δ₁]; ring
  rw [← wExp_sub_m59 β hc_p1 hc_p2]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg :
        -(((12 : ℝ) / ε) * Δ₁) =
          wilsonExpectation N L β
            (fun U =>
              (-1 : ℝ) *
                (((3 : ℝ) / ε) *
                  (|Y₁ (siteReflectConfig U) - Y₂ (siteReflectConfig U)| +
                    |Y₁ (timeShiftConfig (τ : ZMod (L 0)) U) -
                      Y₂ (timeShiftConfig (τ : ZMod (L 0)) U)| +
                    (2 : ℝ) * Δ₁))) := by
      rw [wExp_const_mul_m59 β (-1 : ℝ) _, hrhs_eval]
      ring
    rw [hneg]
    exact wExp_mono_m59 β (continuous_const.mul hc_rhs) (hc_p1.sub hc_p2) fun U => by
      have h := (abs_le.mp (hprod_pt U)).1
      linarith
  · rw [← hrhs_eval]
    exact wExp_mono_m59 β (hc_p1.sub hc_p2) hc_rhs fun U => (abs_le.mp (hprod_pt U)).2

theorem osCorrelator_smoothedMarginalRankWitness_ge_of_approx_observable
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε c₀ Δ₁ : ℝ} (hε : 0 < ε)
    {Y Y_approx : GaugeConfig N L → ℝ} (hY : Continuous Y) (hY_approx : Continuous Y_approx)
    (τ : ℕ)
    (hc₀ : c₀ ≤ osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y_approx) τ)
    (hl1 : wilsonExpectation N L β (fun U => |Y U - Y_approx U|) ≤ Δ₁) :
    c₀ - ((12 : ℝ) / ε) * Δ₁ ≤
      osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ := by
  have habs := abs_osCorrelator_smoothedMarginalRankWitness_sub_le_of_l1 β hε hY hY_approx τ
  have hmul :
      ((12 : ℝ) / ε) * wilsonExpectation N L β (fun U => |Y U - Y_approx U|) ≤
        ((12 : ℝ) / ε) * Δ₁ :=
    mul_le_mul_of_nonneg_left hl1 (by positivity)
  have hlb := (abs_le.mp habs).1
  linarith

/-- Global probability expectation under an arbitrary strictly positive continuous weight
`W : GaugeConfig N L → ℝ` (`= P_{Finset.univ}^W`). -/
noncomputable def weightedGlobalExpectation
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (f : GaugeConfig N L → ℝ) : ℝ :=
  weightedRegionProject W Finset.univ f (fun _ => 1)

/-- Smoothed marginal-rank witness evaluated under an arbitrary reference density `W > 0`. -/
noncomputable def weightedSmoothedMarginalRankWitness
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (ε : ℝ) (Y : GaugeConfig N L → ℝ) :
    GaugeConfig N L → ℝ :=
  fun U =>
    Real.sqrt 3 *
      weightedGlobalExpectation W (fun U' => smoothRankKernel ε (Y U - Y U'))

/-- Reflected-translated two-box product correlator under an arbitrary reference density `W > 0`. -/
noncomputable def weightedReflectedShiftedCorrelator
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (F : GaugeConfig N L → ℝ) (τ : ℕ) : ℝ :=
  weightedGlobalExpectation W
    (fun U => F (siteReflectConfig U) * F (timeShiftConfig (τ : ZMod (L 0)) U))

theorem abs_weightedSmoothedMarginalRankWitness_le_sqrt_three
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U, 0 < W U)
    (ε : ℝ) {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) (U : GaugeConfig N L) :
    |weightedSmoothedMarginalRankWitness N L W ε Y U| ≤ Real.sqrt 3 := by
  let U₀ : GaugeConfig N L := fun _ => 1
  have hck : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε (Y U - Y U')) :=
    (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
  have hle1 :
      weightedGlobalExpectation W (fun U' => smoothRankKernel ε (Y U - Y U')) ≤ 1 := by
    unfold weightedGlobalExpectation
    rw [← weightedRegionProject_const hW_cont hW_pos Finset.univ (1 : ℝ) U₀]
    exact weightedRegionProject_mono hW_cont hW_pos Finset.univ hck continuous_const U₀ fun _ =>
      (abs_le.mp (abs_smoothRankKernel_le_one ε _)).2
  have hge1 :
      (-1 : ℝ) ≤ weightedGlobalExpectation W (fun U' => smoothRankKernel ε (Y U - Y U')) := by
    unfold weightedGlobalExpectation
    rw [← weightedRegionProject_const hW_cont hW_pos Finset.univ (-1 : ℝ) U₀]
    exact weightedRegionProject_mono hW_cont hW_pos Finset.univ continuous_const hck U₀ fun _ =>
      (abs_le.mp (abs_smoothRankKernel_le_one ε _)).1
  have habs :
      |weightedGlobalExpectation W (fun U' => smoothRankKernel ε (Y U - Y U'))| ≤ 1 :=
    abs_le.mpr ⟨hge1, hle1⟩
  unfold weightedSmoothedMarginalRankWitness
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
  nlinarith [Real.sqrt_nonneg 3, habs]

/-- **4D-Volume-Free Two-Box Marginal Total-Variation Comparison Theorem for `(U)` (`163334Z` §2)**:
Suppose `Y : GaugeConfig N L → ℝ` is localized on a finite single-box link subset `B_box`, and a
strictly positive continuous reference density `W : GaugeConfig N L → ℝ` approximates Wilson measure
`μ_β` to tolerance `δ_tv ≥ 0` **only on bounded observables localized on `B_box` and on reflected-
translated pairs `(Θ(B_box), T_τ(B_box))`** (with zero dependence on the ambient 4D lattice volume
`L⁴`). Then
`weightedReflectedShiftedCorrelator N L W F_{ε, W} τ - 9 · δ_tv ≤ osCorrelator N L β F_{ε, β} τ`. -/
theorem osCorrelator_smoothedMarginalRankWitness_ge_of_twoBox_marginal_tv
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε δ_tv : ℝ} (hε : 0 < ε) (hδ_nn : 0 ≤ δ_tv)
    (B_box : Finset (Link4D L))
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y)
    (hY_loc : ∀ U₁ U₂ : GaugeConfig N L, (∀ e ∈ B_box, U₁ e = U₂ e) → Y U₁ = Y U₂)
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U, 0 < W U)
    (τ : ℕ)
    (htv_one : ∀ g : GaugeConfig N L → ℝ, Continuous g →
      (∀ U, |g U| ≤ 1) →
      (∀ U₁ U₂, (∀ e ∈ B_box, U₁ e = U₂ e) → g U₁ = g U₂) →
      |wilsonExpectation N L β g - weightedGlobalExpectation W g| ≤ δ_tv)
    (htv_pair : ∀ g₁ g₂ : GaugeConfig N L → ℝ, Continuous g₁ → Continuous g₂ →
      (∀ U, |g₁ U| ≤ 1) → (∀ U, |g₂ U| ≤ 1) →
      (∀ U₁ U₂, (∀ e ∈ B_box, U₁ e = U₂ e) → g₁ U₁ = g₁ U₂) →
      (∀ U₁ U₂, (∀ e ∈ B_box, U₁ e = U₂ e) → g₂ U₁ = g₂ U₂) →
      |wilsonExpectation N L β
          (fun U => g₁ (siteReflectConfig U) * g₂ (timeShiftConfig (τ : ZMod (L 0)) U)) -
        weightedGlobalExpectation W
          (fun U => g₁ (siteReflectConfig U) * g₂ (timeShiftConfig (τ : ZMod (L 0)) U))| ≤ δ_tv) :
    weightedReflectedShiftedCorrelator N L W
        (weightedSmoothedMarginalRankWitness N L W ε Y) τ - (9 : ℝ) * δ_tv ≤
      osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ := by
  let U₀ : GaugeConfig N L := fun _ => 1
  let Fβ := smoothedMarginalRankWitness N L β ε Y
  let FW := weightedSmoothedMarginalRankWitness N L W ε Y
  have hFβ_cont : Continuous Fβ := continuous_smoothedMarginalRankWitness β hε hY
  -- Continuity of `FW` by factoring `FW = gW ∘ Y` for Lipschitz `gW : ℝ → ℝ`
  have hFW_cont : Continuous FW := by
    let gW : ℝ → ℝ := fun y =>
      Real.sqrt 3 * weightedGlobalExpectation W (fun V => smoothRankKernel ε (y - Y V))
    suffices hgW : Continuous gW from hgW.comp hY
    rw [Metric.continuous_iff]
    intro y δ hδ
    refine ⟨δ * ε / 2, by positivity, fun y' hy' => ?_⟩
    have hy_lt : |y' - y| < δ * ε / 2 := by simpa only [Real.dist_eq] using hy'
    have hc1 : Continuous (fun V : GaugeConfig N L => smoothRankKernel ε (y' - Y V)) :=
      (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
    have hc2 : Continuous (fun V : GaugeConfig N L => smoothRankKernel ε (y - Y V)) :=
      (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
    have hdiff_w :
        weightedGlobalExpectation W (fun V => smoothRankKernel ε (y' - Y V)) -
          weightedGlobalExpectation W (fun V => smoothRankKernel ε (y - Y V)) =
        weightedRegionProject W Finset.univ
          (fun V => smoothRankKernel ε (y' - Y V) - smoothRankKernel ε (y - Y V)) U₀ := by
      unfold weightedGlobalExpectation
      rw [← weightedRegionProject_sub hW_cont Finset.univ hc1 hc2 U₀]
    have hub :
        weightedRegionProject W Finset.univ
          (fun V => smoothRankKernel ε (y' - Y V) - smoothRankKernel ε (y - Y V)) U₀ ≤
          |y' - y| / ε := by
      rw [← weightedRegionProject_const hW_cont hW_pos Finset.univ (|y' - y| / ε) U₀]
      refine weightedRegionProject_mono hW_cont hW_pos Finset.univ (hc1.sub hc2) continuous_const U₀
        fun V => ?_
      have hlip := abs_smoothRankKernel_sub_le (a := y' - Y V) (b := y - Y V) hε
      have hsub : (y' - Y V) - (y - Y V) = y' - y := by ring
      rw [hsub] at hlip
      exact (abs_le.mp hlip).2
    have hlb :
        -(|y' - y| / ε) ≤
          weightedRegionProject W Finset.univ
            (fun V => smoothRankKernel ε (y' - Y V) - smoothRankKernel ε (y - Y V)) U₀ := by
      rw [← weightedRegionProject_const hW_cont hW_pos Finset.univ (-(|y' - y| / ε)) U₀]
      refine weightedRegionProject_mono hW_cont hW_pos Finset.univ continuous_const (hc1.sub hc2) U₀
        fun V => ?_
      have hlip := abs_smoothRankKernel_sub_le (a := y' - Y V) (b := y - Y V) hε
      have hsub : (y' - Y V) - (y - Y V) = y' - y := by ring
      rw [hsub] at hlip
      exact (abs_le.mp hlip).1
    have habs_w :
        |weightedGlobalExpectation W (fun V => smoothRankKernel ε (y' - Y V)) -
            weightedGlobalExpectation W (fun V => smoothRankKernel ε (y - Y V))| ≤
          |y' - y| / ε := by
      rw [hdiff_w]; exact abs_le.mpr ⟨hlb, hub⟩
    rw [Real.dist_eq]
    dsimp [gW]
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    have hsqrt_lt2 : Real.sqrt 3 < 2 := by
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have hdiv_lt : |y' - y| / ε < δ / 2 := by
      rw [div_lt_iff₀ hε]
      linarith
    nlinarith [Real.sqrt_nonneg 3, abs_nonneg
      (weightedGlobalExpectation W (fun V => smoothRankKernel ε (y' - Y V)) -
        weightedGlobalExpectation W (fun V => smoothRankKernel ε (y - Y V)))]
  -- Step 1: Pointwise `|Fβ U - FW U| ≤ √3 · δ_tv` using single-box marginal accuracy
  have hF_diff : ∀ U : GaugeConfig N L, |Fβ U - FW U| ≤ Real.sqrt 3 * δ_tv := by
    intro U
    let gU : GaugeConfig N L → ℝ := fun U' => smoothRankKernel ε (Y U - Y U')
    have hgU_cont : Continuous gU :=
      (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
    have hgU_bd : ∀ U', |gU U'| ≤ 1 := fun U' => abs_smoothRankKernel_le_one ε _
    have hgU_loc : ∀ U₁ U₂, (∀ e ∈ B_box, U₁ e = U₂ e) → gU U₁ = gU U₂ := by
      intro U₁ U₂ heq
      dsimp [gU]
      rw [hY_loc U₁ U₂ heq]
    have h1 := htv_one gU hgU_cont hgU_bd hgU_loc
    dsimp [Fβ, FW]
    unfold smoothedMarginalRankWitness weightedSmoothedMarginalRankWitness
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3)
  -- Step 2: Two-box pair expectation comparison on `Fβ` (`≤ 3 · δ_tv`)
  let g₁ : GaugeConfig N L → ℝ := fun U => ((1 : ℝ) / Real.sqrt 3) * Fβ U
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsq3_pos
  have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hg₁_cont : Continuous g₁ := continuous_const.mul hFβ_cont
  have hg₁_bd : ∀ U, |g₁ U| ≤ 1 := by
    intro U
    dsimp [g₁]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hsq3_pos)]
    have hbd := abs_smoothedMarginalRankWitness_le_sqrt_three β ε hY U
    dsimp [Fβ]
    calc
      ((1 : ℝ) / Real.sqrt 3) * |smoothedMarginalRankWitness N L β ε Y U|
          ≤ ((1 : ℝ) / Real.sqrt 3) * Real.sqrt 3 :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 1 := one_div_mul_cancel hsq3_ne
  have hg₁_loc : ∀ U₁ U₂, (∀ e ∈ B_box, U₁ e = U₂ e) → g₁ U₁ = g₁ U₂ := by
    intro U₁ U₂ heq
    dsimp [g₁, Fβ]
    unfold smoothedMarginalRankWitness
    rw [hY_loc U₁ U₂ heq]
  have hpair_scaled := htv_pair g₁ g₁ hg₁_cont hg₁_cont hg₁_bd hg₁_bd hg₁_loc hg₁_loc
  have hpair_Fβ :
      |wilsonExpectation N L β
          (fun U => Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) -
        weightedGlobalExpectation W
          (fun U => Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U))| ≤
        (3 : ℝ) * δ_tv := by
    have hscale_β :
        wilsonExpectation N L β
          (fun U => g₁ (siteReflectConfig U) * g₁ (timeShiftConfig (τ : ZMod (L 0)) U)) =
        ((1 : ℝ) / 3) *
          wilsonExpectation N L β
            (fun U => Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) := by
      have hfun :
          (fun U => g₁ (siteReflectConfig U) * g₁ (timeShiftConfig (τ : ZMod (L 0)) U)) =
            fun U =>
              ((1 : ℝ) / 3) *
                (Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) := by
        funext U
        dsimp [g₁]
        have h3 : ((1 : ℝ) / Real.sqrt 3) * ((1 : ℝ) / Real.sqrt 3) = (1 : ℝ) / 3 := by
          field_simp [hsq3_ne]
          nlinarith [hsq3_sq]
        calc
          (((1 : ℝ) / Real.sqrt 3) * Fβ (siteReflectConfig U)) *
              (((1 : ℝ) / Real.sqrt 3) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U))
              = (((1 : ℝ) / Real.sqrt 3) * ((1 : ℝ) / Real.sqrt 3)) *
                  (Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) := by ring
          _ = ((1 : ℝ) / 3) *
                (Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) := by rw [h3]
      rw [hfun, wExp_const_mul_m59 β ((1 : ℝ) / 3) _]
    have hscale_W :
        weightedGlobalExpectation W
          (fun U => g₁ (siteReflectConfig U) * g₁ (timeShiftConfig (τ : ZMod (L 0)) U)) =
        ((1 : ℝ) / 3) *
          weightedGlobalExpectation W
            (fun U => Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) := by
      have hfun :
          (fun U => g₁ (siteReflectConfig U) * g₁ (timeShiftConfig (τ : ZMod (L 0)) U)) =
            fun U =>
              ((1 : ℝ) / 3) *
                (Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) := by
        funext U
        dsimp [g₁]
        have h3 : ((1 : ℝ) / Real.sqrt 3) * ((1 : ℝ) / Real.sqrt 3) = (1 : ℝ) / 3 := by
          field_simp [hsq3_ne]
          nlinarith [hsq3_sq]
        calc
          (((1 : ℝ) / Real.sqrt 3) * Fβ (siteReflectConfig U)) *
              (((1 : ℝ) / Real.sqrt 3) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U))
              = (((1 : ℝ) / Real.sqrt 3) * ((1 : ℝ) / Real.sqrt 3)) *
                  (Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) := by ring
          _ = ((1 : ℝ) / 3) *
                (Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) := by rw [h3]
      unfold weightedGlobalExpectation
      rw [hfun, weightedRegionProject_const_mul W Finset.univ ((1 : ℝ) / 3) _ U₀]
    rw [hscale_β, hscale_W, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      at hpair_scaled
    linarith
  -- Step 3: Under `𝔼_W`, `|Fβ(Θ U) Fβ(T_τ U) - FW(Θ U) FW(T_τ U)| ≤ 6 · δ_tv`
  have hW_inner_diff :
      |weightedGlobalExpectation W
          (fun U => Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) -
        weightedReflectedShiftedCorrelator N L W FW τ| ≤
        (6 : ℝ) * δ_tv := by
    have hpt : ∀ U : GaugeConfig N L,
        |Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U) -
            FW (siteReflectConfig U) * FW (timeShiftConfig (τ : ZMod (L 0)) U)| ≤
          (6 : ℝ) * δ_tv := by
      intro U
      set U_m := siteReflectConfig U
      set U_p := timeShiftConfig (τ : ZMod (L 0)) U
      have hb₁ : |Fβ U_p| ≤ Real.sqrt 3 :=
        abs_smoothedMarginalRankWitness_le_sqrt_three β ε hY U_p
      have ha₂ : |FW U_m| ≤ Real.sqrt 3 :=
        abs_weightedSmoothedMarginalRankWitness_le_sqrt_three hW_cont hW_pos ε hY U_m
      have hm := hF_diff U_m
      have hp := hF_diff U_p
      have hid : Fβ U_m * Fβ U_p - FW U_m * FW U_p =
          (Fβ U_m - FW U_m) * Fβ U_p + FW U_m * (Fβ U_p - FW U_p) := by ring
      rw [hid]
      have h1 : |(Fβ U_m - FW U_m) * Fβ U_p| ≤ (3 : ℝ) * δ_tv := by
        rw [abs_mul]
        calc
          |Fβ U_m - FW U_m| * |Fβ U_p|
              ≤ (Real.sqrt 3 * δ_tv) * Real.sqrt 3 :=
                mul_le_mul hm hb₁ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) hδ_nn)
          _ = (Real.sqrt 3 * Real.sqrt 3) * δ_tv := by ring
          _ = (3 : ℝ) * δ_tv := by rw [hsq3_sq]
      have h2 : |FW U_m * (Fβ U_p - FW U_p)| ≤ (3 : ℝ) * δ_tv := by
        rw [abs_mul]
        calc
          |FW U_m| * |Fβ U_p - FW U_p|
              ≤ Real.sqrt 3 * (Real.sqrt 3 * δ_tv) :=
                mul_le_mul ha₂ hp (abs_nonneg _) (Real.sqrt_nonneg 3)
          _ = (Real.sqrt 3 * Real.sqrt 3) * δ_tv := by ring
          _ = (3 : ℝ) * δ_tv := by rw [hsq3_sq]
      linarith [abs_add_le ((Fβ U_m - FW U_m) * Fβ U_p) (FW U_m * (Fβ U_p - FW U_p))]
    unfold weightedReflectedShiftedCorrelator weightedGlobalExpectation
    have hc1 : Continuous (fun U => Fβ (siteReflectConfig U) * Fβ (timeShiftConfig (τ : ZMod (L 0)) U)) :=
      (hFβ_cont.comp continuous_siteReflectConfig).mul (hFβ_cont.comp (continuous_timeShiftConfig _))
    have hc2 : Continuous (fun U => FW (siteReflectConfig U) * FW (timeShiftConfig (τ : ZMod (L 0)) U)) :=
      (hFW_cont.comp continuous_siteReflectConfig).mul (hFW_cont.comp (continuous_timeShiftConfig _))
    rw [← weightedRegionProject_sub hW_cont Finset.univ hc1 hc2 U₀]
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← weightedRegionProject_const hW_cont hW_pos Finset.univ (-((6 : ℝ) * δ_tv)) U₀]
      exact weightedRegionProject_mono hW_cont hW_pos Finset.univ continuous_const (hc1.sub hc2) U₀
        fun U => (abs_le.mp (hpt U)).1
    · rw [← weightedRegionProject_const hW_cont hW_pos Finset.univ ((6 : ℝ) * δ_tv) U₀]
      exact weightedRegionProject_mono hW_cont hW_pos Finset.univ (hc1.sub hc2) continuous_const U₀
        fun U => (abs_le.mp (hpt U)).2
  rw [osCorrelator_smoothedMarginalRankWitness_eq_expectation β ε hY τ]
  have h1 := (abs_le.mp hpair_Fβ).1
  have h2 := (abs_le.mp hW_inner_diff).1
  dsimp [Fβ, FW] at h1 h2
  linarith

/-- **Intrinsic Two-Threshold Quantile Quadrant Concordance Lower Bound for `(U)` (`163334Z` §2)**:
Suppose for thresholds `t_lo ≤ t_hi` and `1 / 2 ≤ α` (`0 < ε`), `Y : GaugeConfig N L → ℝ` admits:
- continuous `[0, 1]`-valued bulk CDF envelopes `φ_lo` (vanishing where `Y U > t_hi - ε`) and `φ_hi`
  (vanishing where `Y U < t_lo + ε`) with `α ≤ 𝔼_β[φ_lo]` and `α ≤ 𝔼_β[φ_hi]`, and
- continuous `[0, 1]`-valued extreme-tail witnesses `χ_lo` (vanishing where `Y U > t_lo - ε`) and
  `χ_hi` (vanishing where `Y U < t_hi + ε`).
Then whenever reflected-translated concordance
`𝔼_β[χ_hi(Θ U) χ_hi(T_τ U) + χ_lo(Θ U) χ_lo(T_τ U)] ≥ q_conc`,
`osCorrelator N L β F_ε τ ≥ 3 (2 α - 1)² q_conc - 3 (1 - q_conc)`. -/
theorem osCorrelator_smoothedMarginalRankWitness_ge_of_threshold_concordance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β t_lo t_hi : ℝ) (ht : t_lo ≤ t_hi) {ε α q_conc : ℝ}
    (hε : 0 < ε) (hα_ge : (1 : ℝ) / 2 ≤ α)
    {Y φ_lo φ_hi χ_lo χ_hi : GaugeConfig N L → ℝ}
    (hY : Continuous Y)
    (hφ_lo : Continuous φ_lo) (hφ_hi : Continuous φ_hi)
    (hχ_lo : Continuous χ_lo) (hχ_hi : Continuous χ_hi)
    (hφ_lo_bd : ∀ U, 0 ≤ φ_lo U ∧ φ_lo U ≤ 1)
    (hφ_hi_bd : ∀ U, 0 ≤ φ_hi U ∧ φ_hi U ≤ 1)
    (hlo_bounds : ∀ U, 0 ≤ χ_lo U ∧ χ_lo U ≤ 1)
    (hhi_bounds : ∀ U, 0 ≤ χ_hi U ∧ χ_hi U ≤ 1)
    (hφ_lo_supp : ∀ U, t_hi - ε < Y U → φ_lo U = 0)
    (hφ_hi_supp : ∀ U, Y U < t_lo + ε → φ_hi U = 0)
    (hlo_supp : ∀ U, t_lo - ε < Y U → χ_lo U = 0)
    (hhi_supp : ∀ U, Y U < t_hi + ε → χ_hi U = 0)
    (hlo_mass : α ≤ wilsonExpectation N L β φ_lo)
    (hhi_mass : α ≤ wilsonExpectation N L β φ_hi)
    (τ : ℕ)
    (hconc :
      q_conc ≤
        wilsonExpectation N L β
          (fun U =>
            χ_hi (siteReflectConfig U) * χ_hi (timeShiftConfig (τ : ZMod (L 0)) U) +
              χ_lo (siteReflectConfig U) * χ_lo (timeShiftConfig (τ : ZMod (L 0)) U))) :
    (3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) * q_conc - (3 : ℝ) * (1 - q_conc) ≤
      osCorrelator N L β (smoothedMarginalRankWitness N L β ε Y) τ := by
  let F := smoothedMarginalRankWitness N L β ε Y
  have hF_cont : Continuous F := continuous_smoothedMarginalRankWitness β hε hY
  have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2α_nn : 0 ≤ (2 : ℝ) * α - 1 := by
    have hm := mul_le_mul_of_nonneg_left hα_ge (by norm_num : (0 : ℝ) ≤ 2)
    have hid : (2 : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [hid] at hm
    linarith
  -- Upper tail lower bound: `Y U ≥ t_hi + ε → F U ≥ √3 (2 α - 1)`
  have hF_hi : ∀ U, t_hi + ε ≤ Y U → Real.sqrt 3 * ((2 : ℝ) * α - 1) ≤ F U := by
    intro U hYU
    have hck : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε (Y U - Y U')) :=
      (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
    have hpt : ∀ U', (2 : ℝ) * φ_lo U' - 1 ≤ smoothRankKernel ε (Y U - Y U') := by
      intro U'
      rcases lt_or_ge (t_hi - ε) (Y U') with hgt | hgt
      · rw [hφ_lo_supp U' hgt, mul_zero, zero_sub]
        exact (abs_le.mp (abs_smoothRankKernel_le_one ε _)).1
      · have hdiff_ge : ε ≤ Y U - Y U' := by linarith
        have hdiv_ge : (1 : ℝ) ≤ (Y U - Y U') / ε := by
          rw [one_le_div hε]; exact hdiff_ge
        have hkern_eq : smoothRankKernel ε (Y U - Y U') = 1 := by
          unfold smoothRankKernel
          rw [min_eq_left hdiv_ge, max_eq_right (by norm_num)]
        rw [hkern_eq]
        linarith [(hφ_lo_bd U').2]
    have hexp_ge :
        (2 : ℝ) * wilsonExpectation N L β φ_lo - 1 ≤
          wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U - Y U')) := by
      have hlhs :
          (2 : ℝ) * wilsonExpectation N L β φ_lo - 1 =
            wilsonExpectation N L β (fun U' => (2 : ℝ) * φ_lo U' - (1 : ℝ)) := by
        rw [wExp_sub_m59 β (f := fun U' => (2 : ℝ) * φ_lo U') (g := fun _ => (1 : ℝ))
          (continuous_const.mul hφ_lo) continuous_const,
          wExp_const_mul_m59 β (2 : ℝ) φ_lo,
          wExp_const_m59 β (1 : ℝ)]
      rw [hlhs]
      exact wExp_mono_m59 β ((continuous_const.mul hφ_lo).sub continuous_const) hck hpt
    dsimp [F]
    unfold smoothedMarginalRankWitness
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3)
    linarith
  -- Lower tail upper bound: `Y U ≤ t_lo - ε → F U ≤ -√3 (2 α - 1)`
  have hF_lo : ∀ U, Y U ≤ t_lo - ε → F U ≤ -(Real.sqrt 3 * ((2 : ℝ) * α - 1)) := by
    intro U hYU
    have hck : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε (Y U - Y U')) :=
      (continuous_smoothRankKernel_pair ε).comp (continuous_const.prodMk hY)
    have hpt : ∀ U', smoothRankKernel ε (Y U - Y U') ≤ 1 - (2 : ℝ) * φ_hi U' := by
      intro U'
      rcases lt_or_ge (Y U') (t_lo + ε) with hlt | hlt
      · rw [hφ_hi_supp U' hlt, mul_zero, sub_zero]
        exact (abs_le.mp (abs_smoothRankKernel_le_one ε _)).2
      · have hdiff_le : Y U - Y U' ≤ -ε := by linarith
        have hdiv_le : (Y U - Y U') / ε ≤ -1 := by
          rw [div_le_iff₀ hε]; linarith
        have hkern_eq : smoothRankKernel ε (Y U - Y U') = -1 := by
          unfold smoothRankKernel
          rw [min_eq_right (by linarith), max_eq_left hdiv_le]
        rw [hkern_eq]
        linarith [(hφ_hi_bd U').2]
    have hexp_le :
        wilsonExpectation N L β (fun U' => smoothRankKernel ε (Y U - Y U')) ≤
          1 - (2 : ℝ) * wilsonExpectation N L β φ_hi := by
      have hrhs :
          1 - (2 : ℝ) * wilsonExpectation N L β φ_hi =
            wilsonExpectation N L β (fun U' => (1 : ℝ) - (2 : ℝ) * φ_hi U') := by
        rw [wExp_sub_m59 β (f := fun _ => (1 : ℝ)) (g := fun U' => (2 : ℝ) * φ_hi U')
          continuous_const (continuous_const.mul hφ_hi),
          wExp_const_m59 β (1 : ℝ),
          wExp_const_mul_m59 β (2 : ℝ) φ_hi]
      rw [hrhs]
      exact wExp_mono_m59 β hck (continuous_const.sub (continuous_const.mul hφ_hi)) hpt
    dsimp [F]
    unfold smoothedMarginalRankWitness
    have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg 3)
    have hmass_ineq : 1 - (2 : ℝ) * wilsonExpectation N L β φ_hi ≤ -((2 : ℝ) * α - 1) := by
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmass_ineq (Real.sqrt_nonneg 3)
    linarith
  -- Pointwise lower bound across all configurations `U`
  let c : GaugeConfig N L → ℝ := fun U =>
    χ_hi (siteReflectConfig U) * χ_hi (timeShiftConfig (τ : ZMod (L 0)) U) +
      χ_lo (siteReflectConfig U) * χ_lo (timeShiftConfig (τ : ZMod (L 0)) U)
  have hpt_all : ∀ U : GaugeConfig N L,
      (3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) * c U - (3 : ℝ) * (1 - c U) ≤
        F (siteReflectConfig U) * F (timeShiftConfig (τ : ZMod (L 0)) U) := by
    intro U
    set U_m := siteReflectConfig U
    set U_p := timeShiftConfig (τ : ZMod (L 0)) U
    have hfloor : -(3 : ℝ) ≤ F U_m * F U_p := by
      have habs_m := abs_smoothedMarginalRankWitness_le_sqrt_three β ε hY U_m
      have habs_p := abs_smoothedMarginalRankWitness_le_sqrt_three β ε hY U_p
      have habs_prod : |F U_m * F U_p| ≤ 3 := by
        rw [abs_mul]
        calc
          |F U_m| * |F U_p| ≤ Real.sqrt 3 * Real.sqrt 3 :=
            mul_le_mul habs_m habs_p (abs_nonneg _) (Real.sqrt_nonneg 3)
          _ = 3 := hsq3_sq
      exact (abs_le.mp habs_prod).1
    rcases le_or_gt (t_hi + ε) (Y U_m) with hhi_m | hhi_m
    · have hlo_m0 : χ_lo U_m = 0 := hlo_supp U_m (by linarith)
      rcases le_or_gt (t_hi + ε) (Y U_p) with hhi_p | hhi_p
      · have hc_le1 : c U ≤ 1 := by
          dsimp [c]; rw [hlo_m0, zero_mul, add_zero]
          nlinarith [(hhi_bounds U_m).1, (hhi_bounds U_m).2, (hhi_bounds U_p).1, (hhi_bounds U_p).2]
        have hFm := hF_hi U_m hhi_m
        have hFp := hF_hi U_p hhi_p
        have hprod_ge :
            (3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) ≤ F U_m * F U_p := by
          calc
            (3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2)
                = (Real.sqrt 3 * ((2 : ℝ) * α - 1)) * (Real.sqrt 3 * ((2 : ℝ) * α - 1)) := by
                  nlinarith [hsq3_sq]
            _ ≤ F U_m * F U_p :=
                mul_le_mul hFm hFp (mul_nonneg (Real.sqrt_nonneg 3) h2α_nn)
                  (le_trans (mul_nonneg (Real.sqrt_nonneg 3) h2α_nn) hFm)
        nlinarith [sq_nonneg ((2 : ℝ) * α - 1), hc_le1]
      · have hhi_p0 : χ_hi U_p = 0 := hhi_supp U_p hhi_p
        have hc0 : c U = 0 := by dsimp [c]; rw [hlo_m0, hhi_p0]; ring
        rw [hc0]; linarith
    · have hhi_m0 : χ_hi U_m = 0 := hhi_supp U_m hhi_m
      rcases le_or_gt (Y U_m) (t_lo - ε) with hlo_m | hlo_m
      · rcases le_or_gt (Y U_p) (t_lo - ε) with hlo_p | hlo_p
        · have hc_le1 : c U ≤ 1 := by
            dsimp [c]; rw [hhi_m0, zero_mul, zero_add]
            nlinarith [(hlo_bounds U_m).1, (hlo_bounds U_m).2, (hlo_bounds U_p).1, (hlo_bounds U_p).2]
          have hFm := hF_lo U_m hlo_m
          have hFp := hF_lo U_p hlo_p
          have hFm_neg : Real.sqrt 3 * ((2 : ℝ) * α - 1) ≤ -F U_m := by linarith
          have hFp_neg : Real.sqrt 3 * ((2 : ℝ) * α - 1) ≤ -F U_p := by linarith
          have hprod_ge :
              (3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) ≤ F U_m * F U_p := by
            calc
              (3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2)
                  = (Real.sqrt 3 * ((2 : ℝ) * α - 1)) * (Real.sqrt 3 * ((2 : ℝ) * α - 1)) := by
                    nlinarith [hsq3_sq]
              _ ≤ (-F U_m) * (-F U_p) :=
                  mul_le_mul hFm_neg hFp_neg (mul_nonneg (Real.sqrt_nonneg 3) h2α_nn)
                    (le_trans (mul_nonneg (Real.sqrt_nonneg 3) h2α_nn) hFm_neg)
              _ = F U_m * F U_p := by ring
          nlinarith [sq_nonneg ((2 : ℝ) * α - 1), hc_le1]
        · have hlo_p0 : χ_lo U_p = 0 := hlo_supp U_p hlo_p
          have hc0 : c U = 0 := by dsimp [c]; rw [hhi_m0, hlo_p0]; ring
          rw [hc0]; linarith
      · have hlo_m0 : χ_lo U_m = 0 := hlo_supp U_m hlo_m
        have hc0 : c U = 0 := by dsimp [c]; rw [hhi_m0, hlo_m0]; ring
        rw [hc0]; linarith
  -- Integrate `hpt_all` over `μ_β`
  rw [osCorrelator_smoothedMarginalRankWitness_eq_expectation β ε hY τ]
  have hc_cont : Continuous c :=
    ((hχ_hi.comp continuous_siteReflectConfig).mul (hχ_hi.comp (continuous_timeShiftConfig _))).add
      ((hχ_lo.comp continuous_siteReflectConfig).mul (hχ_lo.comp (continuous_timeShiftConfig _)))
  have hlhs_eval :
      wilsonExpectation N L β
        (fun U => ((3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) + 3) * c U - (3 : ℝ)) =
        ((3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) + 3) * wilsonExpectation N L β c - (3 : ℝ) := by
    rw [wExp_sub_m59 β
      (f := fun U => ((3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) + 3) * c U)
      (g := fun _ => (3 : ℝ))
      (continuous_const.mul hc_cont) continuous_const,
      wExp_const_mul_m59 β _ c,
      wExp_const_m59 β (3 : ℝ)]
  have hint_ge :
      ((3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) + 3) * wilsonExpectation N L β c - (3 : ℝ) ≤
        wilsonExpectation N L β
          (fun U => F (siteReflectConfig U) * F (timeShiftConfig (τ : ZMod (L 0)) U)) := by
    rw [← hlhs_eval]
    exact wExp_mono_m59 β ((continuous_const.mul hc_cont).sub continuous_const)
      ((hF_cont.comp continuous_siteReflectConfig).mul (hF_cont.comp (continuous_timeShiftConfig _)))
      fun U => by
        have h := hpt_all U
        linarith
  have hslope_nn : 0 ≤ (3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) + 3 := by
    nlinarith [sq_nonneg ((2 : ℝ) * α - 1)]
  have hmono_q :
      ((3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) + 3) * q_conc ≤
        ((3 : ℝ) * (((2 : ℝ) * α - 1) ^ 2) + 3) * wilsonExpectation N L β c :=
    mul_le_mul_of_nonneg_left hconc hslope_nn
  linarith

/-! ## Section 4: Upgraded Continuum Two-Scale Master Bridge via Two-Box Marginal Comparison -/

/-- **Upgraded Continuum OS Hilbert Space & Two-Sided Mass Gap Bridge via Volume-Free Two-Box
Marginal Comparison (`#504`)**:
Combines `HasJointPatchShellCoercivity` (`(J)`, verifiable via `hasJointPatchShellCoercivity_of_perronSchur_certificate`,
`hasJointPatchShellCoercivity_of_positive_lyapunov`, or `hasJointPatchShellCoercivity_of_weightedModel_enclosure`)
with **4D-volume-free two-box marginal comparison** for `(U)` on `openBoxFlowPlaquetteDefect`:
if along the continuum scaling sequence `k → ∞` there exist local reference densities `W_k > 0`
approximating Wilson measure `μ_{β_k}` to tolerance `δ_tv_k` on single/double open-box observables
with `weightedReflectedShiftedCorrelator ... - 9 · δ_tv_k ≥ c_uv > 0`, then a non-trivial continuum
Osterwalder–Schrader Hilbert space exists with strictly positive two-sided physical mass gap
`0 < (-ln q_J) / d_blk ≤ m_gap ≤ (-ln c_uv) / δ`. -/
theorem exists_continuum_osQuotient_massGap_of_jointPatchShell_and_twoBoxMarginalComparison
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk c_uv : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk) (hc_pos : 0 < c_uv)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasJointPatchShellCoercivity N L'
          (canonicalBlockGridCount
            (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2) L')
          (βseq k) ((57 : ℝ) / 1000))
    (B_int_seq : ∀ k, ι → Finset (Link4D (Lseq k)))
    (B_plaq_seq : ∀ k, ι → Finset (Plaquette4D (Lseq k)))
    (hB_plaq : ∀ k α, ∀ p ∈ B_plaq_seq k α, ∀ e ∈ boundaryFinset p,
      IsClosedPosHalfLink (2 * mseq k) e)
    (dtseq : ℕ → ι → ℝ)
    (Sseq : ℕ → ι → ℕ)
    (p₀_seq : ∀ k, ι → Plaquette4D (Lseq k))
    (hp₀ : ∀ k α, ∀ e ∈ boundaryFinset (p₀_seq k α),
      IsClosedPosHalfLink (2 * mseq k) e)
    (εseq : ℕ → ι → ℝ) (hε_pos : ∀ k α, 0 < εseq k α)
    (B_box_seq : ∀ k, Finset (Link4D (Lseq k)))
    (hY_box_loc : ∀ k (U₁ U₂ : GaugeConfig N (Lseq k)),
      (∀ e ∈ B_box_seq k, U₁ e = U₂ e) →
      openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀) U₁ =
      openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀) U₂)
    (Wseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hW_cont : ∀ k, Continuous (Wseq k))
    (hW_pos : ∀ k U, 0 < Wseq k U)
    (δ_tv_seq : ℕ → ℝ) (hδ_tv_nn : ∀ k, 0 ≤ δ_tv_seq k)
    (htv_one : ∀ᶠ k in atTop,
      ∀ g : GaugeConfig N (Lseq k) → ℝ, Continuous g →
        (∀ U, |g U| ≤ 1) →
        (∀ U₁ U₂, (∀ e ∈ B_box_seq k, U₁ e = U₂ e) → g U₁ = g U₂) →
        |wilsonExpectation N (Lseq k) (βseq k) g -
          weightedGlobalExpectation (Wseq k) g| ≤ δ_tv_seq k)
    (htv_pair : ∀ᶠ k in atTop,
      ∀ g₁ g₂ : GaugeConfig N (Lseq k) → ℝ, Continuous g₁ → Continuous g₂ →
        (∀ U, |g₁ U| ≤ 1) → (∀ U, |g₂ U| ≤ 1) →
        (∀ U₁ U₂, (∀ e ∈ B_box_seq k, U₁ e = U₂ e) → g₁ U₁ = g₁ U₂) →
        (∀ U₁ U₂, (∀ e ∈ B_box_seq k, U₁ e = U₂ e) → g₂ U₁ = g₂ U₂) →
        |wilsonExpectation N (Lseq k) (βseq k)
            (fun U => g₁ (siteReflectConfig U) *
              g₂ (timeShiftConfig ((mseq k : ℕ) : ZMod (Lseq k 0)) U)) -
          weightedGlobalExpectation (Wseq k)
            (fun U => g₁ (siteReflectConfig U) *
              g₂ (timeShiftConfig ((mseq k : ℕ) : ZMod (Lseq k 0)) U))| ≤ δ_tv_seq k)
    (hW_correlator : ∀ᶠ k in atTop,
      c_uv + (9 : ℝ) * δ_tv_seq k ≤
        weightedReflectedShiftedCorrelator N (Lseq k) (Wseq k)
          (weightedSmoothedMarginalRankWitness N (Lseq k) (Wseq k) (εseq k α₀)
            (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
              (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)))
          (mseq k)) :
    let q_J : ℝ := jointPatchShellTargetContraction
    let Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ := fun k α =>
      smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α)
        (openBoxFlowPlaquetteDefect hN (B_int_seq k α) (B_plaq_seq k α)
          (dtseq k α) (Sseq k α) (p₀_seq k α))
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => Fseq k α₀
      | some α => Fseq k α
    c_uv ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        0 < (-Real.log q_J) / d_blk ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        c_uv ^ 2 ≤ Γ none none 0 ∧
        Γ none none 0 ≤ 1 ∧
        c_uv ≤ Γ none none 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        (∀ n : ℕ,
          osQuotientShift hΓ hbd n (osChannelClass hΓ none) ≠ 0 ∧
            c_uv ^ (2 * n + 2) ≤
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ none)) ∧
            c_uv ^ (n + 2) ≤ Γ none none n ∧
            Γ none none n ≤ Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          (-Real.log q_J) / d_blk ≤ m_gap ∧
            m_gap ≤ (-Real.log c_uv) / δ ∧
            Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) ∧
        (∀ Ψ : OSQuotientSpace hΓ,
          0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
        (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
          ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
            Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
              Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            osQuotientNormSq hΓ Ψ *
              Real.exp (-2 * ((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) := by
  have hU_witness : ∀ᶠ k in atTop,
      c_uv ≤ osCorrelator N (Lseq k) (βseq k)
        (smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α₀)
          (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
            (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)))
        (mseq k) := by
    filter_upwards [htv_one, htv_pair, hW_correlator] with k h1 h2 hcorr
    have hY_cont : Continuous
        (openBoxFlowPlaquetteDefect (N := N) hN (B_int_seq k α₀) (B_plaq_seq k α₀)
          (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)) :=
      (isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect hN
        (B_int_seq k α₀) (B_plaq_seq k α₀) (hB_plaq k α₀) (dtseq k α₀) (Sseq k α₀)
        (p₀_seq k α₀) (hp₀ k α₀)).continuous
    have hcmp := osCorrelator_smoothedMarginalRankWitness_ge_of_twoBox_marginal_tv
      (βseq k) (hε_pos k α₀) (hδ_tv_nn k) (B_box_seq k) hY_cont (hY_box_loc k)
      (hW_cont k) (hW_pos k) (mseq k) h1 h2
    linarith
  exact exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank
    hN hΛ hδ hd hc_pos α₀ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh hmacro_J
    B_int_seq B_plaq_seq hB_plaq dtseq Sseq p₀_seq hp₀ εseq hε_pos hU_witness

end TruthMines.YangMills4DMassGap
