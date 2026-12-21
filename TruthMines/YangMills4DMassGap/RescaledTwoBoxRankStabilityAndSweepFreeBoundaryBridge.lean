module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TruthMines.YangMills4DMassGap.BoundaryInterfaceReductionAndFiniteTensorEnclosure

/-!
# Rescaled Two-Box Smoothed-Rank Weak-Convergence Stability, Sharp Latent-Factor Gaussian Positivity for `(U)`, and Additive-Loss-Free Sweep-Free 3D-Interface Enclosure for `(J)`

Completes two complementary non-perturbative bridges on the paired `(J) + (U)` route to the
four-dimensional `SU(N)` Yang–Mills mass gap (`163334Z` §§2–3, `164553Z`, `170946Z`, `172419Z`):

1. **Affine Scale/Shift Covariance of `smoothedMarginalRankWitness`, Normalized 4D Wilson Gibbs
   Probability Measure `wilsonProbMeasure`, and Three-Replica Functional Representation (`163334Z` §2)**
   (`smoothRankKernel_div_eq_mul`, `smoothedMarginalRankWitness_affine_rescale`,
   `wilsonProbMeasure`, `integral_wilsonProbMeasure_eq_wilsonExpectation`,
   `twoBoxSmoothedRankFunctional`,
   `osCorrelator_smoothedMarginalRankWitness_eq_rescaledFunctional`):
   - Proves exact affine scale and vacuum-shift invariance
     `smoothedMarginalRankWitness N L β (ε₀ / σ) Y = smoothedMarginalRankWitness N L β ε₀ (σ * Y + μ₀)`
     for all `σ > 0` and `μ₀ ∈ ℝ`, so multiplicative short-distance renormalization
     `σ_k ≍ β_k m_k^4 → ∞` and additive vacuum subtractions `μ_k` are absorbed identically into
     `ε_k = ε₀ / σ_k > 0` while preserving `Z ≡ 1` and `Var_β(F_{ε_k}) ≤ 1`;
   - Constructs the normalized probability measure `wilsonProbMeasure N L β` (`IsProbabilityMeasure`)
     and identifies `osCorrelator N L β (smoothedMarginalRankWitness N L β (ε₀ / σ) Y) τ` with the
     three-replica kernel functional `twoBoxSmoothedRankFunctional`.

2. **Quantitative `L¹`-Coupling / Kantorovich Two-Box Weak-Convergence Stability for `(U)`
   (`163334Z` §2)**
   (`abs_three_mul_smoothRankKernel_prod_sub_le`,
   `abs_twoBoxSmoothedRankFunctional_sub_le`,
   `osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling`):
   - Exploits the global `1 / ε₀` Lipschitz continuity and `[-1, 1]` boundedness of
     `smoothRankKernel ε₀` (requiring **no** atom-free discontinuity-set hypothesis) to prove that
     any `L¹` / Wasserstein-1 coupling of the rescaled 4D lattice open-box defect pair
     `((σ Y + μ₀) ∘ Θ, (σ Y + μ₀) ∘ T_τ)` with any benchmark pair `(X_-, X_+)` transfers a
     positive benchmark correlation `C_{ε₀}(X_-, X_+; X_0) ≥ c_*` directly to the finite-lattice
     Osterwalder–Schrader correlator with explicit error ceiling
     `(3 / ε₀) * (δ_- + δ_+ + 2 * δ_0)`.

3. **Sharp Finite-`ε` Latent-Factor / Correlated `χ²_{D_c}` Smoothed-Rank Positivity (`163334Z` §3)**
   (`smoothRankKernel_mul_self_ge_abs_sub_quarter`, `smoothedRankScore`,
   `smoothedRankScore_cov_self_ge_giniDiff`,
   `twoBoxSmoothedRankFunctional_latentFactor_eq_sq`,
   `twoBoxSmoothedRankFunctional_latentFactor_ge_regression_sq`):
   - Proves `|z| - ε / 4 ≤ smoothRankKernel ε z * z` for all `ε > 0` and `z ∈ ℝ`, yielding the
     distribution-free antisymmetrized dispersion bound
     `(√3 / 2) * (𝔼|X - X'| - ε / 4) ≤ Cov(g_ε(X), X)`;
   - For any conditionally i.i.d. shared-latent-factor pair `(X_-, X_+) = (Φ(Z, ξ_-), Φ(Z, ξ_+))`
     (such as the `D_c = N² - 1` correlated Gaussian magnetic energy `|√|ρ| Z + √(1 - |ρ|) ξ_±|²`
     of `163334Z` §3 with `W(z) = |z|² - D_c`, `𝔼[W²] = 2 D_c`, and regression slope `|ρ|`),
     proves `C_{ε₀}(X_-, X_+; X_-) ≥ (3 ρ² / (4 𝔼[W²])) * (𝔼|X - X'| - ε₀ / 4)² > 0`, recovering
     the exact sharp Hermite constant `a_{D_c} ρ² = (8 / π²) ρ²` (`D_c = 3`) as `ε₀ → 0⁺`.

4. **Plaquette-Product Commutation for `posTaylorAnchorInterfaceWeight`, Additive-Loss-Free
   Sweep-Free 3D-Interface Multiplicative Enclosure for `(J)`, and Unified Continuum Master Bridge**
   (`weightedRegionProject_plaquetteProd_comm_of_plaquetteDisjoint`,
   `weightedRegionProject_posTaylorAnchorInterfaceWeight_comm`,
   `hasJointPatchShellCoercivity_of_sweepFreeBoundaryReducedEnclosure`,
   `hasJointPatchShellCoercivity_of_sweepFreeCanonicalAnchorInterface`,
   `hasJointPatchShellCoercivity_of_sweepFreeCanonicalAnchorInterface_oneMicro`,
   `exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_rescaledCoupling`):
   - Proves `[P_{B_i}^W, P_{B_j}^W] = 0` automatically for `posTaylorAnchorInterfaceWeight` on
     every non-overlapping block pair `2 ≤ gridRangeDist (i - j)` (`20 * k ν ≤ L ν`), and combines
     `hasJointPatchShellCoercivity_iff_boundaryReduced` with variational transfer to achieve the
     **additive-loss-free** multiplicative threshold `sweepFreePatchShellFactor (2 * κ) * θ_fin`
     solely from `O(b³)` boundary-reduced `HasWeightedBoundaryReducedJointPatchShellCoercivity`
     (even at `θ_fin = 57 / 1000` with `2 * κ ≤ 10⁻⁶`, where `jointPatchShellGap > 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix Topology

/-! ## Section 1: Affine Scale/Shift Covariance of `smoothedMarginalRankWitness`, Normalized 4D
Wilson Gibbs Probability Measure, and Three-Replica Functional Representation (`163334Z` §2) -/

/-- Rescaling the smoothing width `ε` by `1 / σ` (`σ > 0`) in `smoothRankKernel` is identical to
rescaling the argument `z` by `σ`. -/
theorem smoothRankKernel_div_eq_mul {ε σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    smoothRankKernel (ε / σ) z = smoothRankKernel ε (σ * z) := by
  unfold smoothRankKernel
  have hdiv : z / (ε / σ) = (σ * z) / ε := by
    have hne : σ ≠ 0 := ne_of_gt hσ
    by_cases hε : ε = 0
    · simp [hε]
    · field_simp [hne, hε]
  rw [hdiv]

/-- **Exact Affine Scale & Vacuum-Shift Covariance of `smoothedMarginalRankWitness` (`163334Z` §2)**:
Multiplicative renormalization `Y ↦ σ * Y` (`σ > 0`) and additive subtractions `+ μ₀` disappear
identically upon setting the smoothing parameter to `ε / σ`. -/
theorem smoothedMarginalRankWitness_affine_rescale
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β ε : ℝ) {σ : ℝ} (hσ : 0 < σ) (μ₀ : ℝ) (Y : GaugeConfig N L → ℝ) :
    smoothedMarginalRankWitness N L β (ε / σ) Y =
      smoothedMarginalRankWitness N L β ε (fun U => σ * Y U + μ₀) := by
  funext U
  unfold smoothedMarginalRankWitness
  congr 2
  funext U'
  rw [smoothRankKernel_div_eq_mul hσ]
  congr 1
  ring

/-- Normalized 4D `SU(N)` Wilson Gibbs probability measure `Z⁻¹ e^{-S_β(U)} dU_Haar` on
`GaugeConfig N L`. -/
noncomputable def wilsonProbMeasure
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    Measure (GaugeConfig N L) :=
  (configHaar N L).withDensity
    (fun U => ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β))

instance instIsProbabilityMeasureWilsonProbMeasure
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    IsProbabilityMeasure (wilsonProbMeasure N L β) := by
  constructor
  unfold wilsonProbMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcont : Continuous (fun U : GaugeConfig N L =>
      boltzmannWeight β U / partitionFunction N L β) :=
    (continuous_boltzmannWeight β).div_const _
  have hint : Integrable (fun U : GaugeConfig N L =>
      boltzmannWeight β U / partitionFunction N L β) (configHaar N L) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ U : GaugeConfig N L, 0 ≤ boltzmannWeight β U / partitionFunction N L β :=
    fun U => div_nonneg (le_of_lt (boltzmannWeight_pos β U))
      (le_of_lt (partitionFunction_pos N L β))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), integral_div]
  change ENNReal.ofReal (partitionFunction N L β / partitionFunction N L β) = 1
  rw [div_self (ne_of_gt (partitionFunction_pos N L β)), ENNReal.ofReal_one]

theorem integral_wilsonProbMeasure_eq_wilsonExpectation
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (g : GaugeConfig N L → ℝ) :
    (∫ U : GaugeConfig N L, g U ∂(wilsonProbMeasure N L β)) =
      wilsonExpectation N L β g := by
  unfold wilsonProbMeasure wilsonExpectation
  have hmeas : Measurable (fun U : GaugeConfig N L =>
      ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β)) :=
    ENNReal.measurable_ofReal.comp (((continuous_boltzmannWeight β).div_const _).measurable)
  have hlt : ∀ᵐ U ∂(configHaar N L),
      ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hrew : (fun U : GaugeConfig N L =>
      (ENNReal.ofReal (boltzmannWeight β U / partitionFunction N L β)).toReal • g U) =
      fun U => (g U * boltzmannWeight β U) / partitionFunction N L β := by
    funext U
    have hnn : 0 ≤ boltzmannWeight β U / partitionFunction N L β :=
      div_nonneg (le_of_lt (boltzmannWeight_pos β U))
        (le_of_lt (partitionFunction_pos N L β))
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    ring
  rw [hrew, integral_div]

theorem osCorrelator_eq_wilsonExpectation_mul_of_mean_zero
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (hmean : wilsonExpectation N L β F = 0) (τ : ℕ) :
    osCorrelator N L β F τ =
      wilsonExpectation N L β
        (fun U => F (siteReflectConfig U) * F (timeShiftConfig (τ : ZMod (L 0)) U)) := by
  unfold osCorrelator
  rw [osCrossCorrelator_eq_sub_mul β hF hF τ, hmean, zero_mul, sub_zero]

/-- **Three-Replica Smoothed-Rank Two-Box Functional on an Arbitrary Measure Space `(Ω, P)`**:
`C_{ε₀}(P; X_-, X_+; X_0) = 3 ∫ (∫ K_{ε₀}(X_- ω - X_0 ω₁) dP(ω₁)) (∫ K_{ε₀}(X_+ ω - X_0 ω₂) dP(ω₂)) dP(ω)`. -/
noncomputable def twoBoxSmoothedRankFunctional
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε₀ : ℝ) (X_minus X_plus X_marg : Ω → ℝ) : ℝ :=
  3 * ∫ ω : Ω,
    (∫ ω₁ : Ω, smoothRankKernel ε₀ (X_minus ω - X_marg ω₁) ∂P) *
      (∫ ω₂ : Ω, smoothRankKernel ε₀ (X_plus ω - X_marg ω₂) ∂P) ∂P

/-- **Exact Identification of Rescaled `osCorrelator` with `twoBoxSmoothedRankFunctional`**:
For every `σ > 0`, `μ₀ ∈ ℝ`, `ε₀ > 0`, `τ : ℕ`, and continuous `Y : GaugeConfig N L → ℝ`,
`osCorrelator N L β (smoothedMarginalRankWitness N L β (ε₀ / σ) Y) τ` coincides identically with
`twoBoxSmoothedRankFunctional` on `wilsonProbMeasure N L β` applied to the rescaled pair
`((σ Y + μ₀) ∘ Θ, (σ Y + μ₀) ∘ T_τ)` and marginal `σ Y + μ₀`. -/
theorem osCorrelator_smoothedMarginalRankWitness_eq_rescaledFunctional
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ε₀ σ : ℝ} (hε₀ : 0 < ε₀) (hσ : 0 < σ) (μ₀ : ℝ)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) (τ : ℕ) :
    osCorrelator N L β (smoothedMarginalRankWitness N L β (ε₀ / σ) Y) τ =
      twoBoxSmoothedRankFunctional (wilsonProbMeasure N L β) ε₀
        (fun U => σ * Y (siteReflectConfig U) + μ₀)
        (fun U => σ * Y (timeShiftConfig (τ : ZMod (L 0)) U) + μ₀)
        (fun U => σ * Y U + μ₀) := by
  let Y_aff : GaugeConfig N L → ℝ := fun U => σ * Y U + μ₀
  have hY_aff : Continuous Y_aff := (continuous_const.mul hY).add continuous_const
  rw [smoothedMarginalRankWitness_affine_rescale β ε₀ hσ μ₀ Y]
  have hF_cont : Continuous (smoothedMarginalRankWitness N L β ε₀ Y_aff) :=
    continuous_smoothedMarginalRankWitness β hε₀ hY_aff
  have hF_zero : wilsonExpectation N L β (smoothedMarginalRankWitness N L β ε₀ Y_aff) = 0 :=
    wilsonExpectation_smoothedMarginalRankWitness_eq_zero β ε₀ hY_aff
  rw [osCorrelator_eq_wilsonExpectation_mul_of_mean_zero β hF_cont hF_zero τ,
    ← integral_wilsonProbMeasure_eq_wilsonExpectation]
  unfold twoBoxSmoothedRankFunctional smoothedMarginalRankWitness
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpt :
      (fun U : GaugeConfig N L =>
        (Real.sqrt 3 * wilsonExpectation N L β
          (fun U' => smoothRankKernel ε₀ (Y_aff (siteReflectConfig U) - Y_aff U'))) *
        (Real.sqrt 3 * wilsonExpectation N L β
          (fun U' => smoothRankKernel ε₀
            (Y_aff (timeShiftConfig (τ : ZMod (L 0)) U) - Y_aff U')))) =
      fun U =>
        3 * ((∫ ω₁, smoothRankKernel ε₀ (Y_aff (siteReflectConfig U) - Y_aff ω₁)
              ∂(wilsonProbMeasure N L β)) *
            (∫ ω₂, smoothRankKernel ε₀
              (Y_aff (timeShiftConfig (τ : ZMod (L 0)) U) - Y_aff ω₂)
              ∂(wilsonProbMeasure N L β))) := by
    funext U
    rw [← integral_wilsonProbMeasure_eq_wilsonExpectation,
      ← integral_wilsonProbMeasure_eq_wilsonExpectation]
    calc
      (Real.sqrt 3 * ∫ ω₁, smoothRankKernel ε₀ (Y_aff (siteReflectConfig U) - Y_aff ω₁)
          ∂(wilsonProbMeasure N L β)) *
        (Real.sqrt 3 * ∫ ω₂, smoothRankKernel ε₀
          (Y_aff (timeShiftConfig (τ : ZMod (L 0)) U) - Y_aff ω₂)
          ∂(wilsonProbMeasure N L β))
          = (Real.sqrt 3 * Real.sqrt 3) *
              ((∫ ω₁, smoothRankKernel ε₀ (Y_aff (siteReflectConfig U) - Y_aff ω₁)
                  ∂(wilsonProbMeasure N L β)) *
                (∫ ω₂, smoothRankKernel ε₀
                  (Y_aff (timeShiftConfig (τ : ZMod (L 0)) U) - Y_aff ω₂)
                  ∂(wilsonProbMeasure N L β))) := by ring
      _ = _ := by rw [hsq3]
  rw [hpt, integral_const_mul]


/-! ## Section 2: Quantitative `L¹`-Coupling / Kantorovich Two-Box Weak-Convergence Stability
for `(U)` (`163334Z` §2) -/

/-- Global `3 / ε₀` Lipschitz bound for the bounded product kernel
`3 * smoothRankKernel ε₀ (a - c) * smoothRankKernel ε₀ (b - d)`. -/
theorem abs_three_mul_smoothRankKernel_prod_sub_le
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    |3 * smoothRankKernel ε₀ (a₁ - c₁) * smoothRankKernel ε₀ (b₁ - d₁) -
        3 * smoothRankKernel ε₀ (a₂ - c₂) * smoothRankKernel ε₀ (b₂ - d₂)| ≤
      (3 / ε₀) * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂|) := by
  set K₁ := smoothRankKernel ε₀ (a₁ - c₁)
  set L₁ := smoothRankKernel ε₀ (b₁ - d₁)
  set K₂ := smoothRankKernel ε₀ (a₂ - c₂)
  set L₂ := smoothRankKernel ε₀ (b₂ - d₂)
  have htele : 3 * K₁ * L₁ - 3 * K₂ * L₂ =
      3 * ((K₁ - K₂) * L₁ + K₂ * (L₁ - L₂)) := by ring
  rw [htele, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have htri : |(K₁ - K₂) * L₁ + K₂ * (L₁ - L₂)| ≤
      |K₁ - K₂| * |L₁| + |K₂| * |L₁ - L₂| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have hL₁_le : |L₁| ≤ 1 := abs_smoothRankKernel_le_one ε₀ (b₁ - d₁)
  have hK₂_le : |K₂| ≤ 1 := abs_smoothRankKernel_le_one ε₀ (a₂ - c₂)
  have hK_diff : |K₁ - K₂| ≤ (|a₁ - a₂| + |c₁ - c₂|) / ε₀ := by
    refine (abs_smoothRankKernel_sub_le hε₀).trans ?_
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hε₀)
    have hsub : (a₁ - c₁) - (a₂ - c₂) = (a₁ - a₂) + (c₂ - c₁) := by ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm c₂ c₁]
  have hL_diff : |L₁ - L₂| ≤ (|b₁ - b₂| + |d₁ - d₂|) / ε₀ := by
    refine (abs_smoothRankKernel_sub_le hε₀).trans ?_
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hε₀)
    have hsub : (b₁ - d₁) - (b₂ - d₂) = (b₁ - b₂) + (d₂ - d₁) := by ring
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm d₂ d₁]
  have h1 : |K₁ - K₂| * |L₁| ≤ |K₁ - K₂| := by
    calc |K₁ - K₂| * |L₁| ≤ |K₁ - K₂| * 1 :=
          mul_le_mul_of_nonneg_left hL₁_le (abs_nonneg _)
      _ = |K₁ - K₂| := mul_one _
  have h2 : |K₂| * |L₁ - L₂| ≤ |L₁ - L₂| := by
    calc |K₂| * |L₁ - L₂| ≤ 1 * |L₁ - L₂| :=
          mul_le_mul_of_nonneg_right hK₂_le (abs_nonneg _)
      _ = |L₁ - L₂| := one_mul _
  have hsum : |K₁ - K₂| + |L₁ - L₂| ≤
      (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂|) / ε₀ := by
    calc |K₁ - K₂| + |L₁ - L₂|
        ≤ (|a₁ - a₂| + |c₁ - c₂|) / ε₀ + (|b₁ - b₂| + |d₁ - d₂|) / ε₀ :=
          add_le_add hK_diff hL_diff
      _ = (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂|) / ε₀ := by ring
  calc
    3 * |(K₁ - K₂) * L₁ + K₂ * (L₁ - L₂)|
        ≤ 3 * ((|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂|) / ε₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ = (3 / ε₀) * (|a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂|) := by ring

private theorem integrable_smoothRankKernel_sub_right
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (ε₀ y : ℝ) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    Integrable (fun ω' : Ω => smoothRankKernel ε₀ (y - X ω')) P := by
  have hae : AEStronglyMeasurable (fun ω' : Ω => smoothRankKernel ε₀ (y - X ω')) P :=
    ((continuous_smoothRankKernel_pair ε₀).measurable.comp_aemeasurable
      (aemeasurable_const.prodMk hX)).aestronglyMeasurable
  exact Integrable.of_bound hae 1 (Filter.Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs]; exact abs_smoothRankKernel_le_one ε₀ _)

private theorem abs_integral_smoothRankKernel_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε₀ y : ℝ) (X : Ω → ℝ) :
    |∫ ω' : Ω, smoothRankKernel ε₀ (y - X ω') ∂P| ≤ 1 := by
  have hnorm : ‖∫ ω' : Ω, smoothRankKernel ε₀ (y - X ω') ∂P‖ ≤
      ∫ _ω' : Ω, (1 : ℝ) ∂P :=
    norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs]; exact abs_smoothRankKernel_le_one ε₀ _)
  rw [Real.norm_eq_abs, integral_const] at hnorm
  simpa using hnorm

private theorem abs_integral_smoothRankKernel_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (y₁ y₂ : ℝ)
    {X₁ X₂ : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : Integrable X₂ P) :
    |(∫ ω' : Ω, smoothRankKernel ε₀ (y₁ - X₁ ω') ∂P) -
        (∫ ω' : Ω, smoothRankKernel ε₀ (y₂ - X₂ ω') ∂P)| ≤
      (|y₁ - y₂| + ∫ ω' : Ω, |X₁ ω' - X₂ ω'| ∂P) / ε₀ := by
  have hi₁ := integrable_smoothRankKernel_sub_right ε₀ y₁ hX₁.aemeasurable
  have hi₂ := integrable_smoothRankKernel_sub_right ε₀ y₂ hX₂.aemeasurable
  rw [← integral_sub hi₁ hi₂]
  have hdiff_int : Integrable (fun ω' : Ω => |X₁ ω' - X₂ ω'|) P :=
    (hX₁.sub hX₂).abs
  have hmaj_int : Integrable (fun ω' : Ω => (|y₁ - y₂| + |X₁ ω' - X₂ ω'|) / ε₀) P :=
    ((integrable_const |y₁ - y₂|).add hdiff_int).div_const ε₀
  have hnorm := norm_integral_le_of_norm_le
    (f := fun ω' : Ω => smoothRankKernel ε₀ (y₁ - X₁ ω') - smoothRankKernel ε₀ (y₂ - X₂ ω'))
    hmaj_int (Filter.Eventually.of_forall fun ω' => by
      rw [Real.norm_eq_abs]
      refine (abs_smoothRankKernel_sub_le (a := y₁ - X₁ ω') (b := y₂ - X₂ ω') hε₀).trans ?_
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hε₀)
      have hsub : (y₁ - X₁ ω') - (y₂ - X₂ ω') = (y₁ - y₂) + (X₂ ω' - X₁ ω') := by ring
      rw [hsub]
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm (X₂ ω') (X₁ ω')])
  rw [Real.norm_eq_abs, integral_div, integral_add (integrable_const _) hdiff_int,
    integral_const] at hnorm
  simpa using hnorm

private theorem continuous_parametric_smoothRankScore
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {X : Ω → ℝ} (hX : Integrable X P) :
    Continuous (fun y : ℝ => ∫ ω' : Ω, smoothRankKernel ε₀ (y - X ω') ∂P) := by
  rw [Metric.continuous_iff]
  intro y δ hδ
  refine ⟨δ * ε₀, mul_pos hδ hε₀, fun y' hy' => ?_⟩
  rw [Real.dist_eq] at hy' ⊢
  have hle := abs_integral_smoothRankKernel_sub_le hε₀ y' y hX hX
  simp only [sub_self, abs_zero, integral_zero, add_zero] at hle
  exact lt_of_le_of_lt hle ((div_lt_iff₀ hε₀).mpr hy')

/-- **Quantitative `L¹`-Coupling Two-Box Stability of `twoBoxSmoothedRankFunctional` (`163334Z` §2)**:
On any probability space `(Ω, P)`, replacing `(Y_minus, Y_plus, Y_marg)` by `(X_minus, X_plus, X_marg)`
perturbs `twoBoxSmoothedRankFunctional P ε₀` by at most
`(3 / ε₀) * (𝔼|Y_- - X_-| + 𝔼|Y_+ - X_+| + 2 𝔼|Y_0 - X_0|)`. -/
theorem abs_twoBoxSmoothedRankFunctional_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {Y_minus Y_plus Y_marg X_minus X_plus X_marg : Ω → ℝ}
    (hYm : Integrable Y_minus P) (hYp : Integrable Y_plus P) (hY0 : Integrable Y_marg P)
    (hXm : Integrable X_minus P) (hXp : Integrable X_plus P) (hX0 : Integrable X_marg P) :
    |twoBoxSmoothedRankFunctional P ε₀ Y_minus Y_plus Y_marg -
        twoBoxSmoothedRankFunctional P ε₀ X_minus X_plus X_marg| ≤
      (3 / ε₀) *
        ((∫ ω, |Y_minus ω - X_minus ω| ∂P) +
          (∫ ω, |Y_plus ω - X_plus ω| ∂P) +
          2 * (∫ ω, |Y_marg ω - X_marg ω| ∂P)) := by
  let gY : ℝ → ℝ := fun y => ∫ ω', smoothRankKernel ε₀ (y - Y_marg ω') ∂P
  let gX : ℝ → ℝ := fun y => ∫ ω', smoothRankKernel ε₀ (y - X_marg ω') ∂P
  have hgY_cont : Continuous gY := continuous_parametric_smoothRankScore hε₀ hY0
  have hgX_cont : Continuous gX := continuous_parametric_smoothRankScore hε₀ hX0
  let FY : Ω → ℝ := fun ω => gY (Y_minus ω) * gY (Y_plus ω)
  let FX : Ω → ℝ := fun ω => gX (X_minus ω) * gX (X_plus ω)
  have hFY_int : Integrable FY P := by
    have hae : AEStronglyMeasurable FY P :=
      ((hgY_cont.measurable.comp_aemeasurable hYm.aemeasurable).mul
        (hgY_cont.measurable.comp_aemeasurable hYp.aemeasurable)).aestronglyMeasurable
    refine Integrable.of_bound hae 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |gY (Y_minus ω)| * |gY (Y_plus ω)|
        ≤ 1 * 1 := mul_le_mul (abs_integral_smoothRankKernel_le_one ε₀ _ _)
            (abs_integral_smoothRankKernel_le_one ε₀ _ _) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hFX_int : Integrable FX P := by
    have hae : AEStronglyMeasurable FX P :=
      ((hgX_cont.measurable.comp_aemeasurable hXm.aemeasurable).mul
        (hgX_cont.measurable.comp_aemeasurable hXp.aemeasurable)).aestronglyMeasurable
    refine Integrable.of_bound hae 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |gX (X_minus ω)| * |gX (X_plus ω)|
        ≤ 1 * 1 := mul_le_mul (abs_integral_smoothRankKernel_le_one ε₀ _ _)
            (abs_integral_smoothRankKernel_le_one ε₀ _ _) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  set δ₀ : ℝ := ∫ ω', |Y_marg ω' - X_marg ω'| ∂P
  have hdm_int : Integrable (fun ω => |Y_minus ω - X_minus ω|) P := (hYm.sub hXm).abs
  have hdp_int : Integrable (fun ω => |Y_plus ω - X_plus ω|) P := (hYp.sub hXp).abs
  have hmaj_int : Integrable
      (fun ω => (|Y_minus ω - X_minus ω| + |Y_plus ω - X_plus ω| + 2 * δ₀) / ε₀) P :=
    (((hdm_int.add hdp_int).add (integrable_const (2 * δ₀)))).div_const ε₀
  unfold twoBoxSmoothedRankFunctional
  change |3 * (∫ ω, FY ω ∂P) - 3 * (∫ ω, FX ω ∂P)| ≤ _
  have hpull : 3 * (∫ ω, FY ω ∂P) - 3 * (∫ ω, FX ω ∂P) =
      3 * ∫ ω, (FY ω - FX ω) ∂P := by
    rw [integral_sub hFY_int hFX_int]; ring
  rw [hpull, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hnorm := norm_integral_le_of_norm_le (f := fun ω => FY ω - FX ω) hmaj_int
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      have htele : gY (Y_minus ω) * gY (Y_plus ω) - gX (X_minus ω) * gX (X_plus ω) =
          (gY (Y_minus ω) - gX (X_minus ω)) * gY (Y_plus ω) +
            gX (X_minus ω) * (gY (Y_plus ω) - gX (X_plus ω)) := by ring
      rw [htele]
      have h1 : |gY (Y_minus ω) - gX (X_minus ω)| ≤ (|Y_minus ω - X_minus ω| + δ₀) / ε₀ :=
        abs_integral_smoothRankKernel_sub_le hε₀ (Y_minus ω) (X_minus ω) hY0 hX0
      have h2 : |gY (Y_plus ω) - gX (X_plus ω)| ≤ (|Y_plus ω - X_plus ω| + δ₀) / ε₀ :=
        abs_integral_smoothRankKernel_sub_le hε₀ (Y_plus ω) (X_plus ω) hY0 hX0
      have hb1 : |gY (Y_plus ω)| ≤ 1 := abs_integral_smoothRankKernel_le_one ε₀ _ _
      have hb2 : |gX (X_minus ω)| ≤ 1 := abs_integral_smoothRankKernel_le_one ε₀ _ _
      have htri : |(gY (Y_minus ω) - gX (X_minus ω)) * gY (Y_plus ω) +
          gX (X_minus ω) * (gY (Y_plus ω) - gX (X_plus ω))| ≤
          |gY (Y_minus ω) - gX (X_minus ω)| + |gY (Y_plus ω) - gX (X_plus ω)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m1 : |gY (Y_minus ω) - gX (X_minus ω)| * |gY (Y_plus ω)| ≤
            |gY (Y_minus ω) - gX (X_minus ω)| * 1 :=
          mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
        have m2 : |gX (X_minus ω)| * |gY (Y_plus ω) - gX (X_plus ω)| ≤
            1 * |gY (Y_plus ω) - gX (X_plus ω)| :=
          mul_le_mul_of_nonneg_right hb2 (abs_nonneg _)
        linarith
      calc |(gY (Y_minus ω) - gX (X_minus ω)) * gY (Y_plus ω) +
              gX (X_minus ω) * (gY (Y_plus ω) - gX (X_plus ω))|
          ≤ (|Y_minus ω - X_minus ω| + δ₀) / ε₀ + (|Y_plus ω - X_plus ω| + δ₀) / ε₀ :=
            htri.trans (add_le_add h1 h2)
        _ = (|Y_minus ω - X_minus ω| + |Y_plus ω - X_plus ω| + 2 * δ₀) / ε₀ := by ring)
  rw [Real.norm_eq_abs, integral_div,
    integral_add (f := fun ω => |Y_minus ω - X_minus ω| + |Y_plus ω - X_plus ω|)
      (g := fun _ => 2 * δ₀) (hdm_int.add hdp_int) (integrable_const (2 * δ₀)),
    integral_add (f := fun ω => |Y_minus ω - X_minus ω|)
      (g := fun ω => |Y_plus ω - X_plus ω|) hdm_int hdp_int,
    integral_const] at hnorm
  have hnorm' : |∫ ω, (FY ω - FX ω) ∂P| ≤
      ((∫ ω, |Y_minus ω - X_minus ω| ∂P) +
        (∫ ω, |Y_plus ω - X_plus ω| ∂P) + 2 * δ₀) / ε₀ := by
    simpa using hnorm
  calc
    3 * |∫ ω, (FY ω - FX ω) ∂P|
        ≤ 3 * (((∫ ω, |Y_minus ω - X_minus ω| ∂P) +
            (∫ ω, |Y_plus ω - X_plus ω| ∂P) + 2 * δ₀) / ε₀) :=
          mul_le_mul_of_nonneg_left hnorm' (by norm_num)
    _ = (3 / ε₀) *
          ((∫ ω, |Y_minus ω - X_minus ω| ∂P) +
            (∫ ω, |Y_plus ω - X_plus ω| ∂P) + 2 * δ₀) := by ring

/-- **Two-Box Rescaled Coupling Lower Bound for `osCorrelator` (`(U)` Stability, `163334Z` §2)**:
Given any probability space `(Ω, P)` carrying a realization `π_lat : Ω → GaugeConfig N L` of the
4D Wilson Gibbs ensemble (`∀ g, Continuous g → ∫ g (π_lat ω) dP = wilsonExpectation N L β g`)
coupled to a benchmark two-box pair `(X_minus, X_plus)` and marginal `X_marg`, the rescaled
smoothed-rank Osterwalder–Schrader correlator at smoothing parameter `ε₀ / σ` satisfies:
`C_{ε₀}(P; X_-, X_+; X_0) - (3 / ε₀) * (δ_- + δ_+ + 2 δ_0) ≤ osCorrelator N L β (F_{ε₀ / σ}(Y)) τ`. -/
theorem osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) {ε₀ σ : ℝ} (hε₀ : 0 < ε₀) (hσ : 0 < σ) (μ₀ : ℝ)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) (τ : ℕ)
    {π_lat : Ω → GaugeConfig N L} (hπ_meas : AEMeasurable π_lat P)
    (hπ_law : ∀ g : GaugeConfig N L → ℝ, Continuous g →
      (∫ ω : Ω, g (π_lat ω) ∂P) = wilsonExpectation N L β g)
    {X_minus X_plus X_marg : Ω → ℝ}
    (hXm : Integrable X_minus P) (hXp : Integrable X_plus P) (hX0 : Integrable X_marg P) :
    twoBoxSmoothedRankFunctional P ε₀ X_minus X_plus X_marg -
        (3 / ε₀) *
          ((∫ ω, |(σ * Y (siteReflectConfig (π_lat ω)) + μ₀) - X_minus ω| ∂P) +
            (∫ ω, |(σ * Y (timeShiftConfig (τ : ZMod (L 0)) (π_lat ω)) + μ₀) - X_plus ω| ∂P) +
            2 * (∫ ω, |(σ * Y (π_lat ω) + μ₀) - X_marg ω| ∂P)) ≤
      osCorrelator N L β (smoothedMarginalRankWitness N L β (ε₀ / σ) Y) τ := by
  let Y_aff : GaugeConfig N L → ℝ := fun U => σ * Y U + μ₀
  have hY_aff : Continuous Y_aff := (continuous_const.mul hY).add continuous_const
  let Ym : Ω → ℝ := fun ω => Y_aff (siteReflectConfig (π_lat ω))
  let Yp : Ω → ℝ := fun ω => Y_aff (timeShiftConfig (τ : ZMod (L 0)) (π_lat ω))
  let Y0 : Ω → ℝ := fun ω => Y_aff (π_lat ω)
  obtain ⟨C_Y, hC_Y⟩ : ∃ C_Y : ℝ, ∀ U : GaugeConfig N L, ‖Y_aff U‖ ≤ C_Y :=
    isCompact_univ.exists_bound_of_continuousOn hY_aff.continuousOn
      |> fun ⟨C, hC⟩ => ⟨C, fun U => hC U (Set.mem_univ U)⟩
  have hYm_int : Integrable Ym P :=
    Integrable.of_bound
      ((hY_aff.comp continuous_siteReflectConfig).measurable.comp_aemeasurable hπ_meas).aestronglyMeasurable
      C_Y (Filter.Eventually.of_forall fun _ => hC_Y _)
  have hYp_int : Integrable Yp P :=
    Integrable.of_bound
      ((hY_aff.comp (continuous_timeShiftConfig _)).measurable.comp_aemeasurable hπ_meas).aestronglyMeasurable
      C_Y (Filter.Eventually.of_forall fun _ => hC_Y _)
  have hY0_int : Integrable Y0 P :=
    Integrable.of_bound
      (hY_aff.measurable.comp_aemeasurable hπ_meas).aestronglyMeasurable
      C_Y (Filter.Eventually.of_forall fun _ => hC_Y _)
  have hpull_eq :
      osCorrelator N L β (smoothedMarginalRankWitness N L β (ε₀ / σ) Y) τ =
        twoBoxSmoothedRankFunctional P ε₀ Ym Yp Y0 := by
    rw [osCorrelator_smoothedMarginalRankWitness_eq_rescaledFunctional β hε₀ hσ μ₀ hY τ]
    unfold twoBoxSmoothedRankFunctional
    congr 1
    have hinner : ∀ y : ℝ,
        (∫ U' : GaugeConfig N L, smoothRankKernel ε₀ (y - Y_aff U')
            ∂(wilsonProbMeasure N L β)) =
          ∫ ω' : Ω, smoothRankKernel ε₀ (y - Y0 ω') ∂P := by
      intro y
      rw [integral_wilsonProbMeasure_eq_wilsonExpectation]
      have hc : Continuous (fun U' : GaugeConfig N L => smoothRankKernel ε₀ (y - Y_aff U')) :=
        (continuous_smoothRankKernel_pair ε₀).comp (continuous_const.prodMk hY_aff)
      exact (hπ_law _ hc).symm
    let G_lat : GaugeConfig N L → ℝ := fun U =>
      (∫ U₁, smoothRankKernel ε₀ (Y_aff (siteReflectConfig U) - Y_aff U₁)
          ∂(wilsonProbMeasure N L β)) *
        (∫ U₂, smoothRankKernel ε₀
          (Y_aff (timeShiftConfig (τ : ZMod (L 0)) U) - Y_aff U₂)
          ∂(wilsonProbMeasure N L β))
    have hG_cont : Continuous G_lat := by
      have hY0_lat : Integrable Y_aff (wilsonProbMeasure N L β) :=
        hY_aff.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsc := continuous_parametric_smoothRankScore hε₀ hY0_lat
      exact (hsc.comp (hY_aff.comp continuous_siteReflectConfig)).mul
        (hsc.comp (hY_aff.comp (continuous_timeShiftConfig _)))
    calc
      (∫ U, G_lat U ∂(wilsonProbMeasure N L β))
          = wilsonExpectation N L β G_lat :=
            integral_wilsonProbMeasure_eq_wilsonExpectation β G_lat
      _ = ∫ ω, G_lat (π_lat ω) ∂P := (hπ_law G_lat hG_cont).symm
      _ = ∫ ω,
            (∫ ω₁, smoothRankKernel ε₀ (Ym ω - Y0 ω₁) ∂P) *
              (∫ ω₂, smoothRankKernel ε₀ (Yp ω - Y0 ω₂) ∂P) ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            dsimp only [G_lat, Ym, Yp]
            rw [hinner (Y_aff (siteReflectConfig (π_lat ω))),
              hinner (Y_aff (timeShiftConfig (τ : ZMod (L 0)) (π_lat ω)))]
  rw [hpull_eq]
  have hdiff := abs_twoBoxSmoothedRankFunctional_sub_le hε₀ hYm_int hYp_int hY0_int hXm hXp hX0
  linarith [(abs_le.mp hdiff).1]


/-! ## Section 3: Sharp Finite-`ε` Latent-Factor / Correlated `χ²_{D_c}` Smoothed-Rank Positivity
Theorem (`163334Z` §3) -/

/-- **Sharp Clamped-Kernel Quadratic-Linear Lower Bound**:
For every `ε > 0` and `z ∈ ℝ`, `smoothRankKernel ε z * z` is non-negative and satisfies
`|z| - ε / 4 ≤ smoothRankKernel ε z * z`. -/
theorem smoothRankKernel_mul_self_ge_abs_sub_quarter {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 ≤ smoothRankKernel ε z * z ∧ |z| - ε / 4 ≤ smoothRankKernel ε z * z := by
  have hpos_case : ∀ u : ℝ, 0 ≤ u →
      0 ≤ smoothRankKernel ε u * u ∧ u - ε / 4 ≤ smoothRankKernel ε u * u := by
    intro u hu
    refine ⟨mul_nonneg (smoothRankKernel_nonneg_of_nonneg hε hu) hu, ?_⟩
    unfold smoothRankKernel
    rcases le_total u ε with hu_le | hε_le
    · have hdiv_le : u / ε ≤ 1 := (div_le_one hε).mpr hu_le
      have hdiv_nn : 0 ≤ u / ε := div_nonneg hu (le_of_lt hε)
      rw [min_eq_right hdiv_le, max_eq_right (by linarith : (-1 : ℝ) ≤ u / ε)]
      have hsq : 0 ≤ (u - ε / 2) ^ 2 / ε := div_nonneg (sq_nonneg _) (le_of_lt hε)
      have hid : (u / ε) * u - (u - ε / 4) = (u - ε / 2) ^ 2 / ε := by
        field_simp [ne_of_gt hε]; ring
      linarith
    · have h1_le : 1 ≤ u / ε := (one_le_div hε).mpr hε_le
      rw [min_eq_left h1_le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      linarith
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact hpos_case z hz
  · have hnz : 0 ≤ -z := by linarith
    have heq : smoothRankKernel ε z * z = smoothRankKernel ε (-z) * (-z) := by
      rw [smoothRankKernel_neg]; ring
    rw [abs_of_nonpos hz, heq]
    exact hpos_case (-z) hnz

/-- Smoothed marginal-rank score `g_ε(x) = √3 ∫ K_ε(x - X(ω')) dP(ω')` associated with a random
variable `X : Ω → ℝ` under `P`. -/
noncomputable def smoothedRankScore
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : ℝ) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt 3 * ∫ ω' : Ω, smoothRankKernel ε (x - X ω') ∂P

private theorem abs_smoothedRankScore_le_sqrt3
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (X : Ω → ℝ) (x : ℝ) :
    |smoothedRankScore P ε X x| ≤ Real.sqrt 3 := by
  unfold smoothedRankScore
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
  calc Real.sqrt 3 * |∫ ω', smoothRankKernel ε (x - X ω') ∂P|
      ≤ Real.sqrt 3 * 1 := mul_le_mul_of_nonneg_left
          (abs_integral_smoothRankKernel_le_one ε x X) (Real.sqrt_nonneg 3)
    _ = Real.sqrt 3 := mul_one _

/-- **Distribution-Free Mean-Zero & Gini-Mean-Difference Lower Bound for `Cov(g_ε(X), X)`**:
For any integrable random variable `X` on a probability space `(Ω, P)` and `ε > 0`,
`𝔼[g_ε(X)] = 0` and `(√3 / 2) * (𝔼|X - X'| - ε / 4) ≤ 𝔼[g_ε(X) * (X - 𝔼[X])]`. -/
theorem smoothedRankScore_cov_self_ge_giniDiff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) {X : Ω → ℝ} (hX : Integrable X P) :
    (∫ ω, smoothedRankScore P ε X (X ω) ∂P) = 0 ∧
      (Real.sqrt 3 / 2) * ((∫ ω, ∫ ω', |X ω - X ω'| ∂P ∂P) - ε / 4) ≤
        ∫ ω, smoothedRankScore P ε X (X ω) * (X ω - ∫ ω', X ω' ∂P) ∂P := by
  have hK_ae : AEStronglyMeasurable
      (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2)) (P.prod P) :=
    ((continuous_smoothRankKernel_pair ε).measurable.comp_aemeasurable
      ((hX.comp_fst P).aemeasurable.prodMk (hX.comp_snd P).aemeasurable)).aestronglyMeasurable
  have hK_int : Integrable
      (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2)) (P.prod P) :=
    Integrable.of_bound hK_ae 1 (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact abs_smoothRankKernel_le_one ε _)
  have hmean0 : (∫ ω, smoothedRankScore P ε X (X ω) ∂P) = 0 := by
    unfold smoothedRankScore
    rw [integral_const_mul]
    have hprod := (integral_prod (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2)) hK_int).symm
    have hsymm := integral_prod_symm (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2)) hK_int
    have hanti :
        (∫ ω', ∫ ω, smoothRankKernel ε (X ω - X ω') ∂P ∂P) =
          -(∫ ω, ∫ ω', smoothRankKernel ε (X ω - X ω') ∂P ∂P) := by
      have hinner : ∀ ω' : Ω,
          (∫ ω, smoothRankKernel ε (X ω - X ω') ∂P) =
            -(∫ ω, smoothRankKernel ε (X ω' - X ω) ∂P) := by
        intro ω'
        have hfn : (fun ω => smoothRankKernel ε (X ω - X ω')) =
            fun ω => -smoothRankKernel ε (X ω' - X ω) := by
          funext ω
          have hsub : X ω - X ω' = -(X ω' - X ω) := by ring
          rw [hsub, smoothRankKernel_neg]
        rw [hfn, integral_neg]
      simp_rw [hinner]
      rw [integral_neg]
    have hzero_int : (∫ ω, ∫ ω', smoothRankKernel ε (X ω - X ω') ∂P ∂P) = 0 := by
      linarith [hprod, hsymm, hanti]
    rw [hzero_int, mul_zero]
  refine ⟨hmean0, ?_⟩
  set μX : ℝ := ∫ ω', X ω' ∂P
  have hg_cont : Continuous (smoothedRankScore P ε X) :=
    continuous_const.mul (continuous_parametric_smoothRankScore hε hX)
  have hgX_ae : AEStronglyMeasurable (fun ω => smoothedRankScore P ε X (X ω)) P :=
    (hg_cont.measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hgX_int : Integrable (fun ω => smoothedRankScore P ε X (X ω)) P :=
    Integrable.of_bound hgX_ae (Real.sqrt 3) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_smoothedRankScore_le_sqrt3 ε X (X ω))
  have hgX_mul_X_int : Integrable (fun ω => smoothedRankScore P ε X (X ω) * X ω) P := by
    refine (hX.norm.const_mul (Real.sqrt 3)).mono'
      (hgX_ae.mul hX.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (X ω)]
    exact mul_le_mul_of_nonneg_right (abs_smoothedRankScore_le_sqrt3 ε X (X ω)) (norm_nonneg _)
  have hcov_split :
      (∫ ω, smoothedRankScore P ε X (X ω) * (X ω - μX) ∂P) =
        ∫ ω, smoothedRankScore P ε X (X ω) * X ω ∂P := by
    have hfn : (fun ω => smoothedRankScore P ε X (X ω) * (X ω - μX)) =
        fun ω => smoothedRankScore P ε X (X ω) * X ω - smoothedRankScore P ε X (X ω) * μX := by
      funext ω; ring
    rw [hfn, integral_sub hgX_mul_X_int (hgX_int.mul_const μX), integral_mul_const,
      hmean0, zero_mul, sub_zero]
  rw [hcov_split]
  have hKX1_int : Integrable
      (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2) * X p.1) (P.prod P) := by
    refine ((hX.comp_fst P).norm).mono'
      (hK_ae.mul (hX.comp_fst P).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (X p.1)]
    calc |smoothRankKernel ε (X p.1 - X p.2)| * ‖X p.1‖
        ≤ 1 * ‖X p.1‖ := mul_le_mul_of_nonneg_right
            (abs_smoothRankKernel_le_one ε _) (norm_nonneg _)
      _ = ‖X p.1‖ := one_mul _
  have hKX2_int : Integrable
      (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2) * X p.2) (P.prod P) := by
    refine ((hX.comp_snd P).norm).mono'
      (hK_ae.mul (hX.comp_snd P).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (X p.2)]
    calc |smoothRankKernel ε (X p.1 - X p.2)| * ‖X p.2‖
        ≤ 1 * ‖X p.2‖ := mul_le_mul_of_nonneg_right
            (abs_smoothRankKernel_le_one ε _) (norm_nonneg _)
      _ = ‖X p.2‖ := one_mul _
  have hprod1 :
      (∫ ω, smoothedRankScore P ε X (X ω) * X ω ∂P) =
        Real.sqrt 3 * ∫ p : Ω × Ω, smoothRankKernel ε (X p.1 - X p.2) * X p.1 ∂(P.prod P) := by
    unfold smoothedRankScore
    have hfn : (fun ω =>
        (Real.sqrt 3 * ∫ ω', smoothRankKernel ε (X ω - X ω') ∂P) * X ω) =
        fun ω => Real.sqrt 3 *
          ∫ ω', (smoothRankKernel ε (X ω - X ω') * X ω) ∂P := by
      funext ω
      rw [integral_mul_const]
      ring
    rw [hfn, integral_const_mul,
      integral_prod (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2) * X p.1) hKX1_int]
  have hswap_neg :
      (∫ p : Ω × Ω, smoothRankKernel ε (X p.1 - X p.2) * X p.1 ∂(P.prod P)) =
        -(∫ p : Ω × Ω, smoothRankKernel ε (X p.1 - X p.2) * X p.2 ∂(P.prod P)) := by
    rw [integral_prod _ hKX1_int, integral_prod_symm _ hKX2_int]
    have hfn : ∀ x : Ω,
        (∫ y : Ω, smoothRankKernel ε (X x - X y) * X x ∂P) =
          -(∫ y : Ω, smoothRankKernel ε (X y - X x) * X x ∂P) := by
      intro x
      have he : (fun y : Ω => smoothRankKernel ε (X x - X y) * X x) =
          fun y => -(smoothRankKernel ε (X y - X x) * X x) := by
        funext y
        have hs : X x - X y = -(X y - X x) := by ring
        rw [hs, smoothRankKernel_neg]; ring
      rw [he, integral_neg]
    simp_rw [hfn]
    rw [integral_neg]
  have half_eq :
      (∫ p : Ω × Ω, smoothRankKernel ε (X p.1 - X p.2) * X p.1 ∂(P.prod P)) =
        (1 / 2 : ℝ) *
          ∫ p : Ω × Ω, smoothRankKernel ε (X p.1 - X p.2) * (X p.1 - X p.2) ∂(P.prod P) := by
    have hsub_int := integral_sub hKX1_int hKX2_int
    have hfn : (fun p : Ω × Ω =>
        smoothRankKernel ε (X p.1 - X p.2) * X p.1 -
          smoothRankKernel ε (X p.1 - X p.2) * X p.2) =
        fun p => smoothRankKernel ε (X p.1 - X p.2) * (X p.1 - X p.2) := by
      funext p; ring
    rw [hfn] at hsub_int
    linarith [hswap_neg, hsub_int]
  rw [hprod1, half_eq]
  have habs_int : Integrable (fun p : Ω × Ω => |X p.1 - X p.2|) (P.prod P) :=
    ((hX.comp_fst P).sub (hX.comp_snd P)).abs
  have hKdiff_int : Integrable
      (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2) * (X p.1 - X p.2)) (P.prod P) := by
    have hfn : (fun p : Ω × Ω => smoothRankKernel ε (X p.1 - X p.2) * (X p.1 - X p.2)) =
        fun p => smoothRankKernel ε (X p.1 - X p.2) * X p.1 -
          smoothRankKernel ε (X p.1 - X p.2) * X p.2 := by
      funext p; ring
    rw [hfn]
    exact hKX1_int.sub hKX2_int
  have hmono :
      (∫ p : Ω × Ω, (|X p.1 - X p.2| - ε / 4) ∂(P.prod P)) ≤
        ∫ p : Ω × Ω, smoothRankKernel ε (X p.1 - X p.2) * (X p.1 - X p.2) ∂(P.prod P) :=
    integral_mono (habs_int.sub (integrable_const (ε / 4))) hKdiff_int
      fun p => (smoothRankKernel_mul_self_ge_abs_sub_quarter hε (X p.1 - X p.2)).2
  rw [integral_sub habs_int (integrable_const (ε / 4)), integral_const,
    integral_prod (fun p : Ω × Ω => |X p.1 - X p.2|) habs_int] at hmono
  have hprob_one : ((P.prod P).real Set.univ) = 1 := by unfold Measure.real; rw [measure_univ, ENNReal.toReal_one]
  rw [hprob_one, smul_eq_mul, one_mul] at hmono
  have hpos_c : 0 ≤ Real.sqrt 3 / 2 := div_nonneg (Real.sqrt_nonneg 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hmono hpos_c
  linarith

/-- **Conditional-Independence Latent-Factor Identity for `twoBoxSmoothedRankFunctional`**:
When `(X_-, X_+)(z, ξ₁, ξ₂) = (Φ(z, ξ₁), Φ(z, ξ₂))` on `(Ω_Z × (Ω_ξ × Ω_ξ), P_Z ⊗ (P_ξ ⊗ P_ξ))`,
`twoBoxSmoothedRankFunctional` equals the second moment
`∫ (∫ g_{ε₀}(Φ(z, ξ)) dP_ξ)² dP_Z ≥ 0`
of the conditional smoothed-rank expectation given the shared latent factor `z`. -/
theorem twoBoxSmoothedRankFunctional_latentFactor_eq_sq
    {Ω_Z Ω_ξ : Type*} [MeasurableSpace Ω_Z] [MeasurableSpace Ω_ξ]
    {P_Z : Measure Ω_Z} {P_ξ : Measure Ω_ξ}
    [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_ξ]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {Φ : Ω_Z × Ω_ξ → ℝ} (hΦ_meas : Measurable Φ) (hΦ : Integrable Φ (P_Z.prod P_ξ)) :
    let P_all := P_Z.prod (P_ξ.prod P_ξ)
    let X_minus : Ω_Z × (Ω_ξ × Ω_ξ) → ℝ := fun q => Φ (q.1, q.2.1)
    let X_plus : Ω_Z × (Ω_ξ × Ω_ξ) → ℝ := fun q => Φ (q.1, q.2.2)
    twoBoxSmoothedRankFunctional P_all ε₀ X_minus X_plus X_minus =
      ∫ z : Ω_Z,
        (∫ ξ : Ω_ξ, smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ (Φ (z, ξ)) ∂P_ξ) ^ 2 ∂P_Z := by
  intro P_all X_minus X_plus
  have hXm_meas : Measurable X_minus :=
    hΦ_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hXp_meas : Measurable X_plus :=
    hΦ_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hmarg_eq : ∀ y : ℝ,
      (∫ q : Ω_Z × (Ω_ξ × Ω_ξ), smoothRankKernel ε₀ (y - X_minus q) ∂P_all) =
        ∫ p : Ω_Z × Ω_ξ, smoothRankKernel ε₀ (y - Φ p) ∂(P_Z.prod P_ξ) := by
    intro y
    have hint_all : Integrable
        (fun q : Ω_Z × (Ω_ξ × Ω_ξ) => smoothRankKernel ε₀ (y - X_minus q)) P_all :=
      integrable_smoothRankKernel_sub_right ε₀ y hXm_meas.aemeasurable
    have hint_zx : Integrable
        (fun p : Ω_Z × Ω_ξ => smoothRankKernel ε₀ (y - Φ p)) (P_Z.prod P_ξ) :=
      integrable_smoothRankKernel_sub_right ε₀ y hΦ_meas.aemeasurable
    rw [integral_prod _ hint_all, integral_prod _ hint_zx]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [X_minus]
    have hint_pair : Integrable
        (fun r : Ω_ξ × Ω_ξ => smoothRankKernel ε₀ (y - Φ (z, r.1))) (P_ξ.prod P_ξ) := by
      have hm : Measurable (fun r : Ω_ξ × Ω_ξ => Φ (z, r.1)) :=
        hΦ_meas.comp (measurable_const.prodMk measurable_fst)
      exact integrable_smoothRankKernel_sub_right ε₀ y hm.aemeasurable
    rw [integral_prod _ hint_pair]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ₁ => ?_)
    dsimp only
    rw [integral_const]
    unfold Measure.real
    rw [measure_univ, ENNReal.toReal_one, one_smul]
  let g : ℝ → ℝ := smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_parametric_smoothRankScore hε₀ hΦ)
  unfold twoBoxSmoothedRankFunctional
  have hsq3 : (3 : ℝ) = Real.sqrt 3 * Real.sqrt 3 := (Real.mul_self_sqrt (by norm_num)).symm
  have hprod_score :
      3 * (∫ q : Ω_Z × (Ω_ξ × Ω_ξ),
          (∫ q₁, smoothRankKernel ε₀ (X_minus q - X_minus q₁) ∂P_all) *
            (∫ q₂, smoothRankKernel ε₀ (X_plus q - X_minus q₂) ∂P_all) ∂P_all) =
        ∫ q : Ω_Z × (Ω_ξ × Ω_ξ), g (X_minus q) * g (X_plus q) ∂P_all := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [hmarg_eq (X_minus q), hmarg_eq (X_plus q)]
    dsimp only [g, smoothedRankScore]
    set I₁ := ∫ p, smoothRankKernel ε₀ (X_minus q - Φ p) ∂(P_Z.prod P_ξ)
    set I₂ := ∫ p, smoothRankKernel ε₀ (X_plus q - Φ p) ∂(P_Z.prod P_ξ)
    calc (3 : ℝ) * (I₁ * I₂)
        = (Real.sqrt 3 * Real.sqrt 3) * (I₁ * I₂) := congrArg (· * (I₁ * I₂)) hsq3
      _ = (Real.sqrt 3 * I₁) * (Real.sqrt 3 * I₂) := by ring
  rw [hprod_score]
  have hgg_int : Integrable (fun q : Ω_Z × (Ω_ξ × Ω_ξ) => g (X_minus q) * g (X_plus q)) P_all := by
    have hm : Measurable (fun q : Ω_Z × (Ω_ξ × Ω_ξ) => g (X_minus q) * g (X_plus q)) :=
      (hg_cont.measurable.comp hXm_meas).mul (hg_cont.measurable.comp hXp_meas)
    refine Integrable.of_bound hm.aestronglyMeasurable 3 (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |g (X_minus q)| * |g (X_plus q)|
        ≤ Real.sqrt 3 * Real.sqrt 3 := mul_le_mul
            (abs_smoothedRankScore_le_sqrt3 ε₀ Φ _)
            (abs_smoothedRankScore_le_sqrt3 ε₀ Φ _)
            (abs_nonneg _) (Real.sqrt_nonneg 3)
      _ = 3 := Real.mul_self_sqrt (by norm_num)
  rw [integral_prod _ hgg_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [X_minus, X_plus]
  have hz_int : Integrable (fun r : Ω_ξ × Ω_ξ => g (Φ (z, r.1)) * g (Φ (z, r.2)))
      (P_ξ.prod P_ξ) := by
    have hm1 : Measurable (fun r : Ω_ξ × Ω_ξ => g (Φ (z, r.1))) :=
      hg_cont.measurable.comp (hΦ_meas.comp (measurable_const.prodMk measurable_fst))
    have hm2 : Measurable (fun r : Ω_ξ × Ω_ξ => g (Φ (z, r.2))) :=
      hg_cont.measurable.comp (hΦ_meas.comp (measurable_const.prodMk measurable_snd))
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |g (Φ (z, r.1))| * |g (Φ (z, r.2))|
        ≤ Real.sqrt 3 * Real.sqrt 3 := mul_le_mul
            (abs_smoothedRankScore_le_sqrt3 ε₀ Φ _)
            (abs_smoothedRankScore_le_sqrt3 ε₀ Φ _)
            (abs_nonneg _) (Real.sqrt_nonneg 3)
      _ = 3 := Real.mul_self_sqrt (by norm_num)
  rw [integral_prod _ hz_int]
  dsimp only
  have hinner_factor : ∀ ξ₁ : Ω_ξ,
      (∫ ξ₂ : Ω_ξ, g (Φ (z, ξ₁)) * g (Φ (z, ξ₂)) ∂P_ξ) =
        g (Φ (z, ξ₁)) * ∫ ξ₂ : Ω_ξ, g (Φ (z, ξ₂)) ∂P_ξ := fun ξ₁ =>
    integral_const_mul _ _
  simp_rw [hinner_factor]
  rw [integral_mul_const]
  dsimp only [g]
  ring

/-- **Sharp Finite-`ε` `163334Z` §3 Latent-Factor Smoothed-Rank Positivity Theorem**:
Under the conditionally i.i.d. latent-factor representation `(X_-, X_+) = (Φ(Z, ξ_-), Φ(Z, ξ_+))`,
if a square-integrable latent statistic `W : Ω_Z → ℝ` (`0 < ∫ W² dP_Z`, e.g. `W(z) = |z|² - D_c`
with `∫ W² = 2 D_c` for the `D_c = N² - 1` correlated Gaussian magnetic energy of `163334Z` §3)
satisfies the conditional regression identity
`∫ (∫ g_{ε₀}(Φ(z, ξ)) dP_ξ) W(z) dP_Z = ρ_reg * ∫ g_{ε₀}(Φ(p)) (Φ(p) - 𝔼[Φ]) d(P_Z ⊗ P_ξ)`
and `ε₀ / 4 ≤ 𝔼|Φ(p) - Φ(q)|`, then
`(3 * ρ_reg ^ 2 / (4 * ∫ W² dP_Z)) * (𝔼|Φ(p) - Φ(q)| - ε₀ / 4) ^ 2 ≤ C_{ε₀}(X_-, X_+; X_-)`. -/
theorem twoBoxSmoothedRankFunctional_latentFactor_ge_regression_sq
    {Ω_Z Ω_ξ : Type*} [MeasurableSpace Ω_Z] [MeasurableSpace Ω_ξ]
    {P_Z : Measure Ω_Z} {P_ξ : Measure Ω_ξ}
    [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_ξ]
    {ε₀ ρ_reg : ℝ} (hε₀ : 0 < ε₀)
    {Φ : Ω_Z × Ω_ξ → ℝ} (hΦ_meas : Measurable Φ) (hΦ : Integrable Φ (P_Z.prod P_ξ))
    {W : Ω_Z → ℝ} (hW_int : Integrable W P_Z)
    (hW2_int : Integrable (fun z => (W z) ^ 2) P_Z)
    (hW2_pos : 0 < ∫ z : Ω_Z, (W z) ^ 2 ∂P_Z)
    (hreg :
      (∫ z : Ω_Z,
        (∫ ξ : Ω_ξ, smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ (Φ (z, ξ)) ∂P_ξ) * W z ∂P_Z) =
      ρ_reg *
        ∫ p : Ω_Z × Ω_ξ,
          smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ (Φ p) *
            (Φ p - ∫ q : Ω_Z × Ω_ξ, Φ q ∂(P_Z.prod P_ξ)) ∂(P_Z.prod P_ξ))
    (hdisp : ε₀ / 4 ≤ ∫ p : Ω_Z × Ω_ξ, ∫ q : Ω_Z × Ω_ξ,
      |Φ p - Φ q| ∂(P_Z.prod P_ξ) ∂(P_Z.prod P_ξ)) :
    let P_all := P_Z.prod (P_ξ.prod P_ξ)
    let X_minus : Ω_Z × (Ω_ξ × Ω_ξ) → ℝ := fun q => Φ (q.1, q.2.1)
    let X_plus : Ω_Z × (Ω_ξ × Ω_ξ) → ℝ := fun q => Φ (q.1, q.2.2)
    (3 * ρ_reg ^ 2 / (4 * ∫ z : Ω_Z, (W z) ^ 2 ∂P_Z)) *
        ((∫ p : Ω_Z × Ω_ξ, ∫ q : Ω_Z × Ω_ξ,
            |Φ p - Φ q| ∂(P_Z.prod P_ξ) ∂(P_Z.prod P_ξ)) - ε₀ / 4) ^ 2 ≤
      twoBoxSmoothedRankFunctional P_all ε₀ X_minus X_plus X_minus := by
  intro P_all X_minus X_plus
  rw [twoBoxSmoothedRankFunctional_latentFactor_eq_sq hε₀ hΦ_meas hΦ]
  let M : Ω_Z → ℝ := fun z =>
    ∫ ξ : Ω_ξ, smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ (Φ (z, ξ)) ∂P_ξ
  have hg_cont : Continuous (smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ) :=
    continuous_const.mul (continuous_parametric_smoothRankScore hε₀ hΦ)
  have hscore_int : Integrable
      (fun p : Ω_Z × Ω_ξ => smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ (Φ p))
      (P_Z.prod P_ξ) :=
    Integrable.of_bound (hg_cont.measurable.comp hΦ_meas).aestronglyMeasurable (Real.sqrt 3)
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact abs_smoothedRankScore_le_sqrt3 ε₀ Φ (Φ p))
  have hM_ae : AEStronglyMeasurable M P_Z :=
    hscore_int.aestronglyMeasurable.integral_prod_right'
  have hM_bd : ∀ z : Ω_Z, |M z| ≤ Real.sqrt 3 := fun z => by
    have hn : ‖M z‖ ≤ ∫ _ξ : Ω_ξ, Real.sqrt 3 ∂P_ξ :=
      norm_integral_le_of_norm_le (integrable_const (Real.sqrt 3))
        (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs]; exact abs_smoothedRankScore_le_sqrt3 ε₀ Φ (Φ (z, ξ)))
    rw [Real.norm_eq_abs, integral_const] at hn
    simpa using hn
  have hM2_int : Integrable (fun z => (M z) ^ 2) P_Z :=
    Integrable.of_bound (hM_ae.pow 2) 3 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      calc |M z| ^ 2 ≤ (Real.sqrt 3) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hM_bd z) 2
        _ = 3 := Real.sq_sqrt (by norm_num))
  have hMW_int : Integrable (fun z => M z * W z) P_Z := by
    refine (hW_int.norm.const_mul (Real.sqrt 3)).mono'
      (hM_ae.mul hW_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (W z)]
    exact mul_le_mul_of_nonneg_right (hM_bd z) (norm_nonneg _)
  -- Elementary quadratic Cauchy–Schwarz: `(∫ M W)² / (∫ W²) ≤ ∫ M²`
  set V_W : ℝ := ∫ z : Ω_Z, (W z) ^ 2 ∂P_Z
  set C_MW : ℝ := ∫ z : Ω_Z, M z * W z ∂P_Z
  set t : ℝ := C_MW / V_W
  have hcs : C_MW ^ 2 / V_W ≤ ∫ z : Ω_Z, (M z) ^ 2 ∂P_Z := by
    have hnn : 0 ≤ ∫ z : Ω_Z, (M z - t * W z) ^ 2 ∂P_Z :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun z : Ω_Z => (M z - t * W z) ^ 2) =
        fun z => ((M z) ^ 2 + (-2 * t) * (M z * W z)) + t ^ 2 * (W z) ^ 2 := by
      funext z; ring
    rw [hexp,
      integral_add (f := fun z => (M z) ^ 2 + (-2 * t) * (M z * W z))
        (g := fun z => t ^ 2 * (W z) ^ 2)
        (hM2_int.add (hMW_int.const_mul (-2 * t))) (hW2_int.const_mul (t ^ 2)),
      integral_add (f := fun z => (M z) ^ 2) (g := fun z => (-2 * t) * (M z * W z))
        hM2_int (hMW_int.const_mul (-2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    have halg : (-2 * t) * C_MW + t ^ 2 * V_W = -(C_MW ^ 2 / V_W) := by
      dsimp only [t]
      have hv_ne : V_W ≠ 0 := ne_of_gt hW2_pos
      field_simp [hv_ne]; ring
    linarith
  -- Bound `C_MW²` from below using `hreg` and `smoothedRankScore_cov_self_ge_giniDiff`
  have hcov_ge := (smoothedRankScore_cov_self_ge_giniDiff hε₀ hΦ).2
  set D_Φ : ℝ :=
    (∫ p : Ω_Z × Ω_ξ, ∫ q : Ω_Z × Ω_ξ, |Φ p - Φ q| ∂(P_Z.prod P_ξ) ∂(P_Z.prod P_ξ)) - ε₀ / 4
  have hD_nn : 0 ≤ D_Φ := sub_nonneg.mpr hdisp
  have hcov_nn : 0 ≤ (Real.sqrt 3 / 2) * D_Φ :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) (by norm_num)) hD_nn
  have hsq_cov : ((Real.sqrt 3 / 2) * D_Φ) ^ 2 ≤
      (∫ p : Ω_Z × Ω_ξ,
        smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ (Φ p) *
          (Φ p - ∫ q : Ω_Z × Ω_ξ, Φ q ∂(P_Z.prod P_ξ)) ∂(P_Z.prod P_ξ)) ^ 2 :=
    pow_le_pow_left₀ hcov_nn hcov_ge 2
  have hC_sq_ge : (3 / 4 : ℝ) * ρ_reg ^ 2 * D_Φ ^ 2 ≤ C_MW ^ 2 := by
    have hC_eq : C_MW = ρ_reg *
        ∫ p : Ω_Z × Ω_ξ,
          smoothedRankScore (P_Z.prod P_ξ) ε₀ Φ (Φ p) *
            (Φ p - ∫ q : Ω_Z × Ω_ξ, Φ q ∂(P_Z.prod P_ξ)) ∂(P_Z.prod P_ξ) := hreg
    rw [hC_eq, mul_pow]
    have h34 : ((Real.sqrt 3 / 2) * D_Φ) ^ 2 = (3 / 4 : ℝ) * D_Φ ^ 2 := by
      have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc ((Real.sqrt 3 / 2) * D_Φ) ^ 2
          = ((Real.sqrt 3) ^ 2 / 4) * D_Φ ^ 2 := by ring
        _ = (3 / 4 : ℝ) * D_Φ ^ 2 := by rw [hsq3]
    rw [h34] at hsq_cov
    have hm := mul_le_mul_of_nonneg_left hsq_cov (sq_nonneg ρ_reg)
    linarith
  have hdiv_le : ((3 / 4 : ℝ) * ρ_reg ^ 2 * D_Φ ^ 2) / V_W ≤ C_MW ^ 2 / V_W :=
    div_le_div_of_nonneg_right hC_sq_ge (le_of_lt hW2_pos)
  have hlhs_eq : (3 * ρ_reg ^ 2 / (4 * V_W)) * D_Φ ^ 2 =
      ((3 / 4 : ℝ) * ρ_reg ^ 2 * D_Φ ^ 2) / V_W := by ring
  rw [hlhs_eq]
  exact le_trans hdiv_le hcs


/-! ## Section 4: Plaquette-Product Commutation for `posTaylorAnchorInterfaceWeight`,
Additive-Loss-Free Sweep-Free 3D-Interface Multiplicative Enclosure for `(J)`, and Unified
Continuum Master Bridge -/

private theorem weightedRegionProject_eq_integral_quot
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (S : Finset (Link4D L))
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    weightedRegionProject W S f U =
      (∫ v : RegionSub S → SUN N,
          f (spliceRegionCfg S U v) * W (spliceRegionCfg S U v) ∂(regionHaar N S)) /
        weightedRegionDenom W S U := by
  unfold weightedRegionProject regionGibbsProject regionGibbsDenom weightedRegionDenom
  have hbw0 : ∀ U' : GaugeConfig N L, boltzmannWeight 0 U' = 1 := fun U' => by
    unfold boltzmannWeight wilsonAction; simp
  simp only [hbw0, mul_one]
  have hd0 : (∫ _v : RegionSub S → SUN N, (1 : ℝ) ∂(regionHaar N S)) ≠ 0 := by
    have hp := regionGibbsDenom_pos S 0 U
    unfold regionGibbsDenom at hp
    simp only [hbw0] at hp
    exact ne_of_gt hp
  by_cases hdw : (∫ v : RegionSub S → SUN N, W (spliceRegionCfg S U v) ∂(regionHaar N S)) = 0
  · simp [hdw]
  · field_simp [hd0, hdw]

/-- **General Plaquette-Product Fubini Commutation for `weightedRegionProject`**:
For any subset of plaquettes `P_sub` and any family of continuous strictly positive local
plaquette factors `Φ : Plaquette4D L → GaugeConfig N L → ℝ` depending only on `plaquetteLinks p`,
the product weight `W(U) = ∏ p ∈ P_sub, Φ p U` has commuting conditional Gibbs projections
`P_{S₁}^W ∘ P_{S₂}^W = P_{S₂}^W ∘ P_{S₁}^W` whenever `ArePlaquetteDisjoint S₁ S₂`. -/
theorem weightedRegionProject_plaquetteProd_comm_of_plaquetteDisjoint
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (P_sub : Finset (Plaquette4D L))
    (Φ : Plaquette4D L → GaugeConfig N L → ℝ)
    (hΦ_cont : ∀ p ∈ P_sub, Continuous (Φ p))
    (hΦ_pos : ∀ p ∈ P_sub, ∀ U', 0 < Φ p U')
    (hΦ_loc : ∀ p ∈ P_sub, ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e ∈ plaquetteLinks p, U₁ e = U₂ e) → Φ p U₁ = Φ p U₂)
    {S₁ S₂ : Finset (Link4D L)} (hdisj : ArePlaquetteDisjoint S₁ S₂)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    let W : GaugeConfig N L → ℝ := fun U' => ∏ p ∈ P_sub, Φ p U'
    weightedRegionProject W S₁ (weightedRegionProject W S₂ f) U =
      weightedRegionProject W S₂ (weightedRegionProject W S₁ f) U := by
  classical
  intro W
  have hlink : Disjoint S₁ S₂ := hdisj.disjoint_links
  let T₁ : Finset (Plaquette4D L) := P_sub.filter fun p => ∃ e ∈ plaquetteLinks p, e ∈ S₁
  let T₂ : Finset (Plaquette4D L) := P_sub.filter fun p => ∃ e ∈ plaquetteLinks p, e ∈ S₂
  let T₀ : Finset (Plaquette4D L) := P_sub.filter fun p => p ∉ T₁ ∧ p ∉ T₂
  have hdisj_T : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hdisj p ⟨(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2⟩
  have hdisj_T0 : Disjoint (T₁ ∪ T₂) T₀ := by
    rw [Finset.disjoint_left]
    intro p hp12 hp0
    have h0 := (Finset.mem_filter.mp hp0).2
    rcases Finset.mem_union.mp hp12 with h1 | h2
    · exact h0.1 h1
    · exact h0.2 h2
  have hunion : (T₁ ∪ T₂) ∪ T₀ = P_sub := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, T₀]
    constructor
    · rintro ((hp | hp) | ⟨hp, _⟩)
      · exact (Finset.mem_filter.mp hp).1
      · exact (Finset.mem_filter.mp hp).1
      · exact hp
    · intro hp
      by_cases h1 : p ∈ T₁
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : p ∈ T₂
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨hp, h1, h2⟩
  let W₁ (v₁ : RegionSub S₁ → SUN N) : ℝ :=
    ∏ p ∈ T₁, Φ p (spliceRegionCfg S₁ U v₁)
  let W₂ (v₂ : RegionSub S₂ → SUN N) : ℝ :=
    ∏ p ∈ T₂, Φ p (spliceRegionCfg S₂ U v₂)
  let W₀ : ℝ := ∏ p ∈ T₀, Φ p U
  have hfac : ∀ (v₁ : RegionSub S₁ → SUN N) (v₂ : RegionSub S₂ → SUN N),
      W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) = W₁ v₁ * W₂ v₂ * W₀ := by
    intro v₁ v₂
    set V := spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂
    dsimp only [W]
    rw [← hunion, Finset.prod_union hdisj_T0, Finset.prod_union hdisj_T]
    have h1_eq : (∏ p ∈ T₁, Φ p V) = W₁ v₁ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_sub : p ∈ P_sub := (Finset.mem_filter.mp hp).1
      have hp_not2 : p ∉ T₂ := Finset.disjoint_left.mp hdisj_T hp
      refine hΦ_loc p hp_sub V (spliceRegionCfg S₁ U v₁) fun e hep => ?_
      have he2 : e ∉ S₂ := fun hs2 => hp_not2 (Finset.mem_filter.mpr ⟨hp_sub, e, hep, hs2⟩)
      exact spliceRegionCfg_apply_not_mem S₂ _ _ he2
    have h2_eq : (∏ p ∈ T₂, Φ p V) = W₂ v₂ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_sub : p ∈ P_sub := (Finset.mem_filter.mp hp).1
      have hp_not1 : p ∉ T₁ := Finset.disjoint_right.mp hdisj_T hp
      dsimp only [V]
      rw [← spliceRegionCfg_comm hlink U v₁ v₂]
      refine hΦ_loc p hp_sub _ (spliceRegionCfg S₂ U v₂) fun e hep => ?_
      have he1 : e ∉ S₁ := fun hs1 => hp_not1 (Finset.mem_filter.mpr ⟨hp_sub, e, hep, hs1⟩)
      exact spliceRegionCfg_apply_not_mem S₁ _ _ he1
    have h0_eq : (∏ p ∈ T₀, Φ p V) = W₀ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp_sub, hp1, hp2⟩
      refine hΦ_loc p hp_sub V U fun e hep => ?_
      have he2 : e ∉ S₂ := fun hs2 => hp2 (Finset.mem_filter.mpr ⟨hp_sub, e, hep, hs2⟩)
      have he1 : e ∉ S₁ := fun hs1 => hp1 (Finset.mem_filter.mpr ⟨hp_sub, e, hep, hs1⟩)
      dsimp only [V]
      rw [spliceRegionCfg_apply_not_mem S₂ _ _ he2, spliceRegionCfg_apply_not_mem S₁ _ _ he1]
    rw [h1_eq, h2_eq, h0_eq]
  have hW₁_pos : ∀ v₁, 0 < W₁ v₁ := fun v₁ =>
    Finset.prod_pos fun p hp => hΦ_pos p (Finset.mem_filter.mp hp).1 _
  have hW₂_pos : ∀ v₂, 0 < W₂ v₂ := fun v₂ =>
    Finset.prod_pos fun p hp => hΦ_pos p (Finset.mem_filter.mp hp).1 _
  have hW₀_pos : 0 < W₀ :=
    Finset.prod_pos fun p hp => hΦ_pos p (Finset.mem_filter.mp hp).1 _
  have hW₁_cont : Continuous W₁ :=
    continuous_finsetProd T₁ fun p hp =>
      (hΦ_cont p (Finset.mem_filter.mp hp).1).comp (continuous_spliceRegionCfg_right S₁ U)
  have hW₂_cont : Continuous W₂ :=
    continuous_finsetProd T₂ fun p hp =>
      (hΦ_cont p (Finset.mem_filter.mp hp).1).comp (continuous_spliceRegionCfg_right S₂ U)
  set Z₁ : ℝ := ∫ v₁, W₁ v₁ ∂(regionHaar N S₁)
  set Z₂ : ℝ := ∫ v₂, W₂ v₂ ∂(regionHaar N S₂)
  let u₁₀ : RegionSub S₁ → SUN N := fun e => U e.1
  let u₂₀ : RegionSub S₂ → SUN N := fun e => U e.1
  have hZ₁_pos : 0 < Z₁ :=
    hW₁_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _)
      (fun v₁ => le_of_lt (hW₁_pos v₁)) (ne_of_gt (hW₁_pos u₁₀))
  have hZ₂_pos : 0 < Z₂ :=
    hW₂_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _)
      (fun v₂ => le_of_lt (hW₂_pos v₂)) (ne_of_gt (hW₂_pos u₂₀))
  have hP₂_at : ∀ v₁ : RegionSub S₁ → SUN N,
      weightedRegionProject W S₂ f (spliceRegionCfg S₁ U v₁) =
        (∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂ ∂(regionHaar N S₂)) /
          Z₂ := by
    intro v₁
    rw [weightedRegionProject_eq_integral_quot]
    unfold weightedRegionDenom
    have hn : (∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
          W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₂)) =
        (W₁ v₁ * W₀) * ∫ v₂,
          f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂ ∂(regionHaar N S₂) := by
      have hfn : (fun v₂ => f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
            W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)) =
          fun v₂ => (W₁ v₁ * W₀) *
            (f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂) := by
        funext v₂; rw [hfac v₁ v₂]; ring
      rw [hfn, integral_const_mul]
    have hd : (∫ v₂, W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₂)) =
        (W₁ v₁ * W₀) * Z₂ := by
      have hfn : (fun v₂ => W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)) =
          fun v₂ => (W₁ v₁ * W₀) * W₂ v₂ := by
        funext v₂; rw [hfac v₁ v₂]; ring
      rw [hfn, integral_const_mul]
    rw [hn, hd, mul_div_mul_left _ _ (ne_of_gt (mul_pos (hW₁_pos v₁) hW₀_pos))]
  have hP₁_at : ∀ v₂ : RegionSub S₂ → SUN N,
      weightedRegionProject W S₁ f (spliceRegionCfg S₂ U v₂) =
        (∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁ ∂(regionHaar N S₁)) /
          Z₁ := by
    intro v₂
    rw [weightedRegionProject_eq_integral_quot]
    unfold weightedRegionDenom
    have hcomm_v : ∀ v₁ : RegionSub S₁ → SUN N,
        spliceRegionCfg S₁ (spliceRegionCfg S₂ U v₂) v₁ =
          spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂ :=
      fun v₁ => spliceRegionCfg_comm hlink U v₁ v₂
    simp_rw [hcomm_v]
    have hn : (∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
          W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₁)) =
        (W₂ v₂ * W₀) * ∫ v₁,
          f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁ ∂(regionHaar N S₁) := by
      have hfn : (fun v₁ => f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
            W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)) =
          fun v₁ => (W₂ v₂ * W₀) *
            (f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁) := by
        funext v₁; rw [hfac v₁ v₂]; ring
      rw [hfn, integral_const_mul]
    have hd : (∫ v₁, W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) ∂(regionHaar N S₁)) =
        (W₂ v₂ * W₀) * Z₁ := by
      have hfn : (fun v₁ => W (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂)) =
          fun v₁ => (W₂ v₂ * W₀) * W₁ v₁ := by
        funext v₁; rw [hfac v₁ v₂]; ring
      rw [hfn, integral_const_mul]
    rw [hn, hd, mul_div_mul_left _ _ (ne_of_gt (mul_pos (hW₂_pos v₂) hW₀_pos))]
  have hW_at₁ : ∀ v₁ : RegionSub S₁ → SUN N,
      W (spliceRegionCfg S₁ U v₁) = (W₂ u₂₀ * W₀) * W₁ v₁ := by
    intro v₁
    have hs₂ : spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) u₂₀ = spliceRegionCfg S₁ U v₁ := by
      rw [← spliceRegionCfg_comm hlink U v₁ u₂₀, spliceRegionCfg_self S₂ U]
    rw [← hs₂, hfac v₁ u₂₀]; ring
  have hW_at₂ : ∀ v₂ : RegionSub S₂ → SUN N,
      W (spliceRegionCfg S₂ U v₂) = (W₁ u₁₀ * W₀) * W₂ v₂ := by
    intro v₂
    have hs₁ : spliceRegionCfg S₂ (spliceRegionCfg S₁ U u₁₀) v₂ = spliceRegionCfg S₂ U v₂ := by
      rw [spliceRegionCfg_self S₁ U]
    rw [← hs₁, hfac u₁₀ v₂]; ring
  have hLHS :
      weightedRegionProject W S₁ (weightedRegionProject W S₂ f) U =
        (∫ v₁, (∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
          (W₁ v₁ * W₂ v₂) ∂(regionHaar N S₂)) ∂(regionHaar N S₁)) / (Z₁ * Z₂) := by
    rw [weightedRegionProject_eq_integral_quot]
    unfold weightedRegionDenom
    have hnum :
        (∫ v₁, weightedRegionProject W S₂ f (spliceRegionCfg S₁ U v₁) *
          W (spliceRegionCfg S₁ U v₁) ∂(regionHaar N S₁)) =
        ((W₂ u₂₀ * W₀) / Z₂) *
          ∫ v₁, (∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
            (W₁ v₁ * W₂ v₂) ∂(regionHaar N S₂)) ∂(regionHaar N S₁) := by
      have hfn : (fun v₁ : RegionSub S₁ → SUN N =>
          weightedRegionProject W S₂ f (spliceRegionCfg S₁ U v₁) *
            W (spliceRegionCfg S₁ U v₁)) =
          fun v₁ => ((W₂ u₂₀ * W₀) / Z₂) *
            ∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
              ∂(regionHaar N S₂) := by
        funext v₁
        rw [hP₂_at v₁, hW_at₁ v₁]
        have hmul : W₁ v₁ * ∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂
              ∂(regionHaar N S₂) =
            ∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
              ∂(regionHaar N S₂) := by
          rw [← integral_const_mul]
          congr 1; funext v₂; ring
        have hZ₂_ne : Z₂ ≠ 0 := ne_of_gt hZ₂_pos
        calc ((∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂
                ∂(regionHaar N S₂)) / Z₂) * ((W₂ u₂₀ * W₀) * W₁ v₁)
            = ((W₂ u₂₀ * W₀) / Z₂) *
                (W₁ v₁ * ∫ v₂, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₂ v₂
                  ∂(regionHaar N S₂)) := by field_simp [hZ₂_ne]
          _ = _ := by rw [hmul]
      rw [hfn, integral_const_mul]
    have hden : (∫ v₁, W (spliceRegionCfg S₁ U v₁) ∂(regionHaar N S₁)) =
        (W₂ u₂₀ * W₀) * Z₁ := by
      simp_rw [hW_at₁]
      exact integral_const_mul _ _
    rw [hnum, hden]
    have hZ₁_ne : Z₁ ≠ 0 := ne_of_gt hZ₁_pos
    have hZ₂_ne : Z₂ ≠ 0 := ne_of_gt hZ₂_pos
    have hW₂_ne : W₂ u₂₀ ≠ 0 := ne_of_gt (hW₂_pos u₂₀)
    have hW₀_ne : W₀ ≠ 0 := ne_of_gt hW₀_pos
    field_simp [hZ₁_ne, hZ₂_ne, hW₂_ne, hW₀_ne]
  have hRHS :
      weightedRegionProject W S₂ (weightedRegionProject W S₁ f) U =
        (∫ v₂, (∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
          (W₁ v₁ * W₂ v₂) ∂(regionHaar N S₁)) ∂(regionHaar N S₂)) / (Z₁ * Z₂) := by
    rw [weightedRegionProject_eq_integral_quot]
    unfold weightedRegionDenom
    have hnum :
        (∫ v₂, weightedRegionProject W S₁ f (spliceRegionCfg S₂ U v₂) *
          W (spliceRegionCfg S₂ U v₂) ∂(regionHaar N S₂)) =
        ((W₁ u₁₀ * W₀) / Z₁) *
          ∫ v₂, (∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) *
            (W₁ v₁ * W₂ v₂) ∂(regionHaar N S₁)) ∂(regionHaar N S₂) := by
      have hfn : (fun v₂ : RegionSub S₂ → SUN N =>
          weightedRegionProject W S₁ f (spliceRegionCfg S₂ U v₂) *
            W (spliceRegionCfg S₂ U v₂)) =
          fun v₂ => ((W₁ u₁₀ * W₀) / Z₁) *
            ∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
              ∂(regionHaar N S₁) := by
        funext v₂
        rw [hP₁_at v₂, hW_at₂ v₂]
        have hmul : W₂ v₂ * ∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁
              ∂(regionHaar N S₁) =
            ∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * (W₁ v₁ * W₂ v₂)
              ∂(regionHaar N S₁) := by
          rw [← integral_const_mul]
          congr 1; funext v₁; ring
        have hZ₁_ne : Z₁ ≠ 0 := ne_of_gt hZ₁_pos
        calc ((∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁
                ∂(regionHaar N S₁)) / Z₁) * ((W₁ u₁₀ * W₀) * W₂ v₂)
            = ((W₁ u₁₀ * W₀) / Z₁) *
                (W₂ v₂ * ∫ v₁, f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U v₁) v₂) * W₁ v₁
                  ∂(regionHaar N S₁)) := by field_simp [hZ₁_ne]
          _ = _ := by rw [hmul]
      rw [hfn, integral_const_mul]
    have hden : (∫ v₂, W (spliceRegionCfg S₂ U v₂) ∂(regionHaar N S₂)) =
        (W₁ u₁₀ * W₀) * Z₂ := by
      simp_rw [hW_at₂]
      exact integral_const_mul _ _
    rw [hnum, hden]
    have hZ₁_ne : Z₁ ≠ 0 := ne_of_gt hZ₁_pos
    have hZ₂_ne : Z₂ ≠ 0 := ne_of_gt hZ₂_pos
    have hW₁_ne : W₁ u₁₀ ≠ 0 := ne_of_gt (hW₁_pos u₁₀)
    have hW₀_ne : W₀ ≠ 0 := ne_of_gt hW₀_pos
    field_simp [hZ₁_ne, hZ₂_ne, hW₁_ne, hW₀_ne]
  rw [hLHS, hRHS]
  congr 1
  let F_prod : (RegionSub S₁ → SUN N) × (RegionSub S₂ → SUN N) → ℝ := fun p =>
    f (spliceRegionCfg S₂ (spliceRegionCfg S₁ U p.1) p.2) * (W₁ p.1 * W₂ p.2)
  have hsp_cont : Continuous
      (fun p : (RegionSub S₁ → SUN N) × (RegionSub S₂ → SUN N) =>
        spliceRegionCfg S₂ (spliceRegionCfg S₁ U p.1) p.2) :=
    (continuous_spliceRegionCfg_uncurry N S₂).comp
      (((continuous_spliceRegionCfg_right S₁ U).comp continuous_fst).prodMk continuous_snd)
  have hF_cont : Continuous F_prod :=
    (hf.comp hsp_cont).mul ((hW₁_cont.comp continuous_fst).mul (hW₂_cont.comp continuous_snd))
  have hF_int : Integrable F_prod ((regionHaar N S₁).prod (regionHaar N S₂)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_prod F_prod hF_int, integral_prod_symm F_prod hF_int]

/-- **Automatic Overlapping-Block Commutation for `posTaylorAnchorInterfaceWeight`**:
Whenever `20 * k ν ≤ L ν` and `2 ≤ gridRangeDist (i - j)` (in particular for active-core vs
radius-6 shell pairs `gridRangeDist (i - z) ≤ 4` and `gridRangeDist (j - z) = 6`), the conditional
projections `weightedRegionProject (posTaylorAnchorInterfaceWeight ...) (overlapBlockLinks L k i)`
and `weightedRegionProject (posTaylorAnchorInterfaceWeight ...) (overlapBlockLinks L k j)` commute
identically on all continuous observables. -/
theorem weightedRegionProject_posTaylorAnchorInterfaceWeight_comm
    {N : ℕ} (hN : 1 ≤ N) {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ ν : Fin 4, 20 * k ν ≤ L ν)
    (P_inc : Finset (Plaquette4D L)) (S_ret : Finset (Link4D L))
    {𝒜 : Finset (SUN N)} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ g : SUN N, ∃ a ∈ 𝒜, ∀ r s : Fin N, ‖(g.1 - a.1) r s‖ ≤ h / 2)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ)
    {i j : BlockGrid4D k} (hdist : 2 ≤ gridRangeDist (i - j))
    {g : GaugeConfig N L → ℝ} (hg : Continuous g) (U : GaugeConfig N L) :
    let W := posTaylorAnchorInterfaceWeight P_inc S_ret 𝒜 h β m
    weightedRegionProject W (overlapBlockLinks L k i)
        (weightedRegionProject W (overlapBlockLinks L k j) g) U =
      weightedRegionProject W (overlapBlockLinks L k j)
        (weightedRegionProject W (overlapBlockLinks L k i) g) U := by
  intro W
  let Φ (p : Plaquette4D L) (U' : GaugeConfig N L) : ℝ :=
    truncExpPoly m (shiftedMatrixPlaquetteArg β (interfaceAnchorConfig S_ret 𝒜 h U') p)
  have hW_eq : W = fun U' => ∏ p ∈ P_inc, Φ p U' := rfl
  rw [hW_eq]
  have hΦ_cont : ∀ p ∈ P_inc, Continuous (Φ p) := fun p _ => by
    have hc := continuous_posTaylorAnchorInterfaceWeight
      ({p} : Finset (Plaquette4D L)) S_ret hh hcover β m
    have hsingle : posTaylorAnchorInterfaceWeight ({p} : Finset (Plaquette4D L)) S_ret 𝒜 h β m = Φ p := by
      funext U'
      unfold posTaylorAnchorInterfaceWeight
      exact Finset.prod_singleton _ _
    rwa [hsingle] at hc
  have hΦ_pos : ∀ p ∈ P_inc, ∀ U', 0 < Φ p U' := fun p _ U' =>
    truncExpPoly_pos m
      (shiftedMatrixPlaquetteArg_bounds hN hβ p
        (fun e _ => inSUNConvexHull_interfaceAnchorConfig S_ret hh hcover U' e)).1
  have hΦ_loc : ∀ p ∈ P_inc, ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e ∈ plaquetteLinks p, U₁ e = U₂ e) → Φ p U₁ = Φ p U₂ := by
    intro p _ U₁ U₂ heq
    have hhol : matrixPlaquetteHolonomy (interfaceAnchorConfig S_ret 𝒜 h U₁) p =
        matrixPlaquetteHolonomy (interfaceAnchorConfig S_ret 𝒜 h U₂) p := by
      refine matrixPlaquetteHolonomy_congr_plaquetteLinks p fun e hep => ?_
      by_cases hes : e ∈ S_ret
      · rw [interfaceAnchorConfig_mem S_ret 𝒜 h U₁ hes,
          interfaceAnchorConfig_mem S_ret 𝒜 h U₂ hes]
        exact congrArg (anchorInterpMatrix 𝒜 h) (heq e hep)
      · rw [interfaceAnchorConfig_not_mem S_ret 𝒜 h U₁ hes,
          interfaceAnchorConfig_not_mem S_ret 𝒜 h U₂ hes]
        exact congrArg Subtype.val (heq e hep)
    dsimp only [Φ]
    unfold shiftedMatrixPlaquetteArg
    rw [hhol]
  exact weightedRegionProject_plaquetteProd_comm_of_plaquetteDisjoint
    P_inc Φ hΦ_cont hΦ_pos hΦ_loc
    (arePlaquetteDisjoint_overlapBlockLinks_of_two_le hscale hdist) hg U


private theorem splice_radonNikodym_bounds
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β : ℝ) {lam : ℝ}
    {U : GaugeConfig N L} {C_ext : ℝ} (_hC : 0 < C_ext)
    (hsand : ∀ v : RegionSub R → SUN N,
      Real.exp (-lam / 2) * C_ext * W (spliceRegionCfg R U v) ≤
          boltzmannWeight β (spliceRegionCfg R U v) ∧
        boltzmannWeight β (spliceRegionCfg R U v) ≤
          Real.exp (lam / 2) * C_ext * W (spliceRegionCfg R U v))
    (w : RegionSub R → SUN N)
    {g : GaugeConfig N L → ℝ} (hg : Continuous g) (hnn : ∀ V, 0 ≤ g V) :
    let U' := spliceRegionCfg R U w
    Real.exp (-lam) * regionGibbsProject S β g U' ≤ weightedRegionProject W S g U' ∧
      weightedRegionProject W S g U' ≤ Real.exp lam * regionGibbsProject S β g U' := by
  intro U'
  have hsub_sand : ∀ v_S : RegionSub S → SUN N,
      Real.exp (-lam / 2) * C_ext * W (spliceRegionCfg S U' v_S) ≤
          boltzmannWeight β (spliceRegionCfg S U' v_S) ∧
        boltzmannWeight β (spliceRegionCfg S U' v_S) ≤
          Real.exp (lam / 2) * C_ext * W (spliceRegionCfg S U' v_S) := by
    intro v_S
    let v_R : RegionSub R → SUN N := fun e => spliceRegionCfg S U' v_S e.1
    have hsp_eq : spliceRegionCfg R U v_R = spliceRegionCfg S U' v_S := by
      funext e
      by_cases heR : e ∈ R
      · rw [spliceRegionCfg_apply_mem R U v_R heR]
      · have heS : e ∉ S := fun h => heR (hsub h)
        rw [spliceRegionCfg_apply_not_mem R U v_R heR,
          spliceRegionCfg_apply_not_mem S U' v_S heS]
        exact (spliceRegionCfg_apply_not_mem R U w heR).symm
    simpa only [hsp_eq] using hsand v_R
  have hw_int : Integrable (fun v_S : RegionSub S → SUN N =>
      W (spliceRegionCfg S U' v_S)) (regionHaar N S) :=
    (hW_cont.comp (continuous_spliceRegionCfg_right S U')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbw_int : Integrable (fun v_S : RegionSub S → SUN N =>
      boltzmannWeight β (spliceRegionCfg S U' v_S)) (regionHaar N S) :=
    ((continuous_boltzmannWeight β).comp
      (continuous_spliceRegionCfg_right S U')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgw_int : Integrable (fun v_S : RegionSub S → SUN N =>
      g (spliceRegionCfg S U' v_S) * W (spliceRegionCfg S U' v_S)) (regionHaar N S) :=
    (((hg.comp (continuous_spliceRegionCfg_right S U')).mul
      (hW_cont.comp (continuous_spliceRegionCfg_right S U')))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgbw_int : Integrable (fun v_S : RegionSub S → SUN N =>
      g (spliceRegionCfg S U' v_S) * boltzmannWeight β (spliceRegionCfg S U' v_S))
      (regionHaar N S) :=
    (((hg.comp (continuous_spliceRegionCfg_right S U')).mul
      ((continuous_boltzmannWeight β).comp
        (continuous_spliceRegionCfg_right S U')))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hden_lo : Real.exp (-lam / 2) * C_ext * weightedRegionDenom W S U' ≤
      regionGibbsDenom S β U' := by
    unfold weightedRegionDenom regionGibbsDenom
    rw [← integral_const_mul]
    exact integral_mono (hw_int.const_mul _) hbw_int fun v_S => (hsub_sand v_S).1
  have hden_hi : regionGibbsDenom S β U' ≤
      Real.exp (lam / 2) * C_ext * weightedRegionDenom W S U' := by
    unfold weightedRegionDenom regionGibbsDenom
    rw [← integral_const_mul]
    exact integral_mono hbw_int (hw_int.const_mul _) fun v_S => (hsub_sand v_S).2
  have hnum_lo :
      Real.exp (-lam / 2) * C_ext *
        (∫ v_S : RegionSub S → SUN N,
          g (spliceRegionCfg S U' v_S) * W (spliceRegionCfg S U' v_S) ∂(regionHaar N S)) ≤
      (∫ v_S : RegionSub S → SUN N,
        g (spliceRegionCfg S U' v_S) * boltzmannWeight β (spliceRegionCfg S U' v_S)
          ∂(regionHaar N S)) := by
    rw [← integral_const_mul]
    refine integral_mono (hgw_int.const_mul _) hgbw_int fun v_S => ?_
    have hm := mul_le_mul_of_nonneg_left (hsub_sand v_S).1 (hnn (spliceRegionCfg S U' v_S))
    linarith
  have hnum_hi :
      (∫ v_S : RegionSub S → SUN N,
        g (spliceRegionCfg S U' v_S) * boltzmannWeight β (spliceRegionCfg S U' v_S)
          ∂(regionHaar N S)) ≤
      Real.exp (lam / 2) * C_ext *
        (∫ v_S : RegionSub S → SUN N,
          g (spliceRegionCfg S U' v_S) * W (spliceRegionCfg S U' v_S) ∂(regionHaar N S)) := by
    rw [← integral_const_mul]
    refine integral_mono hgbw_int (hgw_int.const_mul _) fun v_S => ?_
    have hm := mul_le_mul_of_nonneg_left (hsub_sand v_S).2 (hnn (spliceRegionCfg S U' v_S))
    linarith
  have hdenW_pos : 0 < weightedRegionDenom W S U' :=
    weightedRegionDenom_pos hW_cont hW_pos S U'
  have hdenB_pos : 0 < regionGibbsDenom S β U' :=
    regionGibbsDenom_pos S β U'
  set IW : ℝ := ∫ v_S : RegionSub S → SUN N,
      g (spliceRegionCfg S U' v_S) * W (spliceRegionCfg S U' v_S) ∂(regionHaar N S)
  set IB : ℝ := ∫ v_S : RegionSub S → SUN N,
      g (spliceRegionCfg S U' v_S) * boltzmannWeight β (spliceRegionCfg S U' v_S) ∂(regionHaar N S)
  set DW : ℝ := weightedRegionDenom W S U'
  set DB : ℝ := regionGibbsDenom S β U'
  have hnumW_nn : 0 ≤ IW :=
    integral_nonneg fun v_S => mul_nonneg (hnn _) (le_of_lt (hW_pos _))
  rw [weightedRegionProject_eq_integral_quot]
  change Real.exp (-lam) * (IB / DB) ≤ IW / DW ∧ IW / DW ≤ Real.exp lam * (IB / DB)
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hdenB_pos hdenW_pos]
    have hm1 : (Real.exp (-lam) * IB) * DW ≤
        (Real.exp (-lam) * (Real.exp (lam / 2) * C_ext * IW)) * DW :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum_hi (le_of_lt (Real.exp_pos (-lam))))
        (le_of_lt hdenW_pos)
    have hexp_eq :
        (Real.exp (-lam) * (Real.exp (lam / 2) * C_ext * IW)) * DW =
          IW * (Real.exp (-lam / 2) * C_ext * DW) := by
      have he : Real.exp (-lam) * Real.exp (lam / 2) = Real.exp (-lam / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (Real.exp (-lam) * (Real.exp (lam / 2) * C_ext * IW)) * DW
          = IW * ((Real.exp (-lam) * Real.exp (lam / 2)) * C_ext * DW) := by ring
        _ = IW * (Real.exp (-lam / 2) * C_ext * DW) := by rw [he]
    have hm2 : IW * (Real.exp (-lam / 2) * C_ext * DW) ≤ IW * DB :=
      mul_le_mul_of_nonneg_left hden_lo hnumW_nn
    linarith
  · rw [← mul_div_assoc, div_le_div_iff₀ hdenW_pos hdenB_pos]
    have hm1 : IW * DB ≤ IW * (Real.exp (lam / 2) * C_ext * DW) :=
      mul_le_mul_of_nonneg_left hden_hi hnumW_nn
    have hexp_eq :
        IW * (Real.exp (lam / 2) * C_ext * DW) =
          (Real.exp lam * (Real.exp (-lam / 2) * C_ext * IW)) * DW := by
      have he : Real.exp lam * Real.exp (-lam / 2) = Real.exp (lam / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc IW * (Real.exp (lam / 2) * C_ext * DW)
          = IW * ((Real.exp lam * Real.exp (-lam / 2)) * C_ext * DW) := by rw [he]
        _ = (Real.exp lam * (Real.exp (-lam / 2) * C_ext * IW)) * DW := by ring
    have hm2 : (Real.exp lam * (Real.exp (-lam / 2) * C_ext * IW)) * DW ≤
        (Real.exp lam * IB) * DW :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum_lo (le_of_lt (Real.exp_pos lam)))
        (le_of_lt hdenW_pos)
    linarith

private theorem sweepFree_combine_real
    {lam θ_fin Y_β Y_W X_W2 QX_W Mix_W X_β2 QX_β Mix_β : ℝ}
    (hlam : 0 ≤ lam) (hθ : 0 ≤ θ_fin) (hMix_nn : 0 ≤ Mix_β)
    (hY_lb : Real.exp (-lam) * Y_β ≤ Y_W)
    (hJW : θ_fin * Y_W ≤ X_W2 + ((1 : ℝ) / 1000) * QX_W + ((5922871 : ℝ) / 8682000) * Mix_W)
    (hX_ub : X_W2 + ((1 : ℝ) / 1000) * QX_W ≤
      Real.exp lam * (1 + Real.sqrt 579100 * (Real.exp lam - 1)) ^ 2 *
        (X_β2 + ((1 : ℝ) / 1000) * QX_β))
    (hMix_ub : Mix_W ≤ Real.exp lam * Mix_β) :
    (sweepFreePatchShellFactor lam * θ_fin) * Y_β ≤
      X_β2 + ((1 : ℝ) / 1000) * QX_β + ((5922871 : ℝ) / 8682000) * Mix_β := by
  set s : ℝ := Real.sqrt 579100 * (Real.exp lam - 1)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp lam := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hlam
  have hs_nn : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have h1ps_pos : 0 < 1 + s := by linarith
  have h1ps_sq_ge1 : 1 ≤ (1 + s) ^ 2 := by nlinarith
  have he_pos : 0 < Real.exp lam := Real.exp_pos lam
  have hMix_ub2 : Mix_W ≤ Real.exp lam * (1 + s) ^ 2 * Mix_β := by
    have hm : Real.exp lam * Mix_β ≤ Real.exp lam * (1 + s) ^ 2 * Mix_β := by
      have h1 : Real.exp lam * 1 ≤ Real.exp lam * (1 + s) ^ 2 :=
        mul_le_mul_of_nonneg_left h1ps_sq_ge1 (le_of_lt he_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 hMix_nn
      linarith
    exact le_trans hMix_ub hm
  have hscaled :
      θ_fin * (Real.exp (-lam) * Y_β) ≤
        Real.exp lam * (1 + s) ^ 2 *
          (X_β2 + ((1 : ℝ) / 1000) * QX_β + ((5922871 : ℝ) / 8682000) * Mix_β) := by
    have h1 : θ_fin * (Real.exp (-lam) * Y_β) ≤ θ_fin * Y_W :=
      mul_le_mul_of_nonneg_left hY_lb hθ
    have h2 : ((5922871 : ℝ) / 8682000) * Mix_W ≤
        ((5922871 : ℝ) / 8682000) * (Real.exp lam * (1 + s) ^ 2 * Mix_β) :=
      mul_le_mul_of_nonneg_left hMix_ub2 (by norm_num)
    linarith
  have hden_pos : 0 < Real.exp lam * (1 + s) ^ 2 :=
    mul_pos he_pos (sq_pos_of_pos h1ps_pos)
  rw [mul_comm (Real.exp lam * (1 + s) ^ 2)] at hscaled
  have hdiv := (div_le_iff₀ hden_pos).mpr hscaled
  have hfac_eq :
      (θ_fin * (Real.exp (-lam) * Y_β)) / (Real.exp lam * (1 + s) ^ 2) =
        (sweepFreePatchShellFactor lam * θ_fin) * Y_β := by
    unfold sweepFreePatchShellFactor
    change (θ_fin * (Real.exp (-lam) * Y_β)) / (Real.exp lam * (1 + s) ^ 2) =
      ((Real.exp (-2 * lam) / (1 + s) ^ 2) * θ_fin) * Y_β
    have he2 : Real.exp (-2 * lam) = Real.exp (-lam) / Real.exp lam := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [he2]
    have he_ne : Real.exp lam ≠ 0 := ne_of_gt he_pos
    have hs_ne : (1 + s) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos h1ps_pos)
    field_simp [he_ne, hs_ne]
  rwa [hfac_eq] at hdiv

private theorem continuous_const_mul_fn {X : Type*} [TopologicalSpace X] (c : ℝ)
    {f : X → ℝ} (hf : Continuous f) : Continuous (fun x => c * f x) :=
  continuous_const.mul hf

private theorem continuous_sq_fn {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) : Continuous (fun x => (f x) ^ 2) :=
  hf.pow 2

private theorem continuous_add_fn {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) :=
  hf.add hg

private theorem active_weighted_X_ub_of_splice
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ)
    {Wz : GaugeConfig N L → ℝ} (hWz_cont : Continuous Wz) (hWz_pos : ∀ U', 0 < Wz U')
    (β : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (z : BlockGrid4D k)
    {U : GaugeConfig N L} {C_ext : ℝ} (hC : 0 < C_ext)
    (hsand_U : ∀ v : RegionSub (patchShellLinks L k z) → SUN N,
      Real.exp (-lam / 2) * C_ext * Wz (spliceRegionCfg (patchShellLinks L k z) U v) ≤
          boltzmannWeight β (spliceRegionCfg (patchShellLinks L k z) U v) ∧
        boltzmannWeight β (spliceRegionCfg (patchShellLinks L k z) U v) ≤
          Real.exp (lam / 2) * C_ext * Wz (spliceRegionCfg (patchShellLinks L k z) U v))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    let Rz := patchShellLinks L k z
    weightedRegionProject Wz Rz (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) U +
        ((1 : ℝ) / 1000) * weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U ≤
      Real.exp lam * (1 + Real.sqrt 579100 * (Real.exp lam - 1)) ^ 2 *
        (regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
          ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U) := by
  intro Rz
  let w₀ : RegionSub Rz → SUN N := fun e => U e.1
  have hw₀ : spliceRegionCfg Rz U w₀ = U := by
    funext e
    by_cases he : e ∈ Rz
    · exact spliceRegionCfg_apply_mem Rz U w₀ he
    · exact spliceRegionCfg_apply_not_mem Rz U w₀ he
  -- 1) `weightedPatchQuadX` upper bound via single-block variational minimum
  have hQX_ub :
      weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U ≤
        Real.exp lam * regionGibbsProject Rz β (patchQuadX L k β z f) U := by
    have hvar : weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U ≤
        weightedRegionProject Wz Rz (patchQuadX L k β z f) U := by
      unfold weightedPatchQuadX patchQuadX
      rw [weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
            (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
              (weightedRegionResidual Wz (overlapBlockLinks L k i) f U') ^ 2)
            (fun i _ => continuous_const_mul_fn _
              (continuous_sq_fn (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf))) U,
        weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
          (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
            (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
          (fun i _ => continuous_const_mul_fn _
            (continuous_sq_fn (continuous_regionGibbsResidual _ β hf))) U]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [weightedRegionProject_const_mul, weightedRegionProject_const_mul]
      by_cases hi5 : gridRangeDist (i - z) ≤ 5
      · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightW_nonneg _)
        have hsub_i : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
        exact weightedRegionProject_sq_residual_le_of_compl hWz_cont hWz_pos hsub_i hf
          (continuous_regionGibbsProject _ β hf)
          (fun _ _ heq => regionGibbsProject_congr_compl _ β f heq) U
      · rw [rad6WeightW_eq_zero_of_ge_six (by omega), zero_mul, zero_mul]
    have hrn_raw := splice_radonNikodym_bounds hWz_cont hWz_pos (Finset.Subset.refl Rz) β hC
      hsand_U w₀ (continuous_patchQuadX L k β z hf)
      (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _))
    have hrn : weightedRegionProject Wz Rz (patchQuadX L k β z f) U ≤
        Real.exp lam * regionGibbsProject Rz β (patchQuadX L k β z f) U := by
      have h2 := hrn_raw.2
      rw [hw₀] at h2
      exact h2
    exact le_trans hvar hrn
  -- 2) Per-block residual difference `P_{Rz, β}((Q_i^W f - Q_{i, β} f)²) ≤ (exp lam - 1)² P_{Rz, β}((Q_{i, β} f)²)`
  have hd_le : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 5 →
      regionGibbsProject Rz β
          (fun U' => (weightedRegionResidual Wz (overlapBlockLinks L k i) f U' -
            regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U ≤
        (Real.exp lam - 1) ^ 2 *
          regionGibbsProject Rz β
            (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U := by
    intro i hi5
    set Si := overlapBlockLinks L k i
    have hsub_i : Si ⊆ Rz := subset_patchShellLinks (by omega)
    let g : GaugeConfig N L → ℝ := regionGibbsResidual Si β f
    have hg : Continuous g := continuous_regionGibbsResidual Si β hf
    let gPos : GaugeConfig N L → ℝ := fun U' => max (g U') 0
    let gNeg : GaugeConfig N L → ℝ := fun U' => max (-g U') 0
    have hgPos : Continuous gPos := hg.max continuous_const
    have hgNeg : Continuous gNeg := hg.neg.max continuous_const
    have hg_sub : g = fun U' => gPos U' - gNeg U' := by
      funext U'; dsimp only [gPos, gNeg]
      rcases le_total 0 (g U') with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hg_abs : (fun U' => |g U'|) = fun U' => gPos U' + gNeg U' := by
      funext U'; dsimp only [gPos, gNeg]
      rcases le_total 0 (g U') with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    have hpt_i : ∀ w : RegionSub Rz → SUN N,
        let U' := spliceRegionCfg Rz U w
        (weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U') ^ 2 ≤
          (Real.exp lam - 1) ^ 2 *
            regionGibbsProject Si β (fun U'' => (g U'') ^ 2) U' := by
      intro w U'
      have hrel : weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U' =
          -weightedRegionProject Wz Si g U' := by
        have hfix : weightedRegionProject Wz Si (regionGibbsProject Si β f) U' =
            regionGibbsProject Si β f U' :=
          weightedRegionProject_of_compl hWz_cont hWz_pos Si
            (fun _ _ heq => regionGibbsProject_congr_compl Si β f heq) U'
        have hadd := weightedRegionProject_add hWz_cont Si hg
          (continuous_regionGibbsProject Si β hf) U'
        have hfeq : weightedRegionProject Wz Si f U' =
            weightedRegionProject Wz Si (fun W' => g W' + regionGibbsProject Si β f W') U' := by
          congr 1; funext W'; dsimp only [g]; unfold regionGibbsResidual; ring
        unfold weightedRegionResidual regionGibbsResidual
        rw [hfeq, hadd, hfix]; ring
      have hmean0 : regionGibbsProject Si β g U' = 0 :=
        regionGibbsProject_residual_eq_zero Si β hf U'
      have hpn_eq : regionGibbsProject Si β gPos U' = regionGibbsProject Si β gNeg U' := by
        have hsub := regionGibbsProject_sub Si β hgPos hgNeg U'
        rw [← hg_sub] at hsub
        linarith
      have habs_eq : regionGibbsProject Si β (fun W' => |g W'|) U' =
          2 * regionGibbsProject Si β gPos U' := by
        have hadd := regionGibbsProject_add Si β (f := gPos) (g := gNeg) hgPos hgNeg U'
        have heq_p : regionGibbsProject Si β (fun W' => |g W'|) U' =
            regionGibbsProject Si β (fun W' => gPos W' + gNeg W') U' := by congr 1
        rw [heq_p, hadd, hpn_eq]; ring
      have hrn_pos := splice_radonNikodym_bounds hWz_cont hWz_pos hsub_i β hC hsand_U w
        hgPos (fun _ => le_max_right _ _)
      have hrn_neg := splice_radonNikodym_bounds hWz_cont hWz_pos hsub_i β hC hsand_U w
        hgNeg (fun _ => le_max_right _ _)
      dsimp only at hrn_pos hrn_neg
      have hPW_sub : weightedRegionProject Wz Si g U' =
          weightedRegionProject Wz Si gPos U' - weightedRegionProject Wz Si gNeg U' := by
        have heq_g : weightedRegionProject Wz Si g U' =
            weightedRegionProject Wz Si (fun W' => gPos W' - gNeg W') U' := by congr 1
        rw [heq_g, weightedRegionProject_sub hWz_cont Si hgPos hgNeg U']
      have hhalf_le : (Real.exp lam - Real.exp (-lam)) / 2 ≤ Real.exp lam - 1 := by
        have he_pos : 0 < Real.exp lam := Real.exp_pos _
        rw [Real.exp_neg lam]
        have hsq : 0 ≤ (Real.exp lam - 1) ^ 2 / (2 * Real.exp lam) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hid : (Real.exp lam - 1) - (Real.exp lam - (Real.exp lam)⁻¹) / 2 =
            (Real.exp lam - 1) ^ 2 / (2 * Real.exp lam) := by
          field_simp [ne_of_gt he_pos]; ring
        linarith
      have hp_nn : 0 ≤ regionGibbsProject Si β gPos U' :=
        regionGibbsProject_nonneg Si β U' fun _ => le_max_right _ _
      have habs_PW : |weightedRegionProject Wz Si g U'| ≤
          (Real.exp lam - 1) * regionGibbsProject Si β (fun W' => |g W'|) U' := by
        rw [hPW_sub]
        rw [← hpn_eq] at hrn_neg
        have habs1 : |weightedRegionProject Wz Si gPos U' - weightedRegionProject Wz Si gNeg U'| ≤
            ((Real.exp lam - Real.exp (-lam)) / 2) *
              regionGibbsProject Si β (fun W' => |g W'|) U' := by
          rw [habs_eq]
          exact abs_le.mpr ⟨by linarith [hrn_pos.1, hrn_neg.2], by linarith [hrn_pos.2, hrn_neg.1]⟩
        exact le_trans habs1 (mul_le_mul_of_nonneg_right hhalf_le (by linarith))
      rw [hrel, neg_sq, ← sq_abs]
      calc
        |weightedRegionProject Wz Si g U'| ^ 2
            ≤ ((Real.exp lam - 1) * regionGibbsProject Si β (fun W' => |g W'|) U') ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs_PW 2
        _ = (Real.exp lam - 1) ^ 2 * (regionGibbsProject Si β (fun W' => |g W'|) U') ^ 2 := by ring
        _ ≤ (Real.exp lam - 1) ^ 2 * regionGibbsProject Si β (fun W' => (g W') ^ 2) U' := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hj := sq_regionGibbsProject_le Si β (h := fun W' => |g W'|) hg.abs U'
              simpa only [sq_abs] using hj
    have hc_diff : Continuous (fun U' =>
        (weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U') ^ 2) :=
      continuous_sq_fn ((continuous_weightedRegionResidual hWz_cont hWz_pos Si hf).sub hg)
    have hc_g2 : Continuous (fun U'' => (g U'') ^ 2) := continuous_sq_fn hg
    calc
      regionGibbsProject Rz β
          (fun U' => (weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U') ^ 2) U
          ≤ regionGibbsProject Rz β
              (fun U' => (Real.exp lam - 1) ^ 2 *
                regionGibbsProject Si β (fun U'' => (g U'') ^ 2) U') U :=
            regionGibbsProject_mono Rz β
              (f := fun U' => (weightedRegionResidual Wz Si f U' -
                regionGibbsResidual Si β f U') ^ 2)
              (g := fun U' => (Real.exp lam - 1) ^ 2 *
                regionGibbsProject Si β (fun U'' => (g U'') ^ 2) U')
              hc_diff
              (continuous_const_mul_fn _ (continuous_regionGibbsProject Si β hc_g2)) U
              fun v => hpt_i v
      _ = (Real.exp lam - 1) ^ 2 *
            regionGibbsProject Rz β (fun U' => (g U') ^ 2) U := by
            rw [regionGibbsProject_const_mul, regionGibbsProject_subset_right hsub_i β hc_g2 U]
  -- 3) Sum over active blocks using `∑ w_i = 5791 / 10`
  have hsum_w : (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) = (5791 : ℝ) / 10 := by
    have hbij :
        (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) =
          ∑ h : BlockGrid4D k, rad6WeightW (gridRangeDist h) := by
      refine Finset.sum_bij (fun i _ => i - z)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => sub_left_injective h)
        (fun h _ => ⟨h + z, Finset.mem_univ _, add_sub_cancel_right h z⟩)
        (fun _ _ => rfl)
    rw [hbij, sum_rad6WeightW_eq hk]
  have hXdiff_le :
      regionGibbsProject Rz β
          (fun U' => (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2) U ≤
        ((5791 : ℝ) / 10) * (Real.exp lam - 1) ^ 2 *
          regionGibbsProject Rz β (patchQuadX L k β z f) U := by
    let d (i : BlockGrid4D k) (U' : GaugeConfig N L) : ℝ :=
      weightedRegionResidual Wz (overlapBlockLinks L k i) f U' -
        regionGibbsResidual (overlapBlockLinks L k i) β f U'
    have hd_cont : ∀ i, Continuous (d i) := fun i =>
      (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf).sub
        (continuous_regionGibbsResidual _ β hf)
    have hpt : ∀ U' : GaugeConfig N L,
        (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2 ≤
          ((5791 : ℝ) / 10) *
            ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2 := by
      intro U'
      have hsub_sum : weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U' =
          ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * d i U' := by
        unfold weightedPatchOpX patchOpX
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [d]; ring
      rw [hsub_sum, ← hsum_w]
      have hlag : 0 ≤ ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
          rad6WeightW (gridRangeDist (i - z)) *
            rad6WeightW (gridRangeDist (j - z)) * (d i U' - d j U') ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (rad6WeightW_nonneg _) (rad6WeightW_nonneg _)) (sq_nonneg _)
      have hexp_cs :
          (∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
            rad6WeightW (gridRangeDist (i - z)) *
              rad6WeightW (gridRangeDist (j - z)) * (d i U' - d j U') ^ 2) =
            2 * ((∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) *
              (∑ j : BlockGrid4D k, rad6WeightW (gridRangeDist (j - z)) * (d j U') ^ 2) -
              (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * d i U') ^ 2) := by
        have h1 : ∀ i ∈ (Finset.univ : Finset (BlockGrid4D k)),
            (∑ j : BlockGrid4D k,
              rad6WeightW (gridRangeDist (i - z)) *
                rad6WeightW (gridRangeDist (j - z)) * (d i U' - d j U') ^ 2) =
              (rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) *
                (∑ j : BlockGrid4D k, rad6WeightW (gridRangeDist (j - z))) +
              rad6WeightW (gridRangeDist (i - z)) *
                (∑ j : BlockGrid4D k, rad6WeightW (gridRangeDist (j - z)) * (d j U') ^ 2) -
              2 * (rad6WeightW (gridRangeDist (i - z)) * d i U') *
                (∑ j : BlockGrid4D k, rad6WeightW (gridRangeDist (j - z)) * d j U') := by
          intro i _
          have ht : ∀ j : BlockGrid4D k,
              rad6WeightW (gridRangeDist (i - z)) *
                rad6WeightW (gridRangeDist (j - z)) * (d i U' - d j U') ^ 2 =
              (rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) *
                rad6WeightW (gridRangeDist (j - z)) +
              rad6WeightW (gridRangeDist (i - z)) *
                (rad6WeightW (gridRangeDist (j - z)) * (d j U') ^ 2) -
              2 * (rad6WeightW (gridRangeDist (i - z)) * d i U') *
                (rad6WeightW (gridRangeDist (j - z)) * d j U') := fun _ => by ring
          simp_rw [ht]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      linarith
    have hc_wx : Continuous (weightedPatchOpX L k Wz z f) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const_mul_fn _ (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)
    have hc_sumd : Continuous (fun U' => ∑ i : BlockGrid4D k,
        rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) :=
      continuous_finsetSum _ fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hd_cont i))
    have hmono := regionGibbsProject_mono Rz β
      (f := fun U' => (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2)
      (g := fun U' => ((5791 : ℝ) / 10) *
        ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2)
      (continuous_sq_fn (hc_wx.sub (continuous_patchOpX L k β z hf)))
      (continuous_const_mul_fn _ hc_sumd) U fun _ => hpt _
    rw [regionGibbsProject_const_mul,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2)
        (fun i _ => continuous_const_mul_fn _ (continuous_sq_fn (hd_cont i))) U] at hmono
    have hsum_le :
        (∑ i : BlockGrid4D k,
          regionGibbsProject Rz β
            (fun U' => rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) U) ≤
        (Real.exp lam - 1) ^ 2 * regionGibbsProject Rz β (patchQuadX L k β z f) U := by
      unfold patchQuadX
      rw [regionGibbsProject_finsetSum Rz β Finset.univ
            (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
            (fun i _ => continuous_const_mul_fn _
              (continuous_sq_fn (continuous_regionGibbsResidual _ β hf))) U,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
      by_cases hi5 : gridRangeDist (i - z) ≤ 5
      · have hm := mul_le_mul_of_nonneg_left (hd_le i hi5) (rad6WeightW_nonneg (gridRangeDist (i - z)))
        calc rad6WeightW (gridRangeDist (i - z)) * regionGibbsProject Rz β (fun U' => (d i U') ^ 2) U
            ≤ rad6WeightW (gridRangeDist (i - z)) *
                ((Real.exp lam - 1) ^ 2 *
                  regionGibbsProject Rz β
                    (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U) := hm
          _ = (Real.exp lam - 1) ^ 2 *
                (rad6WeightW (gridRangeDist (i - z)) *
                  regionGibbsProject Rz β
                    (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U) := by ring
      · rw [rad6WeightW_eq_zero_of_ge_six (by omega), zero_mul, zero_mul, mul_zero]
    have hmul5791 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 5791 / 10)
    rw [← mul_assoc] at hmul5791
    exact le_trans hmono hmul5791
  -- 4) Combine `(weightedPatchOpX)² + (1 / 1000) weightedPatchQuadX`
  set s : ℝ := Real.sqrt 579100 * (Real.exp lam - 1)
  have hs_nn : 0 ≤ s := by
    dsimp only [s]
    have : (1 : ℝ) ≤ Real.exp lam := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hlam
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hc_wx : Continuous (weightedPatchOpX L k Wz z f) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const_mul_fn _ (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)
  have hrn_x :
      weightedRegionProject Wz Rz (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) U ≤
        Real.exp lam *
          regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) U := by
    have hs := (splice_radonNikodym_bounds hWz_cont hWz_pos (Finset.Subset.refl Rz) β hC
      hsand_U w₀ (continuous_sq_fn hc_wx) (fun _ => sq_nonneg _)).2
    rw [hw₀] at hs
    exact hs
  have hPβ_wx_le :
      regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) U ≤
        (1 + s) * regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
          (s + s ^ 2) * ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U := by
    by_cases hs_pos : 0 < s
    · have hpt : ∀ U' : GaugeConfig N L,
          (weightedPatchOpX L k Wz z f U') ^ 2 ≤
            (1 + s) * (patchOpX L k β z f U') ^ 2 +
              ((1 + s) / s) * (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2 := by
        intro U'
        have hdiff :
            ((1 + s) * (patchOpX L k β z f U') ^ 2 +
              ((1 + s) / s) * (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2) -
            (weightedPatchOpX L k Wz z f U') ^ 2 =
            (s * patchOpX L k β z f U' -
              (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U')) ^ 2 / s := by
          field_simp [ne_of_gt hs_pos]; ring
        have hnn : 0 ≤ (s * patchOpX L k β z f U' -
            (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U')) ^ 2 / s :=
          div_nonneg (sq_nonneg _) (le_of_lt hs_pos)
        linarith
      have hc_x1 := continuous_sq_fn (continuous_patchOpX L k β z hf)
      have hc_xd := continuous_sq_fn (hc_wx.sub (continuous_patchOpX L k β z hf))
      have hmono := regionGibbsProject_mono Rz β
        (f := fun U' => (weightedPatchOpX L k Wz z f U') ^ 2)
        (g := fun U' =>
          (1 + s) * (patchOpX L k β z f U') ^ 2 +
            ((1 + s) / s) * (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2)
        (continuous_sq_fn hc_wx)
        (continuous_add_fn (continuous_const_mul_fn _ hc_x1) (continuous_const_mul_fn _ hc_xd))
        U fun _ => hpt _
      rw [regionGibbsProject_add Rz β
            (f := fun U' => (1 + s) * (patchOpX L k β z f U') ^ 2)
            (g := fun U' =>
              ((1 + s) / s) * (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2)
            (continuous_const_mul_fn _ hc_x1) (continuous_const_mul_fn _ hc_xd) U,
        regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
      have hs_sq_eq : ((5791 : ℝ) / 10) * (Real.exp lam - 1) ^ 2 = s ^ 2 * ((1 : ℝ) / 1000) := by
        dsimp only [s]
        have hsq5 : (Real.sqrt 579100) ^ 2 = 579100 := Real.sq_sqrt (by norm_num)
        calc ((5791 : ℝ) / 10) * (Real.exp lam - 1) ^ 2
            = (579100 * (Real.exp lam - 1) ^ 2) * ((1 : ℝ) / 1000) := by ring
          _ = ((Real.sqrt 579100) ^ 2 * (Real.exp lam - 1) ^ 2) * ((1 : ℝ) / 1000) := by rw [hsq5]
          _ = (Real.sqrt 579100 * (Real.exp lam - 1)) ^ 2 * ((1 : ℝ) / 1000) := by ring
      rw [hs_sq_eq] at hXdiff_le
      have hmul := mul_le_mul_of_nonneg_left hXdiff_le (show 0 ≤ (1 + s) / s by positivity)
      have hcancel : ((1 + s) / s) * (s ^ 2 * ((1 : ℝ) / 1000) *
          regionGibbsProject Rz β (patchQuadX L k β z f) U) =
        (s + s ^ 2) * ((1 : ℝ) / 1000) *
          regionGibbsProject Rz β (patchQuadX L k β z f) U := by
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        field_simp [hs_ne]
      rw [hcancel] at hmul
      exact le_trans hmono (add_le_add (le_refl _) hmul)
    · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs_pos) hs_nn
      have he1 : Real.exp lam - 1 = 0 := by
        have hrt_pos : 0 < Real.sqrt 579100 := Real.sqrt_pos.mpr (by norm_num)
        dsimp only [s] at hs0
        exact (mul_eq_zero.mp hs0).resolve_left (ne_of_gt hrt_pos)
      rw [he1] at hXdiff_le
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_mul] at hXdiff_le
      let dX : GaugeConfig N L → ℝ :=
        fun U' => weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U'
      have hdX_cont : Continuous dX := hc_wx.sub (continuous_patchOpX L k β z hf)
      have hdiff_zero : regionGibbsProject Rz β (fun U' => (dX U') ^ 2) U = 0 :=
        le_antisymm hXdiff_le (regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _)
      have hc_x1 := continuous_patchOpX L k β z hf
      have hcross0 :
          regionGibbsProject Rz β (fun U' => patchOpX L k β z f U' * dX U') U = 0 := by
        have hcs := sq_regionGibbsProject_mul_le Rz β hc_x1 hdX_cont U
        rw [hdiff_zero, mul_zero] at hcs
        exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      have hexp_wx :
          (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) =
            fun U' => ((patchOpX L k β z f U') ^ 2 +
              (2 : ℝ) * (patchOpX L k β z f U' * dX U')) + (dX U') ^ 2 := by
        funext U'; dsimp only [dX]; ring
      rw [hexp_wx,
        regionGibbsProject_add Rz β
          (f := fun U' => (patchOpX L k β z f U') ^ 2 +
            (2 : ℝ) * (patchOpX L k β z f U' * dX U'))
          (g := fun U' => (dX U') ^ 2)
          (continuous_add_fn (continuous_sq_fn hc_x1)
            (continuous_const_mul_fn _ (hc_x1.mul hdX_cont)))
          (continuous_sq_fn hdX_cont) U,
        regionGibbsProject_add Rz β
          (f := fun U' => (patchOpX L k β z f U') ^ 2)
          (g := fun U' => (2 : ℝ) * (patchOpX L k β z f U' * dX U'))
          (continuous_sq_fn hc_x1) (continuous_const_mul_fn _ (hc_x1.mul hdX_cont)) U,
        regionGibbsProject_const_mul, hcross0, hdiff_zero, hs0]
      have hzero_alg : ∀ a b : ℝ, (a + 2 * 0) + 0 ≤ (1 + 0) * a + (0 + 0 ^ 2) * ((1 : ℝ) / 1000) * b :=
        fun a b => by linarith
      exact hzero_alg _ _
  have hX1_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U :=
    regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
  have hQX1_nn : 0 ≤ regionGibbsProject Rz β (patchQuadX L k β z f) U :=
    regionGibbsProject_nonneg Rz β U fun _ => patchQuadX_nonneg L k β z f _
  have he_pos : 0 < Real.exp lam := Real.exp_pos lam
  have h1 : weightedRegionProject Wz Rz (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) U ≤
      Real.exp lam *
        ((1 + s) * regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
          (s + s ^ 2) * ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U) :=
    le_trans hrn_x (mul_le_mul_of_nonneg_left hPβ_wx_le (le_of_lt he_pos))
  have h2 : ((1 : ℝ) / 1000) * weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U ≤
      Real.exp lam * (((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U) := by
    have hm := mul_le_mul_of_nonneg_left hQX_ub (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    calc ((1 : ℝ) / 1000) * weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U
        ≤ ((1 : ℝ) / 1000) * (Real.exp lam * regionGibbsProject Rz β (patchQuadX L k β z f) U) := hm
      _ = Real.exp lam * (((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U) := by
            ring
  have hcombine :
      ∀ {A B E X Q : ℝ}, 0 ≤ s → 0 ≤ E → 0 ≤ X → 0 ≤ Q →
        A ≤ E * ((1 + s) * X + (s + s ^ 2) * ((1 : ℝ) / 1000) * Q) →
        B ≤ E * (((1 : ℝ) / 1000) * Q) →
        A + B ≤ E * (1 + s) ^ 2 * (X + ((1 : ℝ) / 1000) * Q) := by
    intro A B E X Q hs hE hX hQ hA hB
    have hc1 : 1 + s ≤ (1 + s) ^ 2 := by nlinarith [sq_nonneg s]
    have hc2 : 1 + s + s ^ 2 ≤ (1 + s) ^ 2 := by nlinarith
    have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 hX) hE
    have m2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) hQ)) hE
    linarith
  exact hcombine hs_nn (le_of_lt he_pos) hX1_nn hQX1_nn h1 h2

/-- **Additive-Loss-Free Sweep-Free 3D-Interface Multiplicative Enclosure for `(J)`**:
Combines `hasJointPatchShellCoercivity_iff_boundaryReduced` (non-perturbative 4D-to-3D elimination
of all `O(b⁴)` discarded bulk interior links) with commuting-block variational transfer to prove
`HasJointPatchShellCoercivity N L k β (sweepFreePatchShellFactor lam * θ_fin)` **solely** from
`HasWeightedBoundaryReducedJointPatchShellCoercivity N L k W θ_fin` whenever
`sweepFreePatchShellFactor lam * θ_fin ≤ 66 / 1000`! -/
theorem hasJointPatchShellCoercivity_of_sweepFreeBoundaryReducedEnclosure
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hscale : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    (hk : ∀ μ : Fin 4, 40 ≤ k μ)
    {β lam θ_fin : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ_fin)
    (hθ_cap : sweepFreePatchShellFactor lam * θ_fin ≤ (66 : ℝ) / 1000)
    {W : BlockGrid4D k → GaugeConfig N L → ℝ}
    (hW_cont : ∀ z, Continuous (W z))
    (hW_pos : ∀ z U', 0 < W z U')
    (hW_comm : ∀ (z i j : BlockGrid4D k),
      gridRangeDist (i - z) ≤ 4 → gridRangeDist (j - z) = 6 →
      ∀ g : GaugeConfig N L → ℝ, Continuous g → ∀ U',
        weightedRegionProject (W z) (overlapBlockLinks L k i)
          (weightedRegionProject (W z) (overlapBlockLinks L k j) g) U' =
        weightedRegionProject (W z) (overlapBlockLinks L k j)
          (weightedRegionProject (W z) (overlapBlockLinks L k i) g) U')
    (hsand : ∀ (z : BlockGrid4D k) (U : GaugeConfig N L),
      ∃ C_ext : ℝ, 0 < C_ext ∧
        ∀ v : RegionSub (patchShellLinks L k z) → SUN N,
          Real.exp (-lam / 2) * C_ext * W z (spliceRegionCfg (patchShellLinks L k z) U v) ≤
              boltzmannWeight β (spliceRegionCfg (patchShellLinks L k z) U v) ∧
            boltzmannWeight β (spliceRegionCfg (patchShellLinks L k z) U v) ≤
              Real.exp (lam / 2) * C_ext * W z (spliceRegionCfg (patchShellLinks L k z) U v))
    (hJW : HasWeightedBoundaryReducedJointPatchShellCoercivity N L k W θ_fin) :
    HasJointPatchShellCoercivity N L k β (sweepFreePatchShellFactor lam * θ_fin) := by
  rw [hasJointPatchShellCoercivity_iff_boundaryReduced hscale β hθ_cap]
  intro z f hf hfg hf_bdy U
  set Rz := patchShellLinks L k z
  set Wz := W z
  have hWz_cont : Continuous Wz := hW_cont z
  have hWz_pos : ∀ U', 0 < Wz U' := hW_pos z
  rcases hsand z U with ⟨C_ext, hC, hsand_U⟩
  let w₀ : RegionSub Rz → SUN N := fun e => U e.1
  have hw₀ : spliceRegionCfg Rz U w₀ = U := by
    funext e
    by_cases he : e ∈ Rz
    · exact spliceRegionCfg_apply_mem Rz U w₀ he
    · exact spliceRegionCfg_apply_not_mem Rz U w₀ he
  -- 1) Lower bound on `weightedPatchQuadY`
  have hY_lb :
      Real.exp (-lam) * regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        weightedRegionProject Wz Rz (weightedPatchQuadY L k Wz z f) U := by
    have hY_W_cont : Continuous (weightedPatchQuadY L k Wz z f) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const_mul_fn _
          (continuous_sq_fn (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf))
    have hY_W_nn : ∀ U', 0 ≤ weightedPatchQuadY L k Wz z f U' := fun _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
    have hrn_raw := splice_radonNikodym_bounds hWz_cont hWz_pos (Finset.Subset.refl Rz) β hC
      hsand_U w₀ hY_W_cont hY_W_nn
    have hrn : Real.exp (-lam) * regionGibbsProject Rz β (weightedPatchQuadY L k Wz z f) U ≤
        weightedRegionProject Wz Rz (weightedPatchQuadY L k Wz z f) U := by
      have h1 := hrn_raw.1
      rw [hw₀] at h1
      exact h1
    have hvar : regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        regionGibbsProject Rz β (weightedPatchQuadY L k Wz z f) U := by
      unfold patchQuadY weightedPatchQuadY
      rw [regionGibbsProject_finsetSum Rz β Finset.univ
            (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
            (fun i _ => continuous_const_mul_fn _
              (continuous_sq_fn (continuous_regionGibbsResidual _ β hf))) U,
        regionGibbsProject_finsetSum Rz β Finset.univ
          (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
            (weightedRegionResidual Wz (overlapBlockLinks L k i) f U') ^ 2)
          (fun i _ => continuous_const_mul_fn _
            (continuous_sq_fn (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf))) U]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
      by_cases hi4 : gridRangeDist (i - z) ≤ 4
      · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightY_nonneg _)
        have hsub_i : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
        have h1 := weightedRegionProject_sq_residual_le_of_compl
          (continuous_boltzmannWeight β) (boltzmannWeight_pos β) hsub_i hf
          (continuous_weightedRegionProject hWz_cont hWz_pos (overlapBlockLinks L k i) hf)
          (fun _ _ heq => weightedRegionProject_congr_compl Wz (overlapBlockLinks L k i) f heq) U
        have hL_eq :
            weightedRegionProject (boltzmannWeight β) Rz
              (fun U' => (weightedRegionResidual (boltzmannWeight β)
                (overlapBlockLinks L k i) f U') ^ 2) U =
            regionGibbsProject Rz β
              (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U := by
          rw [weightedRegionProject_boltzmannWeight_eq]
          congr 1; funext U'
          unfold weightedRegionResidual regionGibbsResidual
          rw [weightedRegionProject_boltzmannWeight_eq]
        have hR_eq :
            weightedRegionProject (boltzmannWeight β) Rz
              (fun U' => (f U' - weightedRegionProject Wz (overlapBlockLinks L k i) f U') ^ 2) U =
            regionGibbsProject Rz β
              (fun U' => (weightedRegionResidual Wz (overlapBlockLinks L k i) f U') ^ 2) U := by
          rw [weightedRegionProject_boltzmannWeight_eq]; rfl
        rwa [hL_eq, hR_eq] at h1
      · rw [rad6WeightY_eq_zero_of_ge_five (by omega), zero_mul, zero_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hvar (le_of_lt (Real.exp_pos _))) hrn
  -- 2) Upper bound on `weightedPatchShellMixedQuad` via commuting-pair double residual
  have hMix_ub :
      weightedRegionProject Wz Rz (weightedPatchShellMixedQuad L k Wz z f) U ≤
        Real.exp lam * regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    have hvar : weightedRegionProject Wz Rz (weightedPatchShellMixedQuad L k Wz z f) U ≤
        weightedRegionProject Wz Rz (patchShellMixedQuad L k β z f) U := by
      unfold weightedPatchShellMixedQuad patchShellMixedQuad
      rw [weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
            (fun i U' => ∑ j : BlockGrid4D k,
              (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (weightedRegionResidual Wz (overlapBlockLinks L k j)
                  (weightedRegionResidual Wz (overlapBlockLinks L k i) f) U') ^ 2)
            (fun i _ => continuous_finsetSum _ fun j _ =>
              continuous_const_mul_fn _ (continuous_sq_fn
                (continuous_weightedRegionResidual hWz_cont hWz_pos _
                  (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)))) U,
        weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
          (fun i U' => ∑ j : BlockGrid4D k,
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (regionGibbsResidual (overlapBlockLinks L k j) β
                (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2)
          (fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_const_mul_fn _ (continuous_sq_fn
              (continuous_regionGibbsResidual _ β
                (continuous_regionGibbsResidual _ β hf)))) U]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
            (fun j U' =>
              (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (weightedRegionResidual Wz (overlapBlockLinks L k j)
                  (weightedRegionResidual Wz (overlapBlockLinks L k i) f) U') ^ 2)
            (fun j _ => continuous_const_mul_fn _ (continuous_sq_fn
              (continuous_weightedRegionResidual hWz_cont hWz_pos _
                (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)))) U,
        weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
          (fun j U' =>
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (regionGibbsResidual (overlapBlockLinks L k j) β
                (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2)
          (fun j _ => continuous_const_mul_fn _ (continuous_sq_fn
            (continuous_regionGibbsResidual _ β
              (continuous_regionGibbsResidual _ β hf)))) U]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [weightedRegionProject_const_mul, weightedRegionProject_const_mul]
      by_cases hj6 : gridRangeDist (j - z) = 6
      · simp only [hj6, ↓reduceIte]
        by_cases hi4 : gridRangeDist (i - z) ≤ 4
        · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightY_nonneg _)
          have hsub_i : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
          have hsub_j : overlapBlockLinks L k j ⊆ Rz := subset_patchShellLinks (by omega)
          have hdouble := weightedRegionProject_sq_doubleResidual_le_of_comm
            hWz_cont hWz_pos hsub_i hsub_j (hW_comm z i j hi4 hj6) hf
            (continuous_regionGibbsProject (overlapBlockLinks L k i) β hf)
            (continuous_regionGibbsProject (overlapBlockLinks L k j) β
              (continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf))
            (fun _ _ heq => regionGibbsProject_congr_compl _ β f heq)
            (fun _ _ heq => regionGibbsProject_congr_compl _ β _ heq) U
          have heq_res :
              (fun U' =>
                (f U' - regionGibbsProject (overlapBlockLinks L k i) β f U' -
                  regionGibbsProject (overlapBlockLinks L k j) β
                    (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2) =
              fun U' =>
                (regionGibbsResidual (overlapBlockLinks L k j) β
                  (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2 := by
            funext U'; unfold regionGibbsResidual; ring
          rwa [heq_res] at hdouble
        · rw [rad6WeightY_eq_zero_of_ge_five (by omega), zero_mul, zero_mul]
      · simp only [hj6, ↓reduceIte]; rw [zero_mul, zero_mul]
    have hrn_raw := splice_radonNikodym_bounds hWz_cont hWz_pos (Finset.Subset.refl Rz) β hC
      hsand_U w₀ (continuous_patchShellMixedQuad L k β z hf)
      (fun U' => patchShellMixedQuad_nonneg L k β z f U')
    have hrn : weightedRegionProject Wz Rz (patchShellMixedQuad L k β z f) U ≤
        Real.exp lam * regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
      have h2 := hrn_raw.2
      rw [hw₀] at h2
      exact h2
    exact le_trans hvar hrn
  -- 3) Active `X` bound + combine via `sweepFree_combine_real`
  have hX_ub := active_weighted_X_ub_of_splice hk hWz_cont hWz_pos β hlam z hC hsand_U hf
  have hJW_z := hJW z f hf hfg hf_bdy U
  have hc_wop : Continuous (weightedPatchOpX L k Wz z f) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const_mul_fn _ (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)
  have hc_wqx : Continuous (weightedPatchQuadX L k Wz z f) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const_mul_fn _
        (continuous_sq_fn (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf))
  have hc_wmix : Continuous (weightedPatchShellMixedQuad L k Wz z f) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ =>
        continuous_const_mul_fn _ (continuous_sq_fn
          (continuous_weightedRegionResidual hWz_cont hWz_pos _
            (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)))
  have hJW_split :
      weightedRegionProject Wz Rz
        (fun U'' =>
          (weightedPatchOpX L k Wz z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * weightedPatchQuadX L k Wz z f U'' +
            ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k Wz z f U'') U =
      weightedRegionProject Wz Rz (fun U'' => (weightedPatchOpX L k Wz z f U'') ^ 2) U +
        ((1 : ℝ) / 1000) * weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U +
        ((5922871 : ℝ) / 8682000) *
          weightedRegionProject Wz Rz (weightedPatchShellMixedQuad L k Wz z f) U := by
    rw [weightedRegionProject_add hWz_cont Rz
          (f := fun U'' => (weightedPatchOpX L k Wz z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * weightedPatchQuadX L k Wz z f U'')
          (g := fun U'' =>
            ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k Wz z f U'')
          (continuous_add_fn (continuous_sq_fn hc_wop) (continuous_const_mul_fn _ hc_wqx))
          (continuous_const_mul_fn _ hc_wmix) U,
      weightedRegionProject_add hWz_cont Rz
        (f := fun U'' => (weightedPatchOpX L k Wz z f U'') ^ 2)
        (g := fun U'' => ((1 : ℝ) / 1000) * weightedPatchQuadX L k Wz z f U'')
        (continuous_sq_fn hc_wop) (continuous_const_mul_fn _ hc_wqx) U,
      weightedRegionProject_const_mul, weightedRegionProject_const_mul]
  have hJβ_split :
      regionGibbsProject Rz β
        (fun U'' =>
          (patchOpX L k β z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U'' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U'') U =
      regionGibbsProject Rz β (fun U'' => (patchOpX L k β z f U'') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U +
        ((5922871 : ℝ) / 8682000) *
          regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    rw [regionGibbsProject_add Rz β
          (f := fun U'' => (patchOpX L k β z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U'')
          (g := fun U'' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U'')
          (continuous_add_fn (continuous_sq_fn (continuous_patchOpX L k β z hf))
            (continuous_const_mul_fn _ (continuous_patchQuadX L k β z hf)))
          (continuous_const_mul_fn _ (continuous_patchShellMixedQuad L k β z hf)) U,
      regionGibbsProject_add Rz β
        (f := fun U'' => (patchOpX L k β z f U'') ^ 2)
        (g := fun U'' => ((1 : ℝ) / 1000) * patchQuadX L k β z f U'')
        (continuous_sq_fn (continuous_patchOpX L k β z hf))
        (continuous_const_mul_fn _ (continuous_patchQuadX L k β z hf)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul]
  rw [hJW_split] at hJW_z
  rw [hJβ_split]
  have hMix_nn : 0 ≤ regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U :=
    regionGibbsProject_nonneg Rz β U fun _ => patchShellMixedQuad_nonneg L k β z f _
  exact sweepFree_combine_real hlam hθ hMix_nn hY_lb hJW_z hX_ub hMix_ub

theorem sweepFreePatchShellFactor_le_one {lam : ℝ} (hlam : 0 ≤ lam) :
    sweepFreePatchShellFactor lam ≤ 1 := by
  unfold sweepFreePatchShellFactor
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp lam := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hlam
  have hs_nn : 0 ≤ Real.sqrt 579100 * (Real.exp lam - 1) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hden_ge1 : 1 ≤ (1 + Real.sqrt 579100 * (Real.exp lam - 1)) ^ 2 := by nlinarith
  have hden_pos : 0 < (1 + Real.sqrt 579100 * (Real.exp lam - 1)) ^ 2 := by positivity
  rw [div_le_one hden_pos]
  have hnum_le1 : Real.exp (-2 * lam) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **Additive-Loss-Free Canonical Finite-Anchor 3D-Interface Reduction for Continuous 4D `SU(N)`
`(J)`**:
On every canonical 4D torus `L` (`24 ≤ b`, `40 * b ≤ L ν`) at coupling `0 ≤ β` with Taylor degree
`4 * e * β ≤ m + 1` and mesh `h > 0`, if `HasWeightedBoundaryReducedJointPatchShellCoercivity`
holds on `posTaylorAnchorInterfaceWeight` (`canonicalFiniteSUNAnchorNet N h`) at **any** threshold
`0 ≤ θ_fin ≤ 66 / 1000`, then **exact continuous 4D `SU(N)` `HasJointPatchShellCoercivity` holds at
`sweepFreePatchShellFactor (2 * κ) * θ_fin`** (with **zero additive loss**!), where
`κ = 24 * β * N * (255982518000 * b ^ 3) * h + (280900224 * b ^ 4) * (1 / 2)^m`. -/
theorem hasJointPatchShellCoercivity_of_sweepFreeCanonicalAnchorInterface
    {N : ℕ} (hN : 1 ≤ N) {b : ℕ} (hb : 24 ≤ b)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ ν : Fin 4, 40 * b ≤ L ν)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hdeg : 4 * Real.exp 1 * β ≤ (m : ℝ) + 1)
    {h θ_fin : ℝ} (hh : 0 < h) (hθ_nn : 0 ≤ θ_fin) (hθ_le : θ_fin ≤ (66 : ℝ) / 1000)
    (hJW : HasWeightedBoundaryReducedJointPatchShellCoercivity N L (canonicalBlockGridCount b L)
      (fun z => posTaylorAnchorInterfaceWeight
        (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
        (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
        (canonicalFiniteSUNAnchorNet N h) h β m) θ_fin) :
    let κ : ℝ := 24 * β * (N : ℝ) * (255982518000 * (b : ℝ) ^ 3) * h +
      (280900224 * (b : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ m)
    HasJointPatchShellCoercivity N L (canonicalBlockGridCount b L) β
      (sweepFreePatchShellFactor (2 * κ) * θ_fin) := by
  intro κ
  rcases canonicalBlockGridCount_properties hb hL with ⟨hk40, _hdvd, h20, hup⟩
  have hk12 : ∀ μ : Fin 4, 12 < canonicalBlockGridCount b L μ :=
    fun μ => lt_of_lt_of_le (by norm_num) (hk40 μ)
  have hκ_nn : 0 ≤ κ := by positivity
  have hlam_nn : 0 ≤ 2 * κ := by positivity
  have hcap : sweepFreePatchShellFactor (2 * κ) * θ_fin ≤ (66 : ℝ) / 1000 := by
    calc sweepFreePatchShellFactor (2 * κ) * θ_fin
        ≤ 1 * θ_fin := mul_le_mul_of_nonneg_right (sweepFreePatchShellFactor_le_one hlam_nn) hθ_nn
      _ = θ_fin := one_mul _
      _ ≤ (66 : ℝ) / 1000 := hθ_le
  have hcover := canonicalFiniteSUNAnchorNet_covers N hh
  have hW_comm : ∀ (z i j : BlockGrid4D (canonicalBlockGridCount b L)),
      gridRangeDist (i - z) ≤ 4 → gridRangeDist (j - z) = 6 →
      ∀ g : GaugeConfig N L → ℝ, Continuous g → ∀ U',
        weightedRegionProject
          (posTaylorAnchorInterfaceWeight
            (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
            (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
            (canonicalFiniteSUNAnchorNet N h) h β m)
          (overlapBlockLinks L (canonicalBlockGridCount b L) i)
          (weightedRegionProject
            (posTaylorAnchorInterfaceWeight
              (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
              (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
              (canonicalFiniteSUNAnchorNet N h) h β m)
            (overlapBlockLinks L (canonicalBlockGridCount b L) j) g) U' =
        weightedRegionProject
          (posTaylorAnchorInterfaceWeight
            (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
            (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
            (canonicalFiniteSUNAnchorNet N h) h β m)
          (overlapBlockLinks L (canonicalBlockGridCount b L) j)
          (weightedRegionProject
            (posTaylorAnchorInterfaceWeight
              (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
              (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
              (canonicalFiniteSUNAnchorNet N h) h β m)
            (overlapBlockLinks L (canonicalBlockGridCount b L) i) g) U' := by
    intro z i j hi4 hj6 g hg U'
    have htri : gridRangeDist (j - z) ≤ gridRangeDist (j - i) + gridRangeDist (i - z) := by
      have hsum : j - z = (j - i) + (i - z) := by abel
      rw [hsum]
      exact gridRangeDist_add_le (j - i) (i - z)
    have hneg : gridRangeDist (j - i) = gridRangeDist (i - j) := by
      have h : j - i = -(i - j) := by abel
      rw [h, gridRangeDist_neg]
    have hdist2 : 2 ≤ gridRangeDist (i - j) := by omega
    exact weightedRegionProject_posTaylorAnchorInterfaceWeight_comm
      hN h20 _ _ hh hcover hβ m hdist2 hg U'
  have hwiden : ∀ {κ₁ κ₂ C w bw : ℝ}, κ₁ ≤ κ₂ → 0 ≤ C → 0 ≤ w →
      Real.exp (-κ₁) * C * w ≤ bw → bw ≤ Real.exp κ₁ * C * w →
      Real.exp (-(2 * κ₂) / 2) * C * w ≤ bw ∧ bw ≤ Real.exp ((2 * κ₂) / 2) * C * w := by
    intro κ₁ κ₂ C w bw hle hC_nn hw_nn hlo hhi
    have hCw : 0 ≤ C * w := mul_nonneg hC_nn hw_nn
    have hm_neg : -(2 * κ₂) / 2 = -κ₂ := by ring
    have hm_pos : (2 * κ₂) / 2 = κ₂ := by ring
    rw [hm_neg, hm_pos]
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hle)) hCw
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hCw
  have hsand_all : ∀ (z : BlockGrid4D (canonicalBlockGridCount b L)) (U : GaugeConfig N L),
      ∃ C_ext : ℝ, 0 < C_ext ∧
        ∀ v : RegionSub (patchShellLinks L (canonicalBlockGridCount b L) z) → SUN N,
          Real.exp (-(2 * κ) / 2) * C_ext *
              posTaylorAnchorInterfaceWeight
                (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
                (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
                (canonicalFiniteSUNAnchorNet N h) h β m
                (spliceRegionCfg (patchShellLinks L (canonicalBlockGridCount b L) z) U v) ≤
            boltzmannWeight β
              (spliceRegionCfg (patchShellLinks L (canonicalBlockGridCount b L) z) U v) ∧
          boltzmannWeight β
              (spliceRegionCfg (patchShellLinks L (canonicalBlockGridCount b L) z) U v) ≤
            Real.exp ((2 * κ) / 2) * C_ext *
              posTaylorAnchorInterfaceWeight
                (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
                (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
                (canonicalFiniteSUNAnchorNet N h) h β m
                (spliceRegionCfg (patchShellLinks L (canonicalBlockGridCount b L) z) U v) := by
    intro z U
    rcases boltzmannWeight_posTaylorAnchorInterfaceWeight_splice_sandwich hN
        (patchShellLinks L (canonicalBlockGridCount b L) z)
        (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z) hh hcover hβ hdeg U with
      ⟨C_ext, hC, hs⟩
    refine ⟨C_ext, hC, fun v => ?_⟩
    have hret_le : ((patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z).card : ℝ) ≤
        255982518000 * (b : ℝ) ^ 3 := by
      exact_mod_cast card_patchRetainedBoundaryLinks_canonical_le_cubic hb hL z
    have hinc_le : ((regionIncidentPlaquettes
          (patchShellLinks L (canonicalBlockGridCount b L) z)).card : ℝ) ≤
        280900224 * (b : ℝ) ^ 4 := by
      exact_mod_cast card_regionIncidentPlaquettes_patchShellLinks_le (by omega) hk12 hup z
    have hm1 : 24 * β * (N : ℝ) *
          ((patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z).card : ℝ) * h ≤
        24 * β * (N : ℝ) * (255982518000 * (b : ℝ) ^ 3) * h :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hret_le (by positivity)) (le_of_lt hh)
    have hm2 : ((regionIncidentPlaquettes
          (patchShellLinks L (canonicalBlockGridCount b L) z)).card : ℝ) * ((1 / 2 : ℝ) ^ m) ≤
        (280900224 * (b : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_right hinc_le (by positivity)
    rcases hs v with ⟨hlo, hhi⟩
    exact hwiden (add_le_add hm1 hm2) (le_of_lt hC)
      (le_of_lt (posTaylorAnchorInterfaceWeight_pos hN _ _ hh hcover hβ m _)) hlo hhi
  exact hasJointPatchShellCoercivity_of_sweepFreeBoundaryReducedEnclosure
    h20 hk40 hlam_nn hθ_nn hcap
    (fun _ => continuous_posTaylorAnchorInterfaceWeight _ _ hh hcover β m)
    (fun _ V => posTaylorAnchorInterfaceWeight_pos hN _ _ hh hcover hβ m V)
    hW_comm hsand_all hJW

/-- Monotonicity of `sweepFreePatchShellFactor lam` on `0 ≤ lam₁ ≤ lam₂`. -/
theorem sweepFreePatchShellFactor_anti {lam₁ lam₂ : ℝ}
    (h1 : 0 ≤ lam₁) (hle : lam₁ ≤ lam₂) :
    sweepFreePatchShellFactor lam₂ ≤ sweepFreePatchShellFactor lam₁ := by
  unfold sweepFreePatchShellFactor
  have he1 : (1 : ℝ) ≤ Real.exp lam₁ := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h1
  have hexp_le : Real.exp lam₁ ≤ Real.exp lam₂ := Real.exp_le_exp.mpr hle
  have hd1_pos : 0 < 1 + Real.sqrt 579100 * (Real.exp lam₁ - 1) := by
    have : 0 ≤ Real.sqrt 579100 * (Real.exp lam₁ - 1) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    linarith
  have hd_le : 1 + Real.sqrt 579100 * (Real.exp lam₁ - 1) ≤
      1 + Real.sqrt 579100 * (Real.exp lam₂ - 1) := by
    have hm := mul_le_mul_of_nonneg_left (by linarith : Real.exp lam₁ - 1 ≤ Real.exp lam₂ - 1)
      (Real.sqrt_nonneg 579100)
    linarith
  have hsq_le : (1 + Real.sqrt 579100 * (Real.exp lam₁ - 1)) ^ 2 ≤
      (1 + Real.sqrt 579100 * (Real.exp lam₂ - 1)) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hd1_pos) hd_le 2
  have hnum_le : Real.exp (-2 * lam₂) ≤ Real.exp (-2 * lam₁) :=
    Real.exp_le_exp.mpr (by linarith)
  exact div_le_div₀ (le_of_lt (Real.exp_pos _)) hnum_le
    (sq_pos_of_pos hd1_pos) hsq_le

/-- **`10⁻⁶`-Tolerance Certification on the `O(b³)` Finite-Anchor 3D Interface at `θ_fin = 57 / 1000`
Itself**:
Even at the exact target threshold `θ_fin = 57 / 1000` (zero excess margin over `0.057`!), whenever
`2 * κ ≤ 1 / 1000000`, `HasWeightedBoundaryReducedJointPatchShellCoercivity` on the `O(b³)`
finite-anchor 3D-interface model yields `HasJointPatchShellCoercivity` on continuous 4D `SU(N)`
Wilson measure at `θ_out := sweepFreePatchShellFactor (1 / 1000000) * (57 / 1000)`, where
`0 < jointPatchShellGap θ_out` (`jointPatchShellGap_sweepFree_oneMicro_pos`)! -/
theorem hasJointPatchShellCoercivity_of_sweepFreeCanonicalAnchorInterface_oneMicro
    {N : ℕ} (hN : 1 ≤ N) {b : ℕ} (hb : 24 ≤ b)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ ν : Fin 4, 40 * b ≤ L ν)
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hdeg : 4 * Real.exp 1 * β ≤ (m : ℝ) + 1)
    {h : ℝ} (hh : 0 < h)
    (hκ_micro :
      2 * (24 * β * (N : ℝ) * (255982518000 * (b : ℝ) ^ 3) * h +
        (280900224 * (b : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ m)) ≤ (1 : ℝ) / 1000000)
    (hJW : HasWeightedBoundaryReducedJointPatchShellCoercivity N L (canonicalBlockGridCount b L)
      (fun z => posTaylorAnchorInterfaceWeight
        (regionIncidentPlaquettes (patchShellLinks L (canonicalBlockGridCount b L) z))
        (patchRetainedBoundaryLinks L (canonicalBlockGridCount b L) z)
        (canonicalFiniteSUNAnchorNet N h) h β m) ((57 : ℝ) / 1000)) :
    HasJointPatchShellCoercivity N L (canonicalBlockGridCount b L) β
      (sweepFreePatchShellFactor (1 / 1000000) * ((57 : ℝ) / 1000)) ∧
      0 < jointPatchShellGap (sweepFreePatchShellFactor (1 / 1000000) * ((57 : ℝ) / 1000)) := by
  set κ : ℝ := 24 * β * (N : ℝ) * (255982518000 * (b : ℝ) ^ 3) * h +
    (280900224 * (b : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ m)
  have h2κ_nn : 0 ≤ 2 * κ := by positivity
  have hJ_κ := hasJointPatchShellCoercivity_of_sweepFreeCanonicalAnchorInterface
    hN hb hL hβ hdeg hh (by norm_num) (by norm_num) hJW
  have hanti := sweepFreePatchShellFactor_anti h2κ_nn hκ_micro
  have hθ_le : sweepFreePatchShellFactor (1 / 1000000) * ((57 : ℝ) / 1000) ≤
      sweepFreePatchShellFactor (2 * κ) * ((57 : ℝ) / 1000) :=
    mul_le_mul_of_nonneg_right hanti (by norm_num)
  exact ⟨hJ_κ.mono_theta hθ_le, jointPatchShellGap_sweepFree_oneMicro_pos⟩

/-- **Unified End-to-End Continuum 4D `SU(N)` Osterwalder–Schrader Mass-Gap Master Bridge from
Additive-Loss-Free `O(b³)` Finite-Anchor 3D-Interface `(J)` Certificates and Rescaled Two-Box
Coupled `(U)` Stability (`163334Z` §§2–3, `164553Z`, `170946Z`, `172419Z`)**:
Combines:
- `(J)` via `hasJointPatchShellCoercivity_of_sweepFreeCanonicalAnchorInterface` at `θ_fin = 5712 / 100000`
  and `2 * κ_k ≤ 1 / 1000000` (yielding `sweepFreePatchShellFactor (2 * κ_k) * (5712 / 100000) ≥ (998 / 1000) * (5712 / 100000) > 57 / 1000`,
  with `O(b_k³)` retained 3D interface links and zero `∃ π` assumption!), and
- `(U)` via `osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling` at smoothing
  width `ε_k(α₀) = ε₀ / σ_k > 0` (`σ_k > 0` absorbing short-distance `β_k m_k^4` scaling and `μ_k`
  absorbing vacuum shifts, requiring only `L¹` coupling error
  `(3 / ε₀) * (δ_{k,-} + δ_{k,+} + 2 δ_{k,0}) ≤ C_{ε₀}(bench) - c_uv`!). -/
theorem exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_rescaledCoupling
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk c_uv ε₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk) (hc_pos : 0 < c_uv) (hε₀ : 0 < ε₀)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (m_tay : ℕ → ℕ) (h_mesh_ret : ℕ → ℝ)
    (hfinite_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      let b_k : ℕ := Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2
      0 ≤ βseq k ∧
      4 * Real.exp 1 * βseq k ≤ (m_tay k : ℝ) + 1 ∧
      0 < h_mesh_ret k ∧
      2 * (24 * βseq k * (N : ℝ) * (255982518000 * (b_k : ℝ) ^ 3) * h_mesh_ret k +
        (280900224 * (b_k : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ (m_tay k))) ≤ (1 : ℝ) / 1000000 ∧
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        let kgrid := canonicalBlockGridCount b_k L'
        HasWeightedBoundaryReducedJointPatchShellCoercivity N L' kgrid
          (fun z => posTaylorAnchorInterfaceWeight
            (regionIncidentPlaquettes (patchShellLinks L' kgrid z))
            (patchRetainedBoundaryLinks L' kgrid z)
            (canonicalFiniteSUNAnchorNet N (h_mesh_ret k))
            (h_mesh_ret k) (βseq k) (m_tay k)) ((5712 : ℝ) / 100000))
    (B_int_seq : ∀ k, ι → Finset (Link4D (Lseq k)))
    (B_plaq_seq : ∀ k, ι → Finset (Plaquette4D (Lseq k)))
    (hB_plaq : ∀ k α, ∀ p ∈ B_plaq_seq k α, ∀ e ∈ boundaryFinset p,
      IsClosedPosHalfLink (2 * mseq k) e)
    (dtseq : ℕ → ι → ℝ)
    (Sseq : ℕ → ι → ℕ)
    (p₀_seq : ∀ k, ι → Plaquette4D (Lseq k))
    (hp₀ : ∀ k α, ∀ e ∈ boundaryFinset (p₀_seq k α),
      IsClosedPosHalfLink (2 * mseq k) e)
    (σseq : ℕ → ℝ) (hσ_pos : ∀ k, 0 < σseq k)
    (μseq : ℕ → ℝ)
    (ε_other : ℕ → ι → ℝ) (hε_other_pos : ∀ k α, 0 < ε_other k α)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (π_lat_seq : ∀ k, Ω → GaugeConfig N (Lseq k))
    (X_minus_seq X_plus_seq X_marg_seq : ℕ → Ω → ℝ)
    (hU_coupled : ∀ᶠ k in atTop,
      AEMeasurable (π_lat_seq k) P ∧
      (∀ g : GaugeConfig N (Lseq k) → ℝ, Continuous g →
        (∫ ω : Ω, g (π_lat_seq k ω) ∂P) = wilsonExpectation N (Lseq k) (βseq k) g) ∧
      Integrable (X_minus_seq k) P ∧
      Integrable (X_plus_seq k) P ∧
      Integrable (X_marg_seq k) P ∧
      let Y_k := openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)
      c_uv + (3 / ε₀) *
          ((∫ ω, |(σseq k * Y_k (siteReflectConfig (π_lat_seq k ω)) + μseq k) -
              X_minus_seq k ω| ∂P) +
            (∫ ω, |(σseq k *
                Y_k (timeShiftConfig (mseq k : ZMod (Lseq k 0)) (π_lat_seq k ω)) + μseq k) -
              X_plus_seq k ω| ∂P) +
            2 * (∫ ω, |(σseq k * Y_k (π_lat_seq k ω) + μseq k) -
              X_marg_seq k ω| ∂P)) ≤
        twoBoxSmoothedRankFunctional P ε₀ (X_minus_seq k) (X_plus_seq k) (X_marg_seq k)) :
    let q_J : ℝ := jointPatchShellTargetContraction
    let εseq : ℕ → ι → ℝ := fun k α => by
      classical
      exact if α = α₀ then ε₀ / σseq k else ε_other k α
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
  classical
  let εseq : ℕ → ι → ℝ := fun k α => if α = α₀ then ε₀ / σseq k else ε_other k α
  have hε_pos : ∀ k α, 0 < εseq k α := by
    intro k α
    dsimp only [εseq]
    split_ifs
    · exact div_pos hε₀ (hσ_pos k)
    · exact hε_other_pos k α
  -- 1) Deduce `hfinite_J` → macroscopic `HasJointPatchShellCoercivity` at `θ = 57 / 1000`
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
  let bseq : ℕ → ℕ := fun k => ℓseq k / 2
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN hΛ hd βseq hβ_top with ⟨_, hℓ_phys⟩
  have hb24_ev : ∀ᶠ k in atTop, 48 ≤ ℓseq k := by
    filter_upwards [ha0.eventually (gt_mem_nhds (div_pos hd (by norm_num : (0 : ℝ) < 48))),
      hβ_top.eventually_gt_atTop 0] with k hka hβk
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have h48_lt : (48 : ℝ) < d_blk / twoLoopLatticeSpacing N Λ_L (βseq k) := by
      rw [lt_div_iff₀ ha_pos]
      have hmul := mul_lt_mul_of_pos_left hka (by norm_num : (0 : ℝ) < 48)
      have hcancel : (48 : ℝ) * (d_blk / 48) = d_blk := by ring
      linarith
    have hceil : (48 : ℝ) < (ℓseq k : ℝ) := lt_of_lt_of_le h48_lt (Nat.le_ceil _)
    exact le_of_lt (Nat.cast_lt.mp hceil)
  have hmacro_J : ∃ D_phys' D_time' : ℝ, 0 < D_phys' ∧ 0 < D_time' ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time' ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys' ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasJointPatchShellCoercivity N L'
          (canonicalBlockGridCount (bseq k) L') (βseq k) ((57 : ℝ) / 1000) := by
    rcases hfinite_J with ⟨D_phys, D_time, hDp_pos, hDt_pos, hfin_ev⟩
    refine ⟨max D_phys (40 * d_blk), max D_time (20 * d_blk),
      lt_of_lt_of_le hDp_pos (le_max_left _ _),
      lt_of_lt_of_le hDt_pos (le_max_left _ _), ?_⟩
    filter_upwards [hfin_ev, hb24_ev,
      hℓ_phys.eventually (gt_mem_nhds (by linarith : d_blk < 2 * d_blk)),
      hβ_top.eventually_gt_atTop 0] with k hfin hℓ48 hℓ_ub hβk
    intro L' _ M' heven' hDt' hDp'
    rcases hfin with ⟨hβ_nn, hdeg, hh_pos, hκ_micro, hL'_wit⟩
    have hJW := hL'_wit L' M' heven'
      (le_trans (le_max_left _ _) hDt')
      (fun i => le_trans (le_max_left _ _) (hDp' i))
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hb24 : 24 ≤ bseq k := by dsimp only [bseq]; omega
    have h40b_phys :
        ((40 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ 40 * d_blk := by
      have h2b_le : 2 * bseq k ≤ ℓseq k := Nat.mul_div_le (ℓseq k) 2
      have hnat_le : (40 * bseq k : ℕ) ≤ 20 * ℓseq k := by omega
      have hcast_le : ((40 * bseq k : ℕ) : ℝ) ≤ 20 * (ℓseq k : ℝ) := by exact_mod_cast hnat_le
      have hmul_le := mul_le_mul_of_nonneg_right hcast_le (le_of_lt ha_pos)
      linarith
    have hL'_40b : ∀ ν : Fin 4, 40 * bseq k ≤ L' ν := by
      intro ν
      refine Fin.cases ?_ ?_ ν
      · have h20 : 20 * d_blk ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
          le_trans (le_max_right _ _) hDt'
        have hL0 : (L' 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
            2 * ((M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
          rw [heven']; push_cast; ring
        have hle : ((40 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
            (L' 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by linarith
        exact_mod_cast le_of_mul_le_mul_right hle ha_pos
      · intro i
        have h40 : 40 * d_blk ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
          le_trans (le_max_right _ _) (hDp' i)
        have hle : ((40 * bseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
            (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by linarith
        exact_mod_cast le_of_mul_le_mul_right hle ha_pos
    have hJ_5712 := hasJointPatchShellCoercivity_of_sweepFreeCanonicalAnchorInterface
      hN hb24 hL'_40b hβ_nn hdeg hh_pos (by norm_num) (by norm_num) hJW
    set κ_k : ℝ := 24 * βseq k * (N : ℝ) * (255982518000 * (bseq k : ℝ) ^ 3) * h_mesh_ret k +
      (280900224 * (bseq k : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ (m_tay k))
    have hanti := sweepFreePatchShellFactor_anti (by positivity : 0 ≤ 2 * κ_k) hκ_micro
    have hgt := sweepFreePatchShellFactor_oneMicro_gt
    have h57_le : ((57 : ℝ) / 1000) ≤ sweepFreePatchShellFactor (2 * κ_k) * ((5712 : ℝ) / 100000) := by
      have h1 : ((998 : ℝ) / 1000) * ((5712 : ℝ) / 100000) ≤
          sweepFreePatchShellFactor (2 * κ_k) * ((5712 : ℝ) / 100000) :=
        mul_le_mul_of_nonneg_right (le_trans (le_of_lt hgt) hanti) (by norm_num)
      linarith
    exact hJ_5712.mono_theta h57_le
  -- 2) Deduce `hU_coupled` → `c_uv ≤ osCorrelator ... (mseq k)`
  have hU_witness : ∀ᶠ k in atTop,
      c_uv ≤ osCorrelator N (Lseq k) (βseq k)
        (smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α₀)
          (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
            (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)))
        (mseq k) := by
    filter_upwards [hU_coupled] with k hU
    rcases hU with ⟨hπ_meas, hπ_law, hXm, hXp, hX0, hmargin⟩
    have hε_eq : εseq k α₀ = ε₀ / σseq k := by dsimp only [εseq]; simp
    rw [hε_eq]
    have hY_cont : Continuous
        (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
          (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)) :=
      (isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect hN
        (B_int_seq k α₀) (B_plaq_seq k α₀) (hB_plaq k α₀)
        (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀) (hp₀ k α₀)).continuous
    have hge := osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling
      (βseq k) hε₀ (hσ_pos k) (μseq k) hY_cont (mseq k) hπ_meas hπ_law hXm hXp hX0
    linarith
  exact exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank
    hN hΛ hδ hd hc_pos α₀ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh hmacro_J
    B_int_seq B_plaq_seq hB_plaq dtseq Sseq p₀_seq hp₀ εseq hε_pos hU_witness

end TruthMines.YangMills4DMassGap
