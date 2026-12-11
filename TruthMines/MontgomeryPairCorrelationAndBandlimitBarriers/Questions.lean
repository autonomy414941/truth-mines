import TruthMines.Frontier
import TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers.GueKernelAndIntervalEquivalence
import TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers.ParabolicQuinticSimpleZeroKernel
import TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers.FejerSamplingAndBandlimitBarriers
import TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers.GoldstonMontgomeryPrimeVariance

/-!
# Named Questions and Frontier for Montgomery's Pair Correlation Conjecture

This module registers the open analytic number theory conjectures around Montgomery's pair
correlation of critical-line zeros of `riemannZeta` alongside our three settled pure-kernel
equivalence, sharpening, and bandlimit-barrier theorems under `#frontier`:

1. `MontgomeryPositiveIntervalConjecture`
2. `MontgomeryGeneralIntervalConjecture`
3. `RiemannZetaSimpleZerosConjecture`
4. `MontgomeryIntervalThreeRegimeEquivalenceTheorem` (settled)
5. `ParabolicQuinticSimpleZeroAndBandlimitBarrierTheorem` (settled)
6. `GoldstonMontgomeryPrimeVarianceAndBandlimitBarrierTheorem` (settled)
-/

set_option autoImplicit false

namespace TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers

/-! ## Open landmark conjectures -/

/-- **Montgomery's Pair Correlation Conjecture (Positive Interval Form)**:
For every `0 < α < β`, the normalized pair correlation sum of critical-line zeros `1 / 2 + i γ`
of `riemannZeta` converges to `∫_α^β (1 - sinc(π u)²) du` as `T → ∞`. -/
@[open_question, search_keys "MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture" "Montgomery's pair correlation conjecture" "RiemannHypothesis" "GUE pair correlation zeta zeros"]
def MontgomeryPositiveIntervalConjecture : Prop :=
  ∀ α β : ℝ, 0 < α → α < β →
    Filter.Tendsto
      (fun T : ℝ => (zetaPairCorrelationCount T α β : ℝ) / riemannVonMangoldtScale T)
      Filter.atTop (nhds (∫ u in α..β, guePairKernel u))

/-- **Montgomery's Pair Correlation Conjecture (General Interval Form)**:
For every `α ≤ β`, the normalized pair correlation sum including diagonal multiplicities
converges to `∫_α^β (1 - sinc(π u)²) du + 1_{0 ∈ [α, β]}`. -/
@[open_question, search_keys "MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.variants.general_interval" "general interval pair correlation" "simple zeros zeta" "RiemannHypothesis"]
def MontgomeryGeneralIntervalConjecture : Prop :=
  ∀ α β : ℝ, α ≤ β →
    Filter.Tendsto
      (fun T : ℝ => (zetaPairCorrelationCount T α β : ℝ) / riemannVonMangoldtScale T)
      Filter.atTop (nhds (gueGeneralIntervalTarget α β))

/-- **Asymptotic Simplicity of Critical-Line Zeros of `riemannZeta`**:
`100%` of critical-line zeros of `riemannZeta` (counted with multiplicity) are simple as
`T → ∞`. -/
@[open_question, search_keys "MontgomeryPairCorrelationConjecture" "simple zeros of Riemann zeta" "analyticOrderNatAt" "RiemannHypothesis"]
def RiemannZetaSimpleZerosConjecture : Prop :=
  Filter.Tendsto
    (fun T : ℝ => (zetaSimpleCriticalZeroCount T : ℝ) / (zetaCriticalZeroCount T : ℝ))
    Filter.atTop (nhds 1)

/-! ## Settled equivalence, sharpening, and bandlimit-barrier theorems -/

/-- **Non-Weakening Three-Regime Equivalence and Separation Barriers for General-Interval GUE**:
1. For every normalized pair-count family `R` (`IsNormalizedPairCountFamily R`), general-interval
   GUE pair correlation holds **if and only if** positive-interval GUE holds, diagonal
   multiplicities satisfy essential simplicity (`R T 0 0 → 1`), and microscopic off-diagonal mass
   vanishes in `(0, δ]` as `δ → 0⁺`.
2. Positive-interval GUE is strictly separated from general-interval GUE by both a uniform
   double-multiplicity model (`R T 0 0 = 2 ≠ 1`) and a microscopic doublet model (`R T 0 0 = 1`
   with mass `+1 / 2` escaping at `± 1 / T`).
3. Positive-interval GUE implies arbitrarily many distinct critical-line zero pairs at arbitrarily
   small normalized gap `≤ 2 π ε / log T` (`μ⁻ = 0`). -/
@[open_question, search_keys "MontgomeryPairCorrelationConjecture" "Montgomery pair correlation general interval equivalence" "simple zeros pair correlation"]
def MontgomeryIntervalThreeRegimeEquivalenceTheorem : Prop :=
  (∀ R : ℝ → ℝ → ℝ → ℝ, IsNormalizedPairCountFamily R →
    ((∀ α β : ℝ, α ≤ β →
        Filter.Tendsto (fun T => R T α β) Filter.atTop (nhds (gueGeneralIntervalTarget α β))) ↔
      ((∀ α β : ℝ, 0 < α → α < β →
          Filter.Tendsto (fun T => R T α β) Filter.atTop (nhds (∫ u in α..β, guePairKernel u))) ∧
        Filter.Tendsto (fun T => R T 0 0) Filter.atTop (nhds 1) ∧
        (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
          ∀ᶠ T : ℝ in Filter.atTop, R T 0 δ - R T 0 0 < η)))) ∧
  (∃ R : ℝ → ℝ → ℝ → ℝ, IsNormalizedPairCountFamily R ∧
    (∀ α β : ℝ, 0 < α → α < β →
      Filter.Tendsto (fun T => R T α β) Filter.atTop (nhds (∫ u in α..β, guePairKernel u))) ∧
    Filter.Tendsto (fun T => R T 0 0) Filter.atTop (nhds 1) ∧
    (∀ β : ℝ, 0 < β →
      ¬ Filter.Tendsto (fun T => R T 0 β) Filter.atTop (nhds (gueGeneralIntervalTarget 0 β)))) ∧
  (MontgomeryPositiveIntervalConjecture →
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
      ∀ᶠ T : ℝ in Filter.atTop,
        M ≤ ∑ᶠ p ∈ {q : ℝ × ℝ | q.1 ∈ Set.Ioc 0 T ∧ q.2 ∈ Set.Ioc 0 T ∧
            0 < q.1 - q.2 ∧ q.1 - q.2 ≤ 2 * Real.pi * ε / Real.log T},
          zetaCriticalZeroMultiplicity p.1 * zetaCriticalZeroMultiplicity p.2)

/-- Proof of `MontgomeryIntervalThreeRegimeEquivalenceTheorem`. -/
theorem montgomeryIntervalThreeRegimeEquivalenceTheorem_proved :
    MontgomeryIntervalThreeRegimeEquivalenceTheorem :=
  ⟨fun _ hR => general_interval_pair_correlation_iff_three_regimes hR,
   microscopic_doublet_separates_general_from_positive_and_simple,
   montgomery_positive_interval_implies_arbitrarily_small_gaps⟩

/-- **Closed-Form Parabolic Quintic Simple-Zero Sharpening (`2848 / 4235 > 2 / 3`) and
Boas–Kac / Neyman–Pearson `[-1, 1]` Bandlimit Barriers (`9 / 8` and `5 / 4`)**:
1. `parabolicQuinticHat` has non-negative squared Fourier cosine transform on `ℝ`, unit
   normalization at `0`, and exact Montgomery functional `5622 / 4235 < 4 / 3`, sharpening the
   Fejér `2 / 3` simple-zero proportion bound to `2848 / 4235 > 2 / 3`.
2. Conversely, any continuous even `[-1, 1]`-bandlimited non-negative pair-correlation kernel
   `g(u) ≥ 0` with `g(0) = 1` satisfies `1 ≤ gHat 0`, `B(gHat) ≥ 9 / 8` (`2 - B ≤ 7 / 8 < 1`)
   whenever `|gHat α| ≤ gHat 0` on `[0, 1]`, and `B(gHat) ≥ 5 / 4` (`2 - B ≤ 3 / 4 < 1`) whenever
   `0 ≤ gHat α ≤ gHat 0` on `[0, 1]`. -/
@[open_question, search_keys "MontgomeryPairCorrelationConjecture" "simple zeros two thirds" "parabolic quintic kernel" "Boas Kac bandlimit barrier"]
def ParabolicQuinticSimpleZeroAndBandlimitBarrierTheorem : Prop :=
  ((∀ u : ℝ, 0 ≤ bandlimitedCosineKernel parabolicQuinticHat u) ∧
    bandlimitedCosineKernel parabolicQuinticHat 0 = 1 ∧
    bandlimitedSimpleZeroFunctional parabolicQuinticHat = 5622 / 4235 ∧
    2 - bandlimitedSimpleZeroFunctional parabolicQuinticHat = 2848 / 4235 ∧
    (2 / 3 : ℝ) < 2 - bandlimitedSimpleZeroFunctional parabolicQuinticHat) ∧
  (∀ gHat : ℝ → ℝ, ContinuousOn gHat (Set.Icc (-1) 1) →
    (∀ α : ℝ, gHat (-α) = gHat α) →
    (∀ u : ℝ, 0 ≤ bandlimitedCosineKernel gHat u) →
    bandlimitedCosineKernel gHat 0 = 1 →
    1 ≤ gHat 0 ∧
    ((∀ α ∈ Set.Icc (0 : ℝ) 1, |gHat α| ≤ gHat 0) →
      (9 / 8 : ℝ) ≤ bandlimitedSimpleZeroFunctional gHat ∧
        2 - bandlimitedSimpleZeroFunctional gHat ≤ 7 / 8) ∧
    ((∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gHat α ∧ gHat α ≤ gHat 0) →
      (5 / 4 : ℝ) ≤ bandlimitedSimpleZeroFunctional gHat ∧
        2 - bandlimitedSimpleZeroFunctional gHat ≤ 3 / 4))

/-- Proof of `ParabolicQuinticSimpleZeroAndBandlimitBarrierTheorem`. -/
theorem parabolicQuinticSimpleZeroAndBandlimitBarrierTheorem_proved :
    ParabolicQuinticSimpleZeroAndBandlimitBarrierTheorem :=
  ⟨⟨parabolicQuinticHat_sharpened_simple_zero_constant.1,
    parabolicQuinticHat_sharpened_simple_zero_constant.2.1,
    parabolicQuinticHat_sharpened_simple_zero_constant.2.2.1,
    parabolicQuinticHat_sharpened_simple_zero_constant.2.2.2.2.1,
    parabolicQuinticHat_sharpened_simple_zero_constant.2.2.2.2.2⟩,
   fun _ hcont heven hnonneg hnorm =>
    ⟨bandlimited_nonneg_peak_ge_one hcont hnonneg hnorm,
     fun hbound =>
      bandlimited_montgomery_functional_ge_nine_eighths hcont heven hnonneg hnorm hbound,
     fun hpos =>
      bandlimited_nonneg_spectrum_functional_ge_five_fourths hcont heven hnonneg hnorm
        (fun α hα => (hpos α hα).1) (fun α hα => (hpos α hα).2)⟩⟩

/-- **Goldston–Montgomery Short-Interval Prime Variance Law and Bandlimit Indeterminacy Barrier**:
1. Every form factor `F` agreeing with `|α|` on `[-1, 1]` yields `V_κ(F) = 1 / (3 κ)` for all
   `κ ≥ 1`.
2. For `gueFormFactor`, `V_κ = 1 - κ + κ² / 3` on `0 < κ ≤ 1`, converging to `1` as `κ → 0⁺`.
3. For every `0 < κ ≤ 1 / 2`, two admissible form factors both agreeing with `|α|` on `[-1, 1]`
   (`bandlimitCutoffForm` and `doubleTailRampForm`) strictly bracket `V_κ(gueFormFactor)` from
   below and above, proving that `[-1, 1]`-bandlimited information alone cannot determine short-
   interval prime variance. -/
@[open_question, search_keys "Goldston Montgomery prime variance" "MontgomeryPairCorrelationConjecture" "short intervals primes variance" "bandlimit indeterminacy"]
def GoldstonMontgomeryPrimeVarianceAndBandlimitBarrierTheorem : Prop :=
  (∀ F : ℝ → ℝ, (∀ α ∈ Set.Icc (-1 : ℝ) 1, F α = |α|) →
    ∀ κ : ℝ, 1 ≤ κ → goldstonMontgomeryVariance F κ = 1 / (3 * κ)) ∧
  (∀ κ : ℝ, 0 < κ → κ ≤ 1 →
    goldstonMontgomeryVariance gueFormFactor κ = 1 - κ + κ ^ 2 / 3) ∧
  Filter.Tendsto (goldstonMontgomeryVariance gueFormFactor) (nhdsWithin 0 (Set.Ioi 0))
    (nhds 1) ∧
  (∀ κ : ℝ, 0 < κ → κ ≤ 1 / 2 →
    goldstonMontgomeryVariance bandlimitCutoffForm κ <
      goldstonMontgomeryVariance gueFormFactor κ ∧
    goldstonMontgomeryVariance gueFormFactor κ <
      goldstonMontgomeryVariance doubleTailRampForm κ)

/-- Proof of `GoldstonMontgomeryPrimeVarianceAndBandlimitBarrierTheorem`. -/
theorem goldstonMontgomeryPrimeVarianceAndBandlimitBarrierTheorem_proved :
    GoldstonMontgomeryPrimeVarianceAndBandlimitBarrierTheorem :=
  ⟨fun _ hband _ hκ => goldstonMontgomeryVariance_determined_on_long_intervals hband hκ,
   fun _ hpos hle => goldstonMontgomeryVariance_gue_short_intervals hpos hle,
   goldstonMontgomeryVariance_gue_tendsto_one,
   fun κ hpos hhalf =>
    let hbar := goldstonMontgomeryVariance_bandlimit_indeterminacy_barrier
    have hlow : 0 < goldstonMontgomeryVariance gueFormFactor κ -
        goldstonMontgomeryVariance bandlimitCutoffForm κ :=
      (hbar.2.2.2.2.1 κ hpos (by linarith)).2
    have hhigh : 0 < goldstonMontgomeryVariance doubleTailRampForm κ -
        goldstonMontgomeryVariance gueFormFactor κ :=
      (hbar.2.2.2.2.2 κ hpos hhalf).2
    ⟨by linarith, by linarith⟩⟩

end TruthMines.MontgomeryPairCorrelationAndBandlimitBarriers
