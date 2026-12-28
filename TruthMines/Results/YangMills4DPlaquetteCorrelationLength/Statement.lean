module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCharacters
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpectralGapSpecification
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Periodic
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Physical

/-!
# Statements for 4D Periodic `SU(N)` Plaquette Correlation Length and Infinite-Volume Transfer

Declares the headline claims extracted verbatim from `Main`, `Mesoscopic.Decay`,
`InfiniteTransfer.SpacetimeCoefficients`, and `InfiniteTransfer.StrongCoupling`.

Additional standalone theorems remain in the migrated modules under this package (including
`PeriodicWilsonPressureTheorem`, `PeriodicSmallFieldReference`, `Mesoscopic.Theorem`, and
the remaining `InfiniteTransfer` modules).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

/-- **Main Theorem 1 — Quantitative Weak-Coupling Axial Plaquette Decay-Rate Bound**:
For every `N ≥ 2`, there exist `β₁ > 1` and `K > 0` such that for all `β ≥ β₁` and every even-time
periodic infinite-volume limit `μ` (`IsEvenTimePeriodicLimit N β μ`):
1. `plaquetteAxialCorrelator β μ r > 0` for all `r ∈ ℕ`;
2. `plaquetteAxialCorrelator β μ r ^ 2 ≤ C_μ(r - 1) * C_μ(r + 1)` for all `r ≥ 1`;
3. `r ↦ C_μ(r + 1) / C_μ(r)` is monotone non-decreasing and converges to `r_edge ∈ (0, 1]`;
4. `lim_{r → ∞} (-log C_μ(r)) / r = -log r_edge`;
5. `0 ≤ 1 - r_edge ≤ -log r_edge ≤ K * β ^ (-1 / 384) * (log β) ^ (35 / 32)`. -/
def Claim.plaquetteAxialCorrelator_pos_and_decayRate_le : Prop :=
  ∀ {N : ℕ}, 2 ≤ N →
    ∃ (β₁ K : ℝ),
      1 < β₁ ∧ 0 < K ∧
      ∀ {β : ℝ}, β₁ ≤ β →
        ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
          IsEvenTimePeriodicLimit N β μ →
          (∀ r : ℕ, 0 < plaquetteAxialCorrelator β μ r) ∧
          (∀ r : ℕ, 1 ≤ r →
            (plaquetteAxialCorrelator β μ r) ^ (2 : ℕ) ≤
              plaquetteAxialCorrelator β μ (r - 1) *
                plaquetteAxialCorrelator β μ (r + 1)) ∧
          Monotone (fun r : ℕ =>
            plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r) ∧
          ∃ r_edge : ℝ,
            0 < r_edge ∧ r_edge ≤ 1 ∧
            Tendsto (fun r : ℕ =>
              plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r)
              atTop (𝓝 r_edge) ∧
            Tendsto (fun r : ℕ =>
              -Real.log (plaquetteAxialCorrelator β μ r) / (r : ℝ))
              atTop (𝓝 (-Real.log r_edge)) ∧
            0 ≤ 1 - r_edge ∧
            1 - r_edge ≤ -Real.log r_edge ∧
            -Real.log r_edge ≤
              K * β ^ (-(1 : ℝ) / 384) * (Real.log β) ^ ((35 : ℝ) / 32)

/-- **Main Theorem 2a — Uniform Weak-Coupling Vanishing of Axial Plaquette Decay Rate**:
For every `N ≥ 2` and every `ε > 0`, there exists `B > 1` such that for all `β ≥ B` and every
even-time periodic infinite-volume limit `μ` (`IsEvenTimePeriodicLimit N β μ`), the axial
exponential decay rate `M_μ = -log r_edge` exists and satisfies `0 ≤ 1 - r_edge ≤ M_μ < ε`. -/
def Claim.plaquetteAxialDecayRate_uniform_tendsto_zero : Prop :=
  ∀ {N : ℕ}, 2 ≤ N →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ B : ℝ, 1 < B ∧
      ∀ {β : ℝ}, B ≤ β →
        ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
          IsEvenTimePeriodicLimit N β μ →
          (∀ r : ℕ, 0 < plaquetteAxialCorrelator β μ r) ∧
          ∃ r_edge : ℝ,
            0 < r_edge ∧ r_edge ≤ 1 ∧
            Tendsto (fun r : ℕ =>
              plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r)
              atTop (𝓝 r_edge) ∧
            Tendsto (fun r : ℕ =>
              -Real.log (plaquetteAxialCorrelator β μ r) / (r : ℝ))
              atTop (𝓝 (-Real.log r_edge)) ∧
            1 - r_edge < ε ∧
            -Real.log r_edge < ε

/-- **Main Theorem 2b — Uniform Weak-Coupling Divergence of Extended-Real Axial Plaquette
Correlation Length**:
For every `N ≥ 2` and every finite threshold `M : ℝ≥0`, there exists `B > 1` such that for all
`β ≥ B` and every even-time periodic infinite-volume limit `μ` (`IsEvenTimePeriodicLimit N β μ`),
the axial ratio limit `r_edge ∈ (0, 1]` satisfies `(M : ℝ≥0∞) < axialCorrelationLengthENN r_edge`
(covering `r_edge = 1` via `axialCorrelationLengthENN 1 = ⊤`). -/
def Claim.plaquetteAxialCorrelationLengthENN_uniform_tendsto_top : Prop :=
  ∀ {N : ℕ}, 2 ≤ N →
    ∀ (M : ℝ≥0),
    ∃ B : ℝ, 1 < B ∧
      ∀ {β : ℝ}, B ≤ β →
        ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
          IsEvenTimePeriodicLimit N β μ →
          (∀ r : ℕ, 0 < plaquetteAxialCorrelator β μ r) ∧
          ∃ r_edge : ℝ,
            0 < r_edge ∧ r_edge ≤ 1 ∧
            Tendsto (fun r : ℕ =>
              plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r)
              atTop (𝓝 r_edge) ∧
            Tendsto (fun r : ℕ =>
              -Real.log (plaquetteAxialCorrelator β μ r) / (r : ℝ))
              atTop (𝓝 (-Real.log r_edge)) ∧
            (M : ℝ≥0∞) < axialCorrelationLengthENN r_edge

/-- For all sufficiently large β, uniformly over the choice of the periodic
limit, the remainder is strictly positive at every time n. It is bounded
below by c exp(−nB)/(n+1)⁸ and has a time-asymptotic exponential rate
between zero and B, where B = C (log β)^(2/15) β^(−1/360). The time
plateau itself is at most B⁸. -/
def Claim.nonstationary_rate : Prop :=
  ∀ {N : ℕ}, 2 ≤ N →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}, IsEvenTimePeriodicLimit N β μ →
        DecayBound β μ c (C * inverseScale β)

/-- Joint calculus for the actual positive transfer and the whole physical translation action. -/
def Claim.exists_wilson_joint_calculus : Prop :=
  ∀ {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ), 0 ≤ β →
    ∃ Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ]
        ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert),
      Φ lambda = (measureStep hμ).forward.transfer ∧
      ∀ a, Φ (character a) = (spatialUnitary hμ a).toContinuousLinearEquiv.toContinuousLinearMap

/-- **Mass gap at strong coupling.** Let `0 ≤ β` and `18 tanh β < 1`. For the infinite-volume
`SU(N)` Wilson theory on `ℤ⁴`, the spectrum of the transfer operator on the orthogonal
complement of the vacuum is contained in `[0, 18 tanh β]`. -/
def Claim.wilson_strong_coupling_vacuum_spectrum : Prop :=
  ∀ {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
    0 ≤ β → 18 * Real.tanh β < 1 →
    ∀ (hμ : IsEvenTimePeriodicLimit N β μ),
    spectrum ℝ (vacuumRestriction (measureStep hμ).forward.transfer
      (localQ hμ (vacuumObservable (SUN N)))) ⊆ Set.Icc 0 (18 * Real.tanh β)

end TruthMines.Results.YangMills4DPlaquetteCorrelationLength
