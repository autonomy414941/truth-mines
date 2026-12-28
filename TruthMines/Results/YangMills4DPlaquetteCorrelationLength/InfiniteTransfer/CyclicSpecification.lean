module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicModel
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Exact single-observable Wilson spectral reconstruction target

All moments below are original Euclidean Wilson integrals in the same infinite-volume law.
Uniqueness of the scalar measure is asserted from moments alone, not just among measures
already known to possess a unitary representation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.CyclicSpectrum

variable {N : ℕ}

/-- The full complex temporal integral agrees with a real compact moment, including n=0. -/
def HasWilsonTimeMoments (μ : ProbabilityMeasure (InfiniteGaugeConfig N))
    (F : futureObservables (SUN N)) (ν : FiniteMeasure unitInterval) : Prop :=
  ∀ n : ℕ, ((∫ t, t.val ^ n ∂(ν : Measure unitInterval) : ℝ) : ℂ) =
    ∫ ω, star (F.val (reflection ω)) * F.val (translate n ω) ∂(μ : Measure _)

/-- Existence and uniqueness of the finite scalar measure, and the full unitary onto the
closed cyclic subspace of the actual Wilson transfer. No claim of ambient cyclicity. -/
def WilsonObservableCyclicReconstruction : Prop :=
  ∀ {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (_hβ : 0 ≤ β) (F : futureObservables (SUN N)),
    ∃ ν : FiniteMeasure unitInterval, HasWilsonTimeMoments μ F ν ∧
      (∀ η : FiniteMeasure unitInterval, HasWilsonTimeMoments μ F η → η = ν) ∧
      HasCyclicTimeModel (measureStep hμ).forward.transfer (localQ hμ F) (ν : Measure _)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
