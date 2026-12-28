module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeModel
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.CyclicSpectrum

/-!
# Complex-time continuation of every actual Wilson observable

The finite measure and physical Hilbert space come from the same Wilson law; neither
a Hamiltonian nor a continuum interpolation is part of the hypotheses.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

/-- The semigroup extends the physical transfer at every strictly positive integer.
At zero heat time the scalar discrepancy is exactly the original transfer-zero atom.
This specification is not itself a proof of existence. -/
def WilsonCyclicComplexTimeContinuation : Prop :=
  ∀ {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β) (F : futureObservables (SUN N)),
    let ν := observableTimeMeasure hμ hβ F
    HasCyclicContinuation (measureStep hμ).forward.transfer (localQ hμ F) ν ∧
    (∀ n : ℕ, (∫ t, kernel ((n+1 : ℕ) : ℂ) t ∂ν) =
      ∫ ω, star (F.val (reflection ω)) * F.val (translate (n+1) ω) ∂(μ : Measure _)) ∧
    (∫ t, kernel 0 t ∂ν) + ((ν {(0 : unitInterval)}).toReal : ℂ) =
      ∫ ω, star (F.val (reflection ω)) * F.val ω ∂(μ : Measure _)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
