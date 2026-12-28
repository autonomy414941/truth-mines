module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneLogarithm
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem

/-!
# Exact real-time Wilson evolution and the global unbounded Hamiltonian

The graph is the actual Mathlib partial operator of the logarithm of the
infinite-volume physical transfer. The group is unitary on its whole support.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

/-- Global strongly continuous unitary Wilson dynamics. The exactly specified logarithmic
Hamiltonian, rather than a chosen formal generator, controls the norm derivative on the
entire maximal domain. The group preserves that graph in both directions. -/
def WilsonGlobalStoneGenerator : Prop :=
  ∀ {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β),
    HasLogHamiltonianDynamics (measureStep hμ).forward.transfer (wilson_transfer_positive hμ hβ)
      (measureStep hμ).forward.norm_transfer_le_one

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
