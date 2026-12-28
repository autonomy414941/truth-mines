module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.HamiltonianModel
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Theorem

/-!
# The supported logarithmic Hamiltonian of an actual infinite-volume Wilson transfer

This type uses one operator for the whole supported physical Hilbert space, rather
than assuming an eigenbasis, picking one observable, or postulating a Hamiltonian.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

/-- Target for actual Wilson limits with an explicitly normalized genuine ground state. -/
def WilsonGlobalLogHamiltonian : Prop :=
  ∀ {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β),
    let T := (measureStep hμ).forward.transfer
    HasGlobalLogHamiltonian T (wilson_transfer_positive hμ hβ) (measureStep hμ).forward.norm_transfer_le_one ∧
      ∃ y : T.kerᗮ, y.val = localQ hμ (vacuumObservable (SUN N)) ∧ ‖y‖ = 1 ∧ T y.val = y.val

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
