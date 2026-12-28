module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.StoneSpecification

/-!
# The genuine infinite-volume Wilson Hamiltonian generates the physical real-time group

The singular transfer kernel is excluded explicitly. The theorem includes every
state of the remaining global Hilbert space, not just one fixed observable. No
continuum limit, strict transfer positivity, or gap is inferred.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

/-- The Stone strong derivative exists exactly on the domain of the logarithm of the
actual Wilson transfer. Its full unbounded graph is preserved by real-time evolution. -/
theorem wilson_global_stone_generator : WilsonGlobalStoneGenerator := by
  intro N β μ hμ hβ
  exact global_log_stone (measureStep hμ).forward.transfer (wilson_transfer_positive hμ hβ)
    (measureStep hμ).forward.norm_transfer_le_one

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
