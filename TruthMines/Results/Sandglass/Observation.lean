module

public import TruthMines.Results.Sandglass.Law

/-!
# Entropy of a finite observation

Re-exports the shared pushforward observation entropy and conditional code comparison lemmas from
`TruthMines.Core.InformationTheory.FiniteEntropy`.
-/

@[expose] public section

namespace TruthMines.Sandglass.Law

export TruthMines.Core.InformationTheory.Law (cell cell_nonneg cell_pos on_cell info info_eq
  info_injective info_const observe mean_observe info_eq_sum_negMulLog code join code_cond
  subadd marginal marginal_gain)

end TruthMines.Sandglass.Law
