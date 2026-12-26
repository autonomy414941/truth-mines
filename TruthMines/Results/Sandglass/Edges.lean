module

public import TruthMines.Results.Sandglass.Coordinates

/-!
# Entropy lower bound from insertion odds

Re-exports the shared single-coordinate insertion-odds potential `phi` and edge-insertion entropy
identities from `TruthMines.Core.InformationTheory.SubsetEntropy`.
-/

@[expose] public section

namespace TruthMines.Sandglass

export TruthMines.Core.InformationTheory (phi phi_zero split_sum)

namespace Law

export TruthMines.Core.InformationTheory.Law (edge odds_lower)

end Law

end TruthMines.Sandglass
