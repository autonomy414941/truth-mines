module

public import TruthMines.Results.Sandglass.Edges

/-!
# Concavity of the cost of inserting a coordinate

Re-exports perspective concavity `phi_mix` of the insertion-odds potential `phi` from
`TruthMines.Core.InformationTheory.SubsetEntropy`.
-/

@[expose] public section

namespace TruthMines.Sandglass

export TruthMines.Core.InformationTheory (phi_mix)

end TruthMines.Sandglass
