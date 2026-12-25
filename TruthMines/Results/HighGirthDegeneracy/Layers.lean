module

public import TruthMines.Core.Combinatorics.GraphDegeneracy

/-!
# Disjoint predecessor sets in an ordered graph of large girth

Backwards-compatible re-export of `OrderData` and predecessor-layer branching from
`TruthMines.Core.Combinatorics.GraphDegeneracy`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HighGirthDegeneracy

export TruthMines.Core.Combinatorics (OrderData)

namespace OrderData

export TruthMines.Core.Combinatorics.OrderData
  (layer mem_step layer_card Branches layer_path branches_of_girth)

namespace Branches

export TruthMines.Core.Combinatorics.OrderData.Branches (common)

end Branches

end OrderData

end TruthMines.Results.HighGirthDegeneracy
