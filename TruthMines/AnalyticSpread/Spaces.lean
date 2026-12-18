module

public import TruthMines.Core.Combinatorics.StanleyDecomposition

/-!
# Partitions of exponent sets

Re-exports `Space`, `Decomposes`, and `finite_box` from
`TruthMines.Core.Combinatorics.StanleyDecomposition` inside
`TruthMines.AnalyticSpread`.
-/

@[expose] public section

namespace TruthMines.AnalyticSpread

export TruthMines.Core.Combinatorics (Space Decomposes finite_box)

end TruthMines.AnalyticSpread
