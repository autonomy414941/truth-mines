module

public import TruthMines.Results.SparseSeries.Statement
import TruthMines.Results.SparseSeries.Disjoint

/-!
# Solution: Linear disjointness for sparse algebraic series
-/

noncomputable section

namespace TruthMines.Results.SparseSeries

open TruthMines.SparseSeries

public theorem disjoint : Claim.disjoint :=
  fun h => TruthMines.SparseSeries.disjoint h

public theorem curve_disjoint : Claim.curve_disjoint :=
  TruthMines.SparseSeries.curve_disjoint

public theorem e_disjoint : Claim.e_disjoint :=
  TruthMines.SparseSeries.e_disjoint

end TruthMines.Results.SparseSeries
