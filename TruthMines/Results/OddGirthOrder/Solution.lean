module

public import TruthMines.Results.OddGirthOrder.Statement
import TruthMines.Results.OddGirthOrder.Bound

/-!
# Solutions for the Order of 4-Chromatic Graphs of Large Odd Girth
-/

namespace TruthMines.Results.OddGirthOrder

public theorem order_gt.{u} : Claim.order_gt.{u} :=
  fun hk hg hχ => order_gt_proof hk hg hχ

public theorem order_bound.{u} : Claim.order_bound.{u} :=
  fun hk hg hχ => order_bound_proof hk hg hχ

end TruthMines.Results.OddGirthOrder
