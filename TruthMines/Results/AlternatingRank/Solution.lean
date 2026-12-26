module

public import TruthMines.Results.AlternatingRank.Statement
import TruthMines.Results.AlternatingRank.Bound

set_option autoImplicit false

namespace TruthMines.Results.AlternatingRank

universe u_1

public theorem parity_tree : Claim.parity_tree.{u_1} :=
  TruthMines.AlternatingRank.parity_tree

end TruthMines.Results.AlternatingRank
