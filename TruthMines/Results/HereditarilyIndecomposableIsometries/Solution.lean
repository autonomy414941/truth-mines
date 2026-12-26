module

public import TruthMines.Results.HereditarilyIndecomposableIsometries.Statement
import TruthMines.Results.HereditarilyIndecomposableIsometries.Main

/-!
# Solution for Isometry Groups of Hereditarily Indecomposable Spaces
-/

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

public theorem isometryGroup_acts_nearly_trivially.{u_1} :
    Claim.isometryGroup_acts_nearly_trivially.{u_1} :=
  fun hX => hX.isometryGroup_acts_nearly_trivially

end TruthMines.Results.HereditarilyIndecomposableIsometries
