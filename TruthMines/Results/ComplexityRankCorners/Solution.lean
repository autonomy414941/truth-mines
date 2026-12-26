module

public import TruthMines.Results.ComplexityRankCorners.Statement
import TruthMines.Results.ComplexityRankCorners.Main

/-!
# Solutions for Complexity Rank at Most One Passing to Corners
-/

namespace TruthMines.Results.ComplexityRankCorners

universe u

public theorem corner : Claim.corner.{u} :=
  fun {_} _ hA {_} hp => ComplexityRankLEOne.corner hA hp

end TruthMines.Results.ComplexityRankCorners
