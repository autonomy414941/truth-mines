module

public import TruthMines.Results.BetaDistance.Statement
import TruthMines.Results.BetaDistance.Main

/-!
# Solutions: Superlogarithmic Hamming Distance in Algebraic Bases

Public theorem proofs discharging `TruthMines.Results.BetaDistance.Claim`.
-/

namespace TruthMines.Results.BetaDistance

public theorem distance_growth : Claim.distance_growth :=
  fun ha hβ hx hz hp hq B C =>
    TruthMines.BetaDistance.distance_growth ha hβ hx hz hp hq B C

public theorem changes_growth : Claim.changes_growth :=
  fun ha hβ hx hz hp =>
    TruthMines.BetaDistance.changes_growth ha hβ hx hz hp

end TruthMines.Results.BetaDistance
