module

public import TruthMines.Results.WeakComplexityRankRealRank.Statement
import TruthMines.Results.WeakComplexityRankRealRank.Construction

/-!
# Proofs for Weak Complexity Rank at Most One vs Real Rank Zero
-/

namespace TruthMines.Results.WeakComplexityRankRealRank

public theorem exists_weakComplexityRankLEOne_not_realRankZero :
    Claim.exists_weakComplexityRankLEOne_not_realRankZero :=
  exists_weakComplexityRankLEOne_not_realRankZero_proof

end TruthMines.Results.WeakComplexityRankRealRank
