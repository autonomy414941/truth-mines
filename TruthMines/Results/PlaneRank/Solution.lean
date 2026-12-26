module

public import TruthMines.Results.PlaneRank.Statement
import TruthMines.Results.PlaneRank.Bound

/-!
# Solution for the Unconditional Lower Bound on the p-Rank of Finite Projective Planes
-/

namespace TruthMines.Results.PlaneRank

public theorem incidence_rank_bound.{u_1, u_2, u_3} :
    Claim.incidence_rank_bound.{u_1, u_2, u_3} :=
  fun K P L _ _ _ _ _ h m hm hp => incidence_rank_bound_proof K P L h m hm hp

end TruthMines.Results.PlaneRank
