module

public import TruthMines.Results.TwoCycleReset.Statement
import TruthMines.Results.TwoCycleReset.Reset

/-!
# Solution for Two-Cycle Reset Threshold Bound
-/

namespace TruthMines.Results.TwoCycleReset

public theorem two_cycle_reset_bound.{u_1, u_2} :
    Claim.two_cycle_reset_bound.{u_1, u_2} :=
  fun A c H hs => two_cycle_reset_bound_proof A c H hs

end TruthMines.Results.TwoCycleReset
