module

public import TruthMines.Results.BoundedCycleReset.Statement
import TruthMines.Results.BoundedCycleReset.Reset

/-!
# Solution for Bounded-Cycle Reset Threshold Bound
-/

namespace TruthMines.Results.BoundedCycleReset

public theorem bounded_cycles_subcubic.{u_1, u_2} :
    Claim.bounded_cycles_subcubic.{u_1, u_2} :=
  fun A c R hr H hs => bounded_cycles_subcubic_proof A c R hr H hs

end TruthMines.Results.BoundedCycleReset
