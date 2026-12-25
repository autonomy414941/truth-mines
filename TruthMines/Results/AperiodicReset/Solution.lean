module

public import TruthMines.Results.AperiodicReset.Statement
import TruthMines.Results.AperiodicReset.Bound

namespace TruthMines.Results.AperiodicReset

public theorem aperiodic_reset_bound.{u_1, u_2} :
    Claim.aperiodic_reset_bound.{u_1, u_2} :=
  fun hs h => aperiodic_reset_bound_proof hs h

end TruthMines.Results.AperiodicReset
