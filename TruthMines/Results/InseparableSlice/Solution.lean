module

public import TruthMines.Results.InseparableSlice.Statement
import TruthMines.Results.InseparableSlice.Instability

/-!
# Solutions for Arbitrarily Large Slice-Rank Loss over the Algebraic Closure
-/

set_option autoImplicit false

namespace TruthMines.Results.InseparableSlice

public theorem rank_bounds : Claim.rank_bounds :=
  fun m => rank_bounds_proof m

public theorem unbounded_loss : Claim.unbounded_loss :=
  fun C => unbounded_loss_proof C

end TruthMines.Results.InseparableSlice
