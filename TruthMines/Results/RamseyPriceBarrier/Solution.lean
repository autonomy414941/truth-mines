module

public import TruthMines.Results.RamseyPriceBarrier.Statement
import TruthMines.Results.RamseyPriceBarrier.Main

/-!
# Proofs for the local pivot-price barrier on diagonal Ramsey numbers
-/

namespace TruthMines.Results.RamseyPriceBarrier

public theorem price_barrier : Claim.price_barrier :=
  fun h => price_barrier_proof h

public theorem profile_barrier : Claim.profile_barrier :=
  fun h => profile_barrier_proof h

end TruthMines.Results.RamseyPriceBarrier
