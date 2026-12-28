module

public import TruthMines.Results.SwapUpper.Statement
import TruthMines.Results.SwapUpper.Order

namespace TruthMines.Results.SwapUpper

public theorem upper : Claim.upper :=
  upper_proof

public theorem bounds : Claim.bounds :=
  bounds_proof

end TruthMines.Results.SwapUpper
