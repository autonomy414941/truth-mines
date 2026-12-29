module

public import TruthMines.Results.SwapCodes.Statement
import TruthMines.Results.SwapCodes.Lower

namespace TruthMines.Results.SwapCodes

public theorem lower : Claim.lower :=
  @lower_proof

public theorem binary : Claim.binary :=
  @binary_proof

end TruthMines.Results.SwapCodes
