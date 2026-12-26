module

public import TruthMines.Results.SobolevTransport.Statement
import TruthMines.Results.SobolevTransport.Upper
import TruthMines.Results.SobolevTransport.Lower

/-!
# Solution: Optimal transport from a homogeneous negative Sobolev norm
-/

noncomputable section

namespace TruthMines.Results.SobolevTransport

public theorem upper : Claim.upper :=
  fun d _ hp hh hs => TruthMines.SobolevTransport.upper d hp hh hs

public theorem lower : Claim.lower :=
  fun d _ hp hh hs => TruthMines.SobolevTransport.lower d hp hh hs

end TruthMines.Results.SobolevTransport
