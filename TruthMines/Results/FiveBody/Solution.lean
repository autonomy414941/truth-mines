module

public import TruthMines.Results.FiveBody.Statement
import TruthMines.Results.FiveBody.Global

/-!
# Proofs for Almost-Everywhere Global Motion of Five Newtonian Bodies
-/

set_option autoImplicit false

namespace TruthMines.Results.FiveBody

/-- The five-body case of almost-sure global Newtonian motion (AIM 131).
The initial state is in the full 30-dimensional phase space. -/
public theorem almost_everywhere_global : Claim.almost_everywhere_global :=
  TruthMines.FiveBody.almost_everywhere_global

end TruthMines.Results.FiveBody
