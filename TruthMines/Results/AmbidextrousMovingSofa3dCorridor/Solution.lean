module

public import TruthMines.Results.AmbidextrousMovingSofa3dCorridor.Statement
import TruthMines.Results.AmbidextrousMovingSofa3dCorridor.UpperBound2Angles

set_option autoImplicit false

namespace TruthMines.Results.AmbidextrousMovingSofa3dCorridor

public theorem longSnakyCorridorUpperBoundFourteenFifths :
    Claim.longSnakyCorridorUpperBoundFourteenFifths :=
  fun _ hM _ _ _ hB hC hRc htc hSO3 h0 h1 hc =>
    corridorKM_volume_le_14_div_5 hM hB hC hRc htc hSO3 h0 h1 hc

public theorem longSnakyCorridorBeatsTwoSqrtTwo :
    Claim.longSnakyCorridorBeatsTwoSqrtTwo :=
  ⟨14 / 5, bound_14_div_5_lt_2_mul_sqrt_2, longSnakyCorridorUpperBoundFourteenFifths⟩

public theorem snakyCorridorK4UpperBound557Div200 :
    Claim.snakyCorridorK4UpperBound557Div200 :=
  fun _ _ _ hB hC hRc htc hSO3 h0 h1 hc =>
    corridorK4_volume_le_557_div_200 hB hC hRc htc hSO3 h0 h1 hc

end TruthMines.Results.AmbidextrousMovingSofa3dCorridor
