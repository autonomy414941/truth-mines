module

public import TruthMines.Results.BlackHoleUniqueness.Statement
import TruthMines.Results.BlackHoleUniqueness.Main

/-!
# Proof for Local Non-Uniqueness of 4D Pure-Vacuum Extremal Kerr Horizons
-/

set_option autoImplicit false

namespace TruthMines.Results.BlackHoleUniqueness

public theorem extremal_kerr_horizon_local_vacuum_nonuniqueness :
    Claim.extremal_kerr_horizon_local_vacuum_nonuniqueness :=
  @TruthMines.BlackHoleUniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness

end TruthMines.Results.BlackHoleUniqueness
