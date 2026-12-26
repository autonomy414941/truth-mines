module

public import TruthMines.Results.RadoLatticeCovering.Statement
import TruthMines.Results.RadoLatticeCovering.GeneralBound
import TruthMines.Results.RadoLatticeCovering.D4AndE8

/-!
# Solutions for General-Dimension Shrunken-Lattice Covering Bounds
-/

set_option autoImplicit false

namespace TruthMines.Results.RadoLatticeCovering

public theorem radoUnitBalls4DBeatsD4 : Claim.radoUnitBalls4DBeatsD4 :=
  ⟨413 / 10000, d4_bound_lt_413_10000, unitBallCoveringRatio_4_413_10000⟩

public theorem radoUnitBallsUniversalBeatsBlichfeldt :
    Claim.radoUnitBallsUniversalBeatsBlichfeldt :=
  fun _ hd L _ hl₁ hmin => radoUnitBallConstant_gt_blichfeldt hd L hl₁ hmin

public theorem radoUnitBalls4D413Div10000 : Claim.radoUnitBalls4D413Div10000 :=
  unitBallCoveringRatio_4_413_10000

public theorem radoUnitBalls8DBeatsE8 : Claim.radoUnitBalls8DBeatsE8 :=
  ⟨126 / 100000, e8_bound_lt_126_100000, unitBallCoveringRatio_8_126_100000⟩

public theorem radoUnitBalls8D126Div100000 : Claim.radoUnitBalls8D126Div100000 :=
  unitBallCoveringRatio_8_126_100000

end TruthMines.Results.RadoLatticeCovering
