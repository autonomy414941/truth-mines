module

public import TruthMines.Results.UnitDistanceDensity9D.Statement
import TruthMines.Results.UnitDistanceDensity9D.BesselDualBarrier

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity9D

public theorem unitDistanceDensity9DBesselOptimumBound :
    Claim.unitDistanceDensity9DBesselOptimumBound :=
  unitDistanceDensity9DBesselOptimumBound_aux

public theorem unitDistanceDensity9DBelowRationalRecord :
    Claim.unitDistanceDensity9DBelowRationalRecord :=
  unitDistanceDensity9DBelowRationalRecord_aux

public theorem measurableChromaticNumber9DAtLeast357 :
    Claim.measurableChromaticNumber9DAtLeast357 :=
  measurableChromaticNumber9DAtLeast357_aux

public theorem allArityHypermetricInsensitivity9D :
    Claim.allArityHypermetricInsensitivity9D :=
  allArityHypermetricInsensitivity9D_aux

end TruthMines.Results.UnitDistanceDensity9D
