module

public import TruthMines.Results.UnitDistanceDensity13D.Statement
import TruthMines.Results.UnitDistanceDensity13D.MainBound
import TruthMines.Results.UnitDistanceDensity13D.BesselDualBarrier

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity13D

public theorem unitDistanceSupremeDensity_le_besselDualOpt :
    Claim.unitDistanceSupremeDensity_le_besselDualOpt :=
  unitDistanceSupremeDensity_le_besselDualOpt_aux

public theorem unitDistanceSupremeDensity_lt_rational :
    Claim.unitDistanceSupremeDensity_lt_rational :=
  unitDistanceSupremeDensity_lt_rational_aux

public theorem unitDistanceSupremeDensity_lt_davies :
    Claim.unitDistanceSupremeDensity_lt_davies :=
  unitDistanceSupremeDensity_lt_davies_aux

public theorem measurableChromaticNumber_ge_5616 :
    Claim.measurableChromaticNumber_ge_5616 :=
  measurableChromaticNumber_ge_5616_aux

public theorem isLeast_radialDual_besselDualOpt :
    Claim.isLeast_radialDual_besselDualOpt :=
  isLeast_radialDual_besselDualOpt_aux

public theorem isLeast_pureHypermetricDual_besselDualOpt :
    Claim.isLeast_pureHypermetricDual_besselDualOpt :=
  isLeast_pureHypermetricDual_besselDualOpt_aux

end TruthMines.Results.UnitDistanceDensity13D
