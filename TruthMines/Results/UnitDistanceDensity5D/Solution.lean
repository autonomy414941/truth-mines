module

public import TruthMines.Results.UnitDistanceDensity5D.Statement
import TruthMines.Results.UnitDistanceDensity5D.MainBound

/-!
# Solution for 5D Unit-Distance-Avoiding Density, Chromatic Number, and Bessel Barrier
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity5D

public theorem unitDistanceDensity5DBesselOptimumBound :
    Claim.unitDistanceDensity5DBesselOptimumBound :=
  unitDistanceSupremeDensity_le_besselDualOpt

public theorem unitDistanceDensity5DBelow2111724251Div50000000000 :
    Claim.unitDistanceDensity5DBelow2111724251Div50000000000 :=
  unitDistanceSupremeDensity_lt_2111724251_div_50000000000

public theorem measurableChromaticNumber5DAtLeast24 :
    Claim.measurableChromaticNumber5DAtLeast24 :=
  fun _ C hC_meas hC_avoid hC_cover =>
    measurable_unitDistanceAvoiding_cover_24_le C hC_meas hC_avoid hC_cover

public theorem cutAugmentedSpectralDual5DBarrierAtBesselOptimum :
    Claim.cutAugmentedSpectralDual5DBarrierAtBesselOptimum :=
  isLeast_generalCutDual_besselDualOpt

end TruthMines.Results.UnitDistanceDensity5D
