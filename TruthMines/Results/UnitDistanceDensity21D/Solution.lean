module

public import TruthMines.Results.UnitDistanceDensity21D.Statement
import TruthMines.Results.UnitDistanceDensity21D.MainBound

/-!
# Solution for 21D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity21D

public theorem unitDistanceDensity21DBound33658301Div50000000000000 :
    Claim.unitDistanceDensity21DBound33658301Div50000000000000 :=
  unitDistanceSupremeDensity_le_33658301_div_50000000000000

public theorem unitDistanceAvoiding21DMeasurableSetBound33658301Div50000000000000 :
    Claim.unitDistanceAvoiding21DMeasurableSetBound33658301Div50000000000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_33658301_div_50000000000000 hA_meas hA_avoid

public theorem measurableChromaticNumber21DAtLeast1485518 :
    Claim.measurableChromaticNumber21DAtLeast1485518 :=
  measurableChromaticNumber_ge_1485518

end TruthMines.Results.UnitDistanceDensity21D
