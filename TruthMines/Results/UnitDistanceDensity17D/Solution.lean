module

public import TruthMines.Results.UnitDistanceDensity17D.Statement
import TruthMines.Results.UnitDistanceDensity17D.MainBound

/-!
# Solution for 17D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity17D

public theorem unitDistanceDensity17DBound2310589Div200000000000 :
    Claim.unitDistanceDensity17DBound2310589Div200000000000 :=
  unitDistanceSupremeDensity_le_2310589_div_200000000000

public theorem unitDistanceAvoiding17DMeasurableSetBound2310589Div200000000000 :
    Claim.unitDistanceAvoiding17DMeasurableSetBound2310589Div200000000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_2310589_div_200000000000 hA_meas hA_avoid

public theorem measurableChromaticNumber17DAtLeast86559 :
    Claim.measurableChromaticNumber17DAtLeast86559 :=
  measurableChromaticNumber_ge_86559

end TruthMines.Results.UnitDistanceDensity17D
