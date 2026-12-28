module

public import TruthMines.Results.UnitDistanceDensity20D.Statement
import TruthMines.Results.UnitDistanceDensity20D.MainBound

/-!
# Proofs for 20D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity20D

open TruthMines.UnitDistanceDensity20D

/-- Machine-checked proof of `UnitDistanceDensity20DBound1433Div1000000000`. -/
public theorem unitDistanceDensity20DBound1433Div1000000000_proved :
    Claim.unitDistanceDensity20DBound1433Div1000000000_proved :=
  unitDistanceSupremeDensity_le_1433_div_1000000000

/-- Machine-checked proof of `UnitDistanceAvoiding20DMeasurableSetBound1433Div1000000000`. -/
public theorem unitDistanceAvoiding20DMeasurableSetBound1433Div1000000000_proved :
    Claim.unitDistanceAvoiding20DMeasurableSetBound1433Div1000000000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_1433_div_1000000000 hA_meas hA_avoid

/-- Machine-checked proof of `MeasurableChromaticNumber20DAtLeast697837`. -/
public theorem measurableChromaticNumber20DAtLeast697837_proved :
    Claim.measurableChromaticNumber20DAtLeast697837_proved :=
  measurableChromaticNumber_ge_697837

end TruthMines.Results.UnitDistanceDensity20D
