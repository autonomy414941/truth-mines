module

public import TruthMines.Results.UnitDistanceDensity7D.Statement
import TruthMines.Results.UnitDistanceDensity7D.MainBound

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity7D

public theorem unitDistanceSupremeDensity_le_1143_div_125000 :
    Claim.unitDistanceSupremeDensity_le_1143_div_125000 :=
  unitDistanceSupremeDensity_le_1143_div_125000_aux

public theorem upperCubeDensity_le_1143_div_125000 :
    Claim.upperCubeDensity_le_1143_div_125000 :=
  fun hA_meas hA_avoid => upperCubeDensity_le_1143_div_125000_aux hA_meas hA_avoid

public theorem unitDistanceSupremeDensity_le_1833_div_200000 :
    Claim.unitDistanceSupremeDensity_le_1833_div_200000 :=
  unitDistanceSupremeDensity_le_1833_div_200000_aux

public theorem unitDistanceSupremeDensity_lt_917_div_100000 :
    Claim.unitDistanceSupremeDensity_lt_917_div_100000 :=
  unitDistanceSupremeDensity_lt_917_div_100000_aux

public theorem unitDistanceSupremeDensity_le_917_div_100000 :
    Claim.unitDistanceSupremeDensity_le_917_div_100000 :=
  unitDistanceSupremeDensity_le_917_div_100000_aux

public theorem unitDistanceSupremeDensity_lt_crocker :
    Claim.unitDistanceSupremeDensity_lt_crocker :=
  unitDistanceSupremeDensity_lt_crocker_aux

public theorem unitDistanceSupremeDensity_lt_davies :
    Claim.unitDistanceSupremeDensity_lt_davies :=
  unitDistanceSupremeDensity_lt_davies_aux

public theorem upperCubeDensity_le_1833_div_200000 :
    Claim.upperCubeDensity_le_1833_div_200000 :=
  fun hA_meas hA_avoid => upperCubeDensity_le_1833_div_200000_aux hA_meas hA_avoid

public theorem upperCubeDensity_le_917_div_100000 :
    Claim.upperCubeDensity_le_917_div_100000 :=
  fun hA_meas hA_avoid => upperCubeDensity_le_917_div_100000_aux hA_meas hA_avoid

public theorem not_exists_measurableUnitDistanceColoring_of_lt_110 :
    Claim.not_exists_measurableUnitDistanceColoring_of_lt_110 :=
  fun hk => not_exists_measurableUnitDistanceColoring_of_lt_110_aux hk

public theorem measurableChromaticNumber_ge_110 :
    Claim.measurableChromaticNumber_ge_110 :=
  measurableChromaticNumber_ge_110_aux

end TruthMines.Results.UnitDistanceDensity7D
