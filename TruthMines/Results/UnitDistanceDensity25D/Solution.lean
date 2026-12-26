module

public import TruthMines.Results.UnitDistanceDensity25D.Statement
import TruthMines.Results.UnitDistanceDensity25D.MainBound

/-!
# Proofs for 25D Unit-Distance-Avoiding Density and Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity25D

open TruthMines.UnitDistanceDensity25D

/-- **Unconditional `99 / 2000000000 = 4.95 × 10⁻⁸` Upper Bound on `m₁(ℝ²⁵)`**. -/
public theorem unitDistanceDensity25DBound99Div2000000000 :
    Claim.unitDistanceDensity25DBound99Div2000000000 :=
  unitDistanceSupremeDensity_le_99_div_2000000000

/-- **Centered-Cube Upper Density Bound `99 / 2000000000 = 4.95 × 10⁻⁸` in `ℝ²⁵`**. -/
public theorem unitDistanceAvoiding25DMeasurableSetBound99Div2000000000 :
    Claim.unitDistanceAvoiding25DMeasurableSetBound99Div2000000000 :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_99_div_2000000000 hA_meas hA_avoid

/-- **Unconditional Measurable Chromatic Number Lower Bound `χ_m(ℝ²⁵) ≥ 20202021`**. -/
public theorem measurableChromaticNumber25DAtLeast20202021 :
    Claim.measurableChromaticNumber25DAtLeast20202021 :=
  measurableChromaticNumber_ge_20202021

end TruthMines.Results.UnitDistanceDensity25D
