module

public import TruthMines.Results.UnitDistanceDensity15D.Statement
import TruthMines.Results.UnitDistanceDensity15D.MainBound

/-!
# Proofs for 15D Unit-Distance-Avoiding Density and Measurable Chromatic Number
-/

set_option autoImplicit false

namespace TruthMines.Results.UnitDistanceDensity15D

/-- Machine-checked proof of `m₁(ℝ¹⁵) ≤ 2023 / 50000000`. -/
public theorem unitDistanceDensity15DBound2023Div50000000_proved :
    Claim.unitDistanceDensity15DBound2023Div50000000_proved :=
  unitDistanceSupremeDensity_le_2023_div_50000000

/-- Machine-checked proof of `upperCubeDensity A ≤ 2023 / 50000000` for measurable
unit-distance-avoiding `A ⊆ ℝ¹⁵`. -/
public theorem unitDistanceAvoiding15DMeasurableSetBound2023Div50000000_proved :
    Claim.unitDistanceAvoiding15DMeasurableSetBound2023Div50000000_proved :=
  fun _ hA_meas hA_avoid => upperCubeDensity_le_2023_div_50000000 hA_meas hA_avoid

/-- Machine-checked proof of `χ_m(ℝ¹⁵) ≥ 24716`. -/
public theorem measurableChromaticNumber15DAtLeast24716_proved :
    Claim.measurableChromaticNumber15DAtLeast24716_proved :=
  measurableChromaticNumber_ge_24716

end TruthMines.Results.UnitDistanceDensity15D
