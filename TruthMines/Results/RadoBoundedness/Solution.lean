module

public import TruthMines.Results.RadoBoundedness.Statement
import TruthMines.Results.RadoBoundedness.MainBound
import TruthMines.Results.RadoBoundedness.FourColours.Main
import TruthMines.Results.RadoBoundedness.Lower14.Bound

/-!
# Proofs for Three-Variable Rado Boundedness
-/

set_option autoImplicit false

namespace TruthMines.Results.RadoBoundedness

open TruthMines.RadoBoundedness

public theorem radoThreeVariableBound16_proved :
    Claim.radoThreeVariableBound16_proved :=
  minColours_le_16

public theorem radoThreeVariableBound15_proved :
    Claim.radoThreeVariableBound15_proved :=
  minColours_le_15

public theorem radoThreeVariableBound12_proved :
    Claim.radoThreeVariableBound12_proved :=
  minColours_le_12

public theorem radoThreeVariableFourColoursCoeffEight_proved :
    Claim.radoThreeVariableFourColoursCoeffEight_proved :=
  minColours_le_four_of_coeff_le_eight

public theorem radoThreeVariableFourRegularExists_proved :
    Claim.radoThreeVariableFourRegularExists_proved :=
  ⟨![1, 14, -2], not_rado_1_14_neg_2, minColours_1_14_neg_2_ge_5⟩

end TruthMines.Results.RadoBoundedness
