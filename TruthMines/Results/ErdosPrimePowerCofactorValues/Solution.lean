module

public import TruthMines.Results.ErdosPrimePowerCofactorValues.Statement
import TruthMines.Results.ErdosPrimePowerCofactorValues.UpperBound
import TruthMines.Results.ErdosPrimePowerCofactorValues.ExplicitLowerBound

/-!
# Solution for Erdős's Prime-Power Cofactor Sum `w_1(n)`
-/

set_option autoImplicit false

namespace TruthMines.Results.ErdosPrimePowerCofactorValues

public theorem erdosPrimePowerCofactorExplicitDensitySandwich :
    Claim.erdosPrimePowerCofactorExplicitDensitySandwich :=
  ⟨liminf_valueCount_div_ge, limsup_valueCount_div_le⟩

end TruthMines.Results.ErdosPrimePowerCofactorValues
