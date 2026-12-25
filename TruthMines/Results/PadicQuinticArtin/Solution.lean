module

public import TruthMines.Results.PadicQuinticArtin.Statement
import TruthMines.Results.PadicQuinticArtin.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PadicQuinticArtin

public theorem padic_quintic_artin_seven_of_certificate :
    Claim.padic_quintic_artin_seven_of_certificate := by
  intro hcert N hN F hhom
  exact padic_quintic_artin_seven_of_certificate_aux hcert hN F hhom

end TruthMines.Results.PadicQuinticArtin
