module

public import TruthMines.Results.HigherDerivativeSendovAsymptotics.Statement
import TruthMines.Results.HigherDerivativeSendovAsymptotics.AsymptoticSendovConjecture

/-!
# Solutions for Higher-Derivative Sendov Asymptotics
-/

set_option autoImplicit false

namespace TruthMines.Results.HigherDerivativeSendovAsymptotics

public theorem sendovConjectureFiveAsymptoticLimit :
    Claim.sendovConjectureFiveAsymptoticLimit :=
  fun _ hs1 => tendsto_sendovNormalizedRadius_one hs1

public theorem higherDerivativeSendovTwoSidedBounds :
    Claim.higherDerivativeSendovTwoSidedBounds :=
  ⟨fun _ _ hs2 hsn => one_add_inv_linear_lt_sendovNormalizedRadius hs2 hsn,
   fun _ _ hs2 hr6 hrfac => (sendovNormalizedRadius_two_sided_sandwich hs2 hr6 hrfac).2⟩

end TruthMines.Results.HigherDerivativeSendovAsymptotics
