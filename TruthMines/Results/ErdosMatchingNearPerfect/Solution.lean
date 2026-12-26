module

public import TruthMines.Results.ErdosMatchingNearPerfect.Statement
import TruthMines.Results.ErdosMatchingNearPerfect.FiveUniform

set_option autoImplicit false

namespace TruthMines.Results.ErdosMatchingNearPerfect

public theorem erdosMatchingNearPerfectExponential : Claim.erdosMatchingNearPerfectExponential :=
  erdosMatchingNearPerfectExponential_aux

public theorem erdosMatchingQuadraticWindow : Claim.erdosMatchingQuadraticWindow :=
  erdosMatchingQuadraticWindow_aux

public theorem erdosMatchingFiveUniformWindow : Claim.erdosMatchingFiveUniformWindow :=
  erdosMatchingFiveUniformWindow_aux

end TruthMines.Results.ErdosMatchingNearPerfect
