module

public import TruthMines.Results.DivisibleGroupWordEquations.Statement
import TruthMines.Results.DivisibleGroupWordEquations.Basic

set_option autoImplicit false

namespace TruthMines.Results.DivisibleGroupWordEquations

public theorem hillarLevineRheaConjecture : Claim.hillarLevineRheaConjecture :=
  fun w => hillar_levine_rhea_tfae.{0} w

public theorem nonDecomposableMetabelianObstruction : Claim.nonDecomposableMetabelianObstruction :=
  fun _ hw => metabelian_counterexample_of_not_totallyDecomposable hw

end TruthMines.Results.DivisibleGroupWordEquations
