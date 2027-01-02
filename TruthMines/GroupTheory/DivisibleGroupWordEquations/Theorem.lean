module

public import TruthMines.GroupTheory.DivisibleGroupWordEquations.Statement
import TruthMines.GroupTheory.DivisibleGroupWordEquations.Proof.WordEquations

set_option autoImplicit false

namespace TruthMines.GroupTheory.DivisibleGroupWordEquations

public theorem hillarLevineRheaConjecture : Claim.hillarLevineRheaConjecture :=
  fun w => hillar_levine_rhea_tfae.{0} w

public theorem nonDecomposableMetabelianObstruction : Claim.nonDecomposableMetabelianObstruction :=
  fun _ hw => metabelian_counterexample_of_not_totallyDecomposable hw

end TruthMines.GroupTheory.DivisibleGroupWordEquations
