module

public import TruthMines.Results.EDSAbelianUnits.Statement
import TruthMines.Results.EDSAbelianUnits.Main

/-!
# Solutions for Linear Reset Bound for EDS Automata with Transitive Abelian Units
-/

namespace TruthMines.Results.EDSAbelianUnits

universe u v

public theorem abelian_units_reset_bound : Claim.abelian_units_reset_bound.{u, v} :=
  abelian_units_reset_bound_proof

end TruthMines.Results.EDSAbelianUnits
