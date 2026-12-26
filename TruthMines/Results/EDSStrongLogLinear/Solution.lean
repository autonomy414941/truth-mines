module

public import TruthMines.Results.EDSStrongLogLinear.Statement
import TruthMines.Results.EDSStrongLogLinear.Main

/-!
# Solutions for Strongly Connected EDS Automata Log-Linear Reset Bound
-/

namespace TruthMines.Results.EDSStrongLogLinear

universe u v

public theorem strong_reset_threshold : Claim.strong_reset_threshold.{u, v} :=
  strong_reset_threshold_proof

end TruthMines.Results.EDSStrongLogLinear
