module

public import TruthMines.Results.BooleanMinors.Statement
import TruthMines.Results.BooleanMinors.Dichotomy

/-!
# Proofs for the Bounded-Degree Boolean Promise CSP Dichotomy
-/

namespace TruthMines.Results.BooleanMinors

public theorem bounded_degree_lists : Claim.bounded_degree_lists :=
  @bounded_degree_lists_proof

public theorem boolean_pcsp_alternative : Claim.boolean_pcsp_alternative :=
  fun P d hd => P.boolean_pcsp_alternative_proof d hd

end TruthMines.Results.BooleanMinors
