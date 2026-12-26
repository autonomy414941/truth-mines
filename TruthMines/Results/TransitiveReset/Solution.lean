module

public import TruthMines.Results.TransitiveReset.Statement
import TruthMines.Results.TransitiveReset.Reset

/-!
# Solution for Synchronization with Transitive Permutation Letters and Subpolynomial Defect
-/

namespace TruthMines.Results.TransitiveReset

public theorem transitive_reset_bound.{u_1, u_2} :
    Claim.transitive_reset_bound.{u_1, u_2} :=
  @transitive_reset_bound_proof.{u_1, u_2}

end TruthMines.Results.TransitiveReset
