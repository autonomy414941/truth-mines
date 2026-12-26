module

public import TruthMines.Results.SubcubicSynchronization.Statement
import TruthMines.Results.SubcubicSynchronization.Transitive

/-!
# Solution for Subcubic Synchronization with a Transitive Permutation Group
-/

namespace TruthMines.Results.SubcubicSynchronization

public theorem transitive_subcubic.{u, v} : Claim.transitive_subcubic.{u, v} :=
  fun m hm => transitive_subcubic_proof.{u, v} m hm

end TruthMines.Results.SubcubicSynchronization
