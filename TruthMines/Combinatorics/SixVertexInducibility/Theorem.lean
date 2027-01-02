module

public import TruthMines.Combinatorics.SixVertexInducibility.Statement
import TruthMines.Combinatorics.SixVertexInducibility.Proof.Witnesses

/-!
# Proofs for Six-Vertex Graph Inducibility (`F_{33}`)
-/

set_option autoImplicit false

namespace TruthMines.Combinatorics.SixVertexInducibility

public theorem graph33_inducibility_lower_bound : Claim.graph33_inducibility_lower_bound :=
  graph33_inducibility_lower_bound_proof

public theorem graph33_strictly_improves_prior_bounds :
    Claim.graph33_strictly_improves_prior_bounds :=
  graph33_strictly_improves_prior_bounds_proof

end TruthMines.Combinatorics.SixVertexInducibility
