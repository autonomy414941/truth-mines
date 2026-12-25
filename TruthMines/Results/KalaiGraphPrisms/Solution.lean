module

public import TruthMines.Results.KalaiGraphPrisms.Statement
import TruthMines.Results.KalaiGraphPrisms.Bound

/-!
# Proofs for Kalai's Face Bound for Twisted Graph Prisms
-/

namespace TruthMines.Results.KalaiGraphPrisms

universe u

public theorem kalai_fractionalStable : Claim.kalai_fractionalStable.{u} :=
  @kalai_fractionalStable_proof.{u}

public theorem kalai_hansen_bipartite : Claim.kalai_hansen_bipartite.{u} :=
  @kalai_hansen_bipartite_proof.{u}

end TruthMines.Results.KalaiGraphPrisms
