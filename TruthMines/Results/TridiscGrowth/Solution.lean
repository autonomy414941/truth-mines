module

public import TruthMines.Results.TridiscGrowth.Statement
import TruthMines.Results.TridiscGrowth.Main

/-!
# Proofs for Growth of the Scalar von Neumann Constant on the Tridisc
-/

namespace TruthMines.Results.TridiscGrowth

public theorem tridisc_growth : Claim.tridisc_growth :=
  fun t ht => tridisc_growth_proof t ht

public theorem tridisc_growth_at_degree : Claim.tridisc_growth_at_degree :=
  fun n hn => tridisc_growth_at_degree_proof n hn

end TruthMines.Results.TridiscGrowth
