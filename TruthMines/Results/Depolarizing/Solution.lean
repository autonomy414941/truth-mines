module

public import TruthMines.Results.Depolarizing.Statement
import TruthMines.Results.Depolarizing.WitnessLength

/-!
# Proofs for Exponential Block Lengths for the Depolarizing Quadratic Criterion
-/

namespace TruthMines.Results.Depolarizing

public theorem depolarizing_schwarz : Claim.depolarizing_schwarz :=
  @depolarizing_schwarz_proof

end TruthMines.Results.Depolarizing
