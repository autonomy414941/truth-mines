module

public import TruthMines.Combinatorics.SpernerCapacity.Statement
import TruthMines.Combinatorics.SpernerCapacity.Proof.Construction

/-!
# Proofs for Sperner Capacity of Alternating Odd Cycles
-/

namespace TruthMines.Combinatorics.SpernerCapacity

public theorem tendsto_capacity : Claim.tendsto_capacity :=
  fun hd => tendsto_capacity_aux hd

public theorem rate_le : Claim.rate_le :=
  fun {_ _ _ _} hd {_} h => rate_le_aux hd h

public theorem finite_bound : Claim.finite_bound :=
  finite_bound_aux

public theorem alternating : Claim.alternating :=
  alternating_aux

end TruthMines.Combinatorics.SpernerCapacity
