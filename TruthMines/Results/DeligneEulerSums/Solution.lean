module

public import TruthMines.Results.DeligneEulerSums.Statement
import TruthMines.Results.DeligneEulerSums.Results

/-!
# Solutions for Numerical Independence of Deligne's Level-Two Euler Sums
-/

namespace TruthMines.Results.DeligneEulerSums

public theorem algebraicIndependent_classical : Claim.algebraicIndependent_classical :=
  algebraicIndependent_classical_proof

public theorem algebraicIndependent_alternating : Claim.algebraicIndependent_alternating :=
  algebraicIndependent_alternating_proof

public theorem linearIndependent_euler : Claim.linearIndependent_euler :=
  linearIndependent_euler_proof

public theorem linearIndependent_products : Claim.linearIndependent_products :=
  linearIndependent_products_proof

end TruthMines.Results.DeligneEulerSums
