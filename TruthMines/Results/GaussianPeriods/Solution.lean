module

public import TruthMines.Results.GaussianPeriods.Statement
import TruthMines.Results.GaussianPeriods.Classical
import TruthMines.Results.GaussianPeriods.Presentation

/-!
# Solutions for Numerical Independence of Level-Four Multiple Polylogarithms
-/

namespace TruthMines.Results.GaussianPeriods

public theorem algebraicIndependent_four : Claim.algebraicIndependent_four :=
  algebraicIndependent_four_proof

public theorem linearIndependent_four : Claim.linearIndependent_four :=
  linearIndependent_four_proof

public theorem linearIndependent_products : Claim.linearIndependent_products :=
  linearIndependent_products_proof

public theorem algebraicIndependent_classical_four : Claim.algebraicIndependent_classical_four :=
  algebraicIndependent_classical_four_proof

public theorem catalan_over_other_coordinates : Claim.catalan_over_other_coordinates :=
  catalan_over_other_coordinates_proof

public theorem linearIndependent_path : Claim.linearIndependent_path :=
  linearIndependent_path_proof

public theorem finrank_weight : Claim.finrank_weight :=
  fun n => finrank_weight_proof n

public theorem kernel_at_i : Claim.kernel_at_i :=
  kernel_at_i_proof

end TruthMines.Results.GaussianPeriods
