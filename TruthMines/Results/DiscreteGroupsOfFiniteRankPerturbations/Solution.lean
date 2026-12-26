module

public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Statement
import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Main

/-!
# Solution for Discrete Bounded Groups of Finite-Rank Perturbations
-/

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

public theorem containsC0_iff_exists_infinite_isSOTDiscrete.{u_1, u_2} :
    Claim.containsC0_iff_exists_infinite_isSOTDiscrete.{u_1, u_2} :=
  fun {_ _ _ _ _ _} => containsC0_iff_exists_infinite_isSOTDiscrete_proof

public theorem finite_of_isSOTDiscrete_of_reflexive.{u_1, u_2} :
    Claim.finite_of_isSOTDiscrete_of_reflexive.{u_1, u_2} :=
  @finite_of_isSOTDiscrete_of_reflexive_proof.{u_1, u_2}

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
