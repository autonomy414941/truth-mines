module

public import TruthMines.Results.NearlyTrivialGroupActions.Statement
import TruthMines.Results.NearlyTrivialGroupActions.Main

/-!
# Solution for Bounded Groups Acting Nearly Trivially
-/

namespace TruthMines.Results.NearlyTrivialGroupActions

public theorem exists_isCompl_of_finrank_range_le.{u_1, u_2} :
    Claim.exists_isCompl_of_finrank_range_le.{u_1, u_2} :=
  @exists_isCompl_of_finrank_range_le_proof.{u_1, u_2}

public theorem tfae_not_containsC0.{u_1, u_2} :
    Claim.tfae_not_containsC0.{u_1, u_2} :=
  fun {_ _ _ _ _ _} => tfae_not_containsC0_proof

public theorem actsNearlyTrivially_of_reflexive.{u_1, u_2} :
    Claim.actsNearlyTrivially_of_reflexive.{u_1, u_2} :=
  @actsNearlyTrivially_of_reflexive_proof.{u_1, u_2}

public theorem isometryGroup_actsNearlyTrivially.{u_1, u_2} :
    Claim.isometryGroup_actsNearlyTrivially.{u_1, u_2} :=
  fun hX h => isometryGroup_actsNearlyTrivially_proof hX h

end TruthMines.Results.NearlyTrivialGroupActions
