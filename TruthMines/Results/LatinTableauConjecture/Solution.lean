module

public import TruthMines.Results.LatinTableauConjecture.Statement
import TruthMines.Results.LatinTableauConjecture.Basic

/-!
# Proofs for Latin Tableaux of Shapes with at Most Two Part Sizes
-/

set_option autoImplicit false

namespace TruthMines.Results.LatinTableauConjecture

public theorem latinTableauConjectureTwoPartSizes : Claim.latinTableauConjectureTwoPartSizes :=
  theoremA_at_most_two_part_sizes

public theorem latinTableauTwoPartTypes : Claim.latinTableauTwoPartTypes :=
  theoremB_twoPart_iff

public theorem cdsDominates_of_hasLatinTableau : Claim.cdsDominates_of_hasLatinTableau :=
  cdsDominates_of_hasLatinTableau_proof

public theorem alpha_twoPart_eq : Claim.alpha_twoPart_eq :=
  alpha_twoPart_eq_proof

public theorem twoPartConditions_iff_cdsDominates : Claim.twoPartConditions_iff_cdsDominates :=
  twoPartConditions_iff_cdsDominates_proof

end TruthMines.Results.LatinTableauConjecture
