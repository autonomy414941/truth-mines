module

public import TruthMines.Results.BermondThomassenDisjointCycles.Statement
import TruthMines.Results.BermondThomassenDisjointCycles.UniversalLinearBound

/-!
# Proofs for Vertex-Disjoint Directed Cycles (Bermond–Thomassen Conjecture)
-/

set_option autoImplicit false

namespace TruthMines.Results.BermondThomassenDisjointCycles

public theorem bermondThomassenUniversalThirteenLinearBound_proved :
    Claim.bermondThomassenUniversalThirteenLinearBound_proved :=
  validOutDegreeThreshold_thirteen_mul

public theorem bermondThomassenFourLeSixteen_proved :
    Claim.bermondThomassenFourLeSixteen_proved :=
  validOutDegreeThreshold_four_sixteen

public theorem bermondThomassenFiveLeTwentytwo_proved :
    Claim.bermondThomassenFiveLeTwentytwo_proved :=
  validOutDegreeThreshold_five_twentytwo

end TruthMines.Results.BermondThomassenDisjointCycles
