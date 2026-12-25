module

public import TruthMines.Results.OrientedSiteSurvival.Statement
import TruthMines.Results.OrientedSiteSurvival.Certified

/-!
# Proofs for Oriented Site Percolation Survival
-/

namespace TruthMines.Results.OrientedSiteSurvival

public theorem oriented_site_survival : Claim.oriented_site_survival :=
  fun d h => oriented_site_survival_proof d h

end TruthMines.Results.OrientedSiteSurvival
