module

public import TruthMines.Results.PowerSeriesLittlewood.Statement
import TruthMines.Results.PowerSeriesLittlewood.Question2Resolution

/-!
# Proofs for Adamczewski–Bugeaud (2007) Power-Series Question 2 over Infinite Fields
-/

namespace TruthMines.Results.PowerSeriesLittlewood

public theorem question2_powerSeries_continuum_nonhomographic.{u} :
    Claim.question2_powerSeries_continuum_nonhomographic.{u} :=
  fun hΘ => question2_powerSeries_continuum_nonhomographic_aux hΘ

public theorem question2_powerSeries_affirmative.{u} :
    Claim.question2_powerSeries_affirmative.{u} :=
  fun hΘ => question2_powerSeries_affirmative_aux hΘ

end TruthMines.Results.PowerSeriesLittlewood
