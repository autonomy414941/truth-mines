module

public import TruthMines.Results.Green87LowerMeasure.Statement
import TruthMines.Results.Green87LowerMeasure.Main

namespace TruthMines.Results.Green87LowerMeasure

public theorem coeff_lower : Claim.coeff_lower :=
  @coeff_lower_proof

public theorem lowerMeasure_modes : Claim.lowerMeasure_modes :=
  fun A C hA hC n hn s hs hne => lowerMeasure_modes_proof A C hA hC n hn s hs hne

end TruthMines.Results.Green87LowerMeasure
