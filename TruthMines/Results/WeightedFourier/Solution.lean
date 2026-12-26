module

public import TruthMines.Results.WeightedFourier.Statement
import TruthMines.Results.WeightedFourier.Upper
import TruthMines.Results.WeightedFourier.Lower

/-!
# Solution: The sharp effect of moment weights on recovery from Fourier distance
-/

noncomputable section

namespace TruthMines.Results.WeightedFourier

public theorem upper : Claim.upper :=
  fun d _ hp => TruthMines.WeightedFourier.upper d hp

public theorem lower : Claim.lower :=
  fun d _ hp => TruthMines.WeightedFourier.lower d hp

end TruthMines.Results.WeightedFourier
