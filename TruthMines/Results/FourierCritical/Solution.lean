module

public import TruthMines.Results.FourierCritical.Statement
import TruthMines.Results.FourierCritical.Upper
import TruthMines.Results.FourierCritical.Lower

/-!
# Solution: Sharp critical transport from Fourier distance
-/

noncomputable section

namespace TruthMines.Results.FourierCritical

public theorem upper : Claim.upper :=
  fun d _ hp hq => TruthMines.FourierCritical.upper d hp hq

public theorem lower : Claim.lower :=
  fun d _ hp hq => TruthMines.FourierCritical.lower d hp hq

end TruthMines.Results.FourierCritical
