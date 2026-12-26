module

public import TruthMines.Results.FourierTransport.Statement
import TruthMines.Results.FourierTransport.Quadratic
import TruthMines.Results.FourierTransport.Sharpness

/-!
# Solution: Sharp recovery of transport from Fourier distance
-/

noncomputable section

namespace TruthMines.Results.FourierTransport

public theorem quadratic : Claim.quadratic :=
  TruthMines.FourierTransport.quadratic

public theorem comparison : Claim.comparison :=
  fun d _ hp hq => TruthMines.FourierTransport.comparison d hp hq

public theorem same_order : Claim.same_order :=
  fun d _ hp hq => TruthMines.FourierTransport.same_order d hp hq

public theorem sharp_examples : Claim.sharp_examples :=
  fun d _ hp => TruthMines.FourierTransport.sharp_examples d hp

public theorem quadratic_lower : Claim.quadratic_lower :=
  fun d _ => TruthMines.FourierTransport.quadratic_lower d

end TruthMines.Results.FourierTransport
