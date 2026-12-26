module

public import TruthMines.Results.MixedSlicing.Statement
import TruthMines.Results.MixedSlicing.Endpoint

/-!
# Solution: Critical mixed sliced transport with one coupling
-/

noncomputable section

namespace TruthMines.Results.MixedSlicing

public theorem endpoint : Claim.endpoint :=
  fun d _ hd => TruthMines.MixedSlicing.endpoint d hd

end TruthMines.Results.MixedSlicing
