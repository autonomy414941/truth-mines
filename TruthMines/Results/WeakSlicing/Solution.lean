module

public import TruthMines.Results.WeakSlicing.Statement
import TruthMines.Results.WeakSlicing.Endpoint

/-!
# Solution: One coupling at the weak endpoint for sliced transport
-/

noncomputable section

namespace TruthMines.Results.WeakSlicing

public theorem endpoint : Claim.endpoint :=
  TruthMines.WeakSlicing.endpoint

end TruthMines.Results.WeakSlicing
