module

public import TruthMines.Results.EvenSlicing.Statement
import TruthMines.Results.EvenSlicing.Endpoint

/-!
# Solution: A dimension-free sliced transport endpoint in even codimension
-/

noncomputable section

namespace TruthMines.Results.EvenSlicing

public theorem endpoint : Claim.endpoint :=
  TruthMines.EvenSlicing.endpoint

end TruthMines.Results.EvenSlicing
