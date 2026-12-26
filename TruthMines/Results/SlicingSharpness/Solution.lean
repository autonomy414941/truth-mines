module

public import TruthMines.Results.SlicingSharpness.Statement
import TruthMines.Results.SlicingSharpness.CriticalLoss

/-!
# Solution: Critical sliced transport requires a loss under weak moment bounds
-/

noncomputable section

namespace TruthMines.Results.SlicingSharpness

public theorem critical_loss : Claim.critical_loss :=
  fun hm hd hv hq => TruthMines.SlicingSharpness.critical_loss hm hd hv hq

end TruthMines.Results.SlicingSharpness
