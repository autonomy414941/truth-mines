module

public import TruthMines.Results.RadialProjections.Statement
import TruthMines.Results.RadialProjections.Upper
import TruthMines.Results.RadialProjections.WeakLower

/-!
# Solution: Sharp dependence on the moment in quantitative Cramér–Wold recovery
-/

noncomputable section

namespace TruthMines.Results.RadialProjections

public theorem upper : Claim.upper :=
  fun d _ hp => TruthMines.RadialProjections.upper d hp

public theorem lower : Claim.lower :=
  fun hd hp => TruthMines.RadialProjections.lower hd hp

end TruthMines.Results.RadialProjections
