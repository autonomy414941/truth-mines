module

public import TruthMines.Core.Verification.DegreeDiameterCertificate

/-!
# Open Frontier Questions for the Degree-Diameter Problem `N(Δ, 3)`

Settled pure-kernel lower bounds `N(19, 3) ≥ 2,828` and `N(20, 3) ≥ 2,909` live in
`Statement.lean` and `Solution.lean`.
-/

@[expose] public section

namespace TruthMines.Results.DegreeDiameterBounds

open TruthMines.Core.Verification.DegreeDiameter

/-- **Open Optimality Question for `N(19, 3)`**: Is `N(19, 3) ≤ 2,828`?
With `degreeDiameterBound19_3_proved` (`N(19, 3) ≥ 2,828`) and the Bannai-Ito defect-2 upper bound
`N(19, 3) ≤ 6,516` (1981), closing the interval `2,828 ≤ N(19, 3) ≤ 6,516` remains open. -/
def DegreeDiameterOptimality19_3 : Prop :=
  DegreeDiameterUpperBound 19 3 2828

end TruthMines.Results.DegreeDiameterBounds
