module

public import TruthMines.Results.ShapleyPoSLogLog.Statement
import TruthMines.Results.ShapleyPoSLogLog.Main

/-!
# Solution for the `O(log log n)` Price of Stability for General Undirected Shapley Network Design Games
-/

set_option autoImplicit false

namespace TruthMines.Results.ShapleyPoSLogLog

public theorem rosenthalMinimizerSocialCostLeLogLog.{u, v} :
    Claim.rosenthalMinimizerSocialCostLeLogLog.{u, v} :=
  fun G σ τ hmin => rosenthalMinimizer_socialCost_le_logLog G σ τ hmin

public theorem bestNashSocialCostLeLogLog.{u, v} :
    Claim.bestNashSocialCostLeLogLog.{u, v} :=
  fun G => bestNashSocialCost_le_logLog G

public theorem priceOfStabilityLeLogLog.{u, v} :
    Claim.priceOfStabilityLeLogLog.{u, v} :=
  fun G => priceOfStability_le_logLog G

public theorem existsConstPriceOfStabilityLeLogLog.{u, v} :
    Claim.existsConstPriceOfStabilityLeLogLog.{u, v} :=
  exists_const_priceOfStability_le_logLog

end TruthMines.Results.ShapleyPoSLogLog
