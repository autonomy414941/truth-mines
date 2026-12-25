module

public import TruthMines.Results.PostHocOraclePowerLoss.Statement
import TruthMines.Results.PostHocOraclePowerLoss.Minimax

/-!
# Proofs for Minimax Power Loss for Post-Hoc Significance Levels
-/

namespace TruthMines.Results.PostHocOraclePowerLoss

public theorem postHocMinimaxPowerLoss : Claim.postHocMinimaxPowerLoss :=
  fun _ hne hA => minimax_eq hne hA

public theorem postHocSimultaneousPowerBound : Claim.postHocSimultaneousPowerBound :=
  fun _ _ P Q _ _ h _ _ => simultaneous_score P Q h

end TruthMines.Results.PostHocOraclePowerLoss
