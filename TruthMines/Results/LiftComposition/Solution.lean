module

public import TruthMines.Results.LiftComposition.Statement
import TruthMines.Results.LiftComposition.Connected
import TruthMines.Results.LiftComposition.Qubits

set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

public theorem liftGap : Claim.liftGap := by
  intro R _ _
  refine ⟨parallel_zero R, fun w hw => connected_bound w hw, ?_⟩
  intro T _ m h k hh H ψ hψ
  exact H.lift hh hψ

end TruthMines.Results.LiftComposition
