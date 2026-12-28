module

public import TruthMines.Results.ShapleyNetworkDesignPoS.Statement
import TruthMines.Results.ShapleyNetworkDesignPoS.Main

/-!
# Proofs for Improved Lower Bounds on the Price of Stability of Undirected Shapley Network Design Games
-/

namespace TruthMines.Results.ShapleyNetworkDesignPoS

/-- Pure-kernel proof of `priceOfStability > 7 / 3` realized by `posGame 8 1`. -/
public theorem exists_shapleyNetworkGame_pos_gt_seven_thirds :
    Claim.exists_shapleyNetworkGame_pos_gt_seven_thirds :=
  TruthMines.Results.ShapleyNetworkDesignPoS.exists_shapleyNetworkGame_pos_gt_seven_thirds_aux

/-- Pure-kernel proof of the limiting lower bound `39745444 / 17025863 - δ ≤ priceOfStability`. -/
public theorem exists_shapleyNetworkGame_pos_ge_sub :
    Claim.exists_shapleyNetworkGame_pos_ge_sub :=
  fun hδ => TruthMines.Results.ShapleyNetworkDesignPoS.exists_shapleyNetworkGame_pos_ge_sub_aux hδ

end TruthMines.Results.ShapleyNetworkDesignPoS
