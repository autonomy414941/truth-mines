module

public import TruthMines.Results.WalshLower.Statement
import TruthMines.Results.WalshLower.Main

namespace TruthMines.Results.WalshLower

public theorem degree_sixty_four : Claim.degree_sixty_four :=
  degree_sixty_four_proof

public theorem boolean_bohnenblust_gt_two : Claim.boolean_bohnenblust_gt_two :=
  fun d hd => boolean_bohnenblust_gt_two_proof d hd

end TruthMines.Results.WalshLower
