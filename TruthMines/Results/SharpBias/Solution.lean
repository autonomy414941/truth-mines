module

public import TruthMines.Results.SharpBias.Statement
import TruthMines.Results.SharpBias.Sharp

/-!
# Solutions for the Sharp Bias Bound for Trilinear Forms
-/

namespace TruthMines.Results.SharpBias

public theorem count_le : Claim.count_le :=
  fun {_ _ _ _} _ _ _ _ _ _ {_ _} h => count_le_proof h

public theorem bias_le : Claim.bias_le :=
  fun {_ _ _ _} _ _ _ _ _ _ {_ _} h => bias_le_proof h

public theorem analyticRank_ge : Claim.analyticRank_ge :=
  fun {_ _ _ _} _ _ _ _ _ _ {_ _} h => analyticRank_ge_proof h

public theorem diag_rank : Claim.diag_rank :=
  fun F _ r => diag_rank_proof F r

public theorem diag_count : Claim.diag_count :=
  fun F _ _ r => diag_count_proof F r

public theorem diag_ar : Claim.diag_ar :=
  fun F _ _ r => diag_ar_proof F r

end TruthMines.Results.SharpBias
