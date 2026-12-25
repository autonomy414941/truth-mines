module

public import TruthMines.Results.CountFreeWeisfeilerLeman.Statement
import TruthMines.Results.CountFreeWeisfeilerLeman.QuantifierRankBound

/-!
# Proofs for Count-Free `L^k` Quantifier-Rank Upper Bounds (`k ≥ 4`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CountFreeWeisfeilerLeman

public theorem exists_separating_Lk_sentence_uniform :
    Claim.exists_separating_Lk_sentence_uniform :=
  @exists_separating_Lk_sentence_uniform_aux

public theorem exists_separating_Lk_sentence_factorial :
    Claim.exists_separating_Lk_sentence_factorial :=
  @exists_separating_Lk_sentence_factorial_aux

public theorem exists_separating_graph_Lk_sentence_factorial :
    Claim.exists_separating_graph_Lk_sentence_factorial :=
  @exists_separating_graph_Lk_sentence_factorial_aux

end TruthMines.Results.CountFreeWeisfeilerLeman
