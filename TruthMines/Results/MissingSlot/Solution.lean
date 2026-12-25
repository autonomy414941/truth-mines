module

public import TruthMines.Results.MissingSlot.Statement
import TruthMines.Results.MissingSlot.Extraction

set_option autoImplicit false

namespace TruthMines.Results.MissingSlot

public theorem rank_extraction : Claim.rank_extraction :=
  @rank_extraction_proof

public theorem common_distribution : Claim.common_distribution :=
  @common_distribution_proof

public theorem save_last : Claim.save_last :=
  @save_last_proof

end TruthMines.Results.MissingSlot
