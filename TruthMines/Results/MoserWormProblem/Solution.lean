module

public import TruthMines.Results.MoserWormProblem.Statement
import TruthMines.Results.MoserWormProblem.DirectCoverBound

/-!
# Solution for Moser's Worm Problem
-/

set_option autoImplicit false

namespace TruthMines.Results.MoserWormProblem

public theorem moserWormSymmetricKiteDirectCoverBound :
    Claim.moserWormSymmetricKiteDirectCoverBound :=
  convexDirectCoverConstant_le_symKite

public theorem moserWormDirectCoverBeatsDengBound :
    Claim.moserWormDirectCoverBeatsDengBound :=
  convexDirectCoverConstant_lt_deng_bound

public theorem moserWormGeneralDirectCoverBeatsNonconvexRecord :
    Claim.moserWormGeneralDirectCoverBeatsNonconvexRecord :=
  directCoverConstant_lt_general_record

public theorem moserWormKellerQuadNotDirectCover :
    Claim.moserWormKellerQuadNotDirectCover :=
  kellerQuad_not_mem_directCovers

public theorem reflectionTransferFailsForKellerQuad :
    Claim.reflectionTransferFailsForKellerQuad :=
  reflection_transfer_fails_for_kellerQuad

end TruthMines.Results.MoserWormProblem
