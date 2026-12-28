module

public import TruthMines.Results.HypercubeC6Turan.CertData

/-!
# Pure-Kernel Clean-`Q₄` Verification Shard: `PathSixSlice4`

Verifies every clean `C₆`-free `Q₄` configuration in the `PathSixSlice4` canonical slice against the
`179/500 = 0.358` integer Kronecker certificate via `decide +kernel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

theorem checkShard_PathSixSlice4 :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      173 7183421 hiListPathSix pListPathSixSlice4 = true := by
  decide +kernel

end TruthMines.Results.HypercubeC6Turan
