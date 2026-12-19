import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_Bb1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_bxc6_M : List (List Int) := []
def st_LL_bxc6 : List (List Int) × Nat := ([], 0)
theorem cert_LL_bxc6 :
    bTube2DEq (fStageBCxChunk true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_bxc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
