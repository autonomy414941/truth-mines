import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_Bb0

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHB_bxc5_M : List (List Int) := []
def st_LHB_bxc5 : List (List Int) × Nat := ([], 0)
theorem cert_LHB_bxc5 :
    bTube2DEq (fStageBCxChunk false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bL_cH_2a_uvs)
      st_LHB_bxc5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
