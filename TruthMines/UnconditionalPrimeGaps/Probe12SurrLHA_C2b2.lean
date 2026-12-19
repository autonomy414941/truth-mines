import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_C2b1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_ccc6_M : List (List Int) := []
def st_LHA_ccc6 : List (List Int) × Nat := ([], 0)
theorem cert_LHA_ccc6 :
    bTube2DEq (fStageC2Chunk false 24 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_ccc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
