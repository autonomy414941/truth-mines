import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_E1b5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_e1l3c6_M : List (List Int) := []
def st_LHA_e1l3c6 : List (List Int) × Nat := ([], 0)
theorem cert_LHA_e1l3c6 :
    bTube2DEq (fStageE1L3Chunk false 24 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_e1l3c6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
