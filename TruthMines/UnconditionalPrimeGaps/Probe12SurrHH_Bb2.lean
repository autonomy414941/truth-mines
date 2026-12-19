import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_Bb1

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_HH_bxc6_M : List (List Int) := []
def st_HH_bxc6 : List (List Int) × Nat := ([], 0)
theorem cert_HH_bxc6 :
    bTube2DEq (fStageBCxChunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_HH_bxc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
