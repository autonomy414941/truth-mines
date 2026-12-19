import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_D1_5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_btenc6_M : List (List Int) := []
def st_LHA_btenc6 : List (List Int) × Nat := ([], 0)
theorem cert_LHA_btenc6 :
    bTube2DEq (fStageBTenChunk false false 24 4 raw_sep_bL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_btenc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
