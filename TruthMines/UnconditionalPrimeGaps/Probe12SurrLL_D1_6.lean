import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_D1_5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_btenc6_M : List (List Int) := []
def st_LL_btenc6 : List (List Int) × Nat := ([], 0)
theorem cert_LL_btenc6 :
    bTube2DEq (fStageBTenChunk true true 24 4 raw_sep_bL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_btenc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
