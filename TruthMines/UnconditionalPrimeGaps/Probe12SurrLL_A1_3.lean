import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_A1_2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_xyC3_M : List (List Int) := []
def st_LL_xyC3 : List (List Int) × Nat := ([], 0)
theorem cert_LL_xyC3 :
    bTube2DEq (fStageAXyCChunk true true 24 8 raw_bandL49_LLL_c raw_bandDerivL49_LLL_hi_c raw_bandL49_LLL_c raw_bandDerivL49_LLL_hi_c raw_sep_bL_L_a_a_uvs)
      st_LL_xyC3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
