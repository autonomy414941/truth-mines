import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_A1_2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHB_xyC3_M : List (List Int) := []
def st_LHB_xyC3 : List (List Int) × Nat := ([], 0)
theorem cert_LHB_xyC3 :
    bTube2DEq (fStageAXyCChunk false false 24 8 raw_bandH49_LHH_c raw_bandDerivH49_LHH_hi_c raw_bandL49_LHH_c raw_bandDerivL49_LHH_hi_c raw_sep_bH_a_a_uvs)
      st_LHB_xyC3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
