import TruthMines.UnconditionalPrimeGaps.BitK2LoopSplit
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_E1a5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_e1l2c6_fst_M : List (List Int) := []
def st_LHA_e1l2c6_fst : List (List Int) × Nat := ([], 0)

def st_LHA_e1l2c6_snd : List Int × Nat := ([], 0)

def st_LHA_e1l2c6 : (List (List Int) × Nat) × (List Int × Nat) := (st_LHA_e1l2c6_fst, st_LHA_e1l2c6_snd)
theorem cert_LHA_e1l2c6 :
    bTube2D1DEq (fStageE1L2GChunk false 24 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_e1l2c6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
