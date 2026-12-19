import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_D5_2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_dbIc3_fst_M : List (List Int) := []
def st_LL_dbIc3_fst : List (List Int) × Nat := ([], 0)

def st_LL_dbIc3_snd_M : List (List Int) := []
def st_LL_dbIc3_snd : List (List Int) × Nat := ([], 0)

def st_LL_dbIc3 : (List (List Int) × Nat) × (List (List Int) × Nat) := (st_LL_dbIc3_fst, st_LL_dbIc3_snd)
theorem cert_LL_dbIc3 :
    bTube2DPairEq (fStageDbIChunk true 24 8 raw_bandL49_LLL_c raw_bandDerivL49_LLL_hi_c raw_sep_bpL_L_a_a_uvs)
      st_LL_dbIc3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
