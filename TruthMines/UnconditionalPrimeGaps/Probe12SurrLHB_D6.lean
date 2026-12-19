import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHB_D6_2

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHB_dbIIc3_fst_M : List (List Int) := []
def st_LHB_dbIIc3_fst : List (List Int) × Nat := ([], 0)

def st_LHB_dbIIc3_snd_M : List (List Int) := []
def st_LHB_dbIIc3_snd : List (List Int) × Nat := ([], 0)

def st_LHB_dbIIc3 : (List (List Int) × Nat) × (List (List Int) × Nat) := (st_LHB_dbIIc3_fst, st_LHB_dbIIc3_snd)
theorem cert_LHB_dbIIc3 :
    bTube2DPairEq (fStageDbIIChunk false 24 8 raw_bandH49_LHH_c raw_bandDerivH49_LHH_hi_c raw_sep_bpL_H_a_a_uvs)
      st_LHB_dbIIc3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
