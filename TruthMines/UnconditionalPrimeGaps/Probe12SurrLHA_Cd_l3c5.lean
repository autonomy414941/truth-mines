import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_Cd_l3c4

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def cd_LHA_l3c_c5_fst_M : List (List Int) := []
def cd_LHA_l3c_c5_fst : List (List Int) × Nat := ([], 0)

def cd_LHA_l3c_c5_snd_M : List (List Int) := []
def cd_LHA_l3c_c5_snd : List (List Int) × Nat := ([], 0)

def cd_LHA_l3c_c5 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LHA_l3c_c5_fst, cd_LHA_l3c_c5_snd)
theorem cert_cd_LHA_l3c_c5 :
    bTube2DPairEq (fBuildCdChunk false false 20 4 raw_sep_bL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      cd_LHA_l3c_c5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
