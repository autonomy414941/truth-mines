import TruthMines.UnconditionalPrimeGaps.Probe12SurrLHA_Cd_l3a5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def cd_LHA_l3a_c6_fst_M : List (List Int) := []
def cd_LHA_l3a_c6_fst : List (List Int) × Nat := ([], 0)

def cd_LHA_l3a_c6_snd_M : List (List Int) := []
def cd_LHA_l3a_c6_snd : List (List Int) × Nat := ([], 0)

def cd_LHA_l3a_c6 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LHA_l3a_c6_fst, cd_LHA_l3a_c6_snd)
theorem cert_cd_LHA_l3a_c6 :
    bTube2DPairEq (fBuildCdChunk false false 24 4 raw_sep_bH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      cd_LHA_l3a_c6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
