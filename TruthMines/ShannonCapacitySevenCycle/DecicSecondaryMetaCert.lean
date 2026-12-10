import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicSecondaryData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def decicSecondarySizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 285)]

def decicSecondarySymmBlocks_LLL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def decicSecondarySymmBlocks_LLR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def decicSecondarySymmBlocks_LRL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def decicSecondarySymmBlocks_LRR : List (Nat × Nat) :=
  [(3, 3), (4, 0), (4, 1)]

def decicSecondarySymmBlocks_RLL : List (Nat × Nat) :=
  [(4, 2), (4, 3), (4, 4)]

def decicSecondarySymmBlocks_RLR : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2)]

def decicSecondarySymmBlocks_RRL : List (Nat × Nat) :=
  [(5, 3), (5, 4), (5, 5)]

def decicSecondarySymmNodeBlocks_LR : List (Nat × Nat) :=
  decicSecondarySymmBlocks_LLR ++ decicSecondarySymmBlocks_LRL

def decicSecondarySymmNodeBlocks_L : List (Nat × Nat) :=
  decicSecondarySymmBlocks_LLL ++ decicSecondarySymmNodeBlocks_LR

def decicSecondarySymmNodeBlocks_RL : List (Nat × Nat) :=
  decicSecondarySymmBlocks_LRR ++ decicSecondarySymmBlocks_RLL

def decicSecondarySymmNodeBlocks_RR : List (Nat × Nat) :=
  decicSecondarySymmBlocks_RLR ++ decicSecondarySymmBlocks_RRL

def decicSecondarySymmNodeBlocks_R : List (Nat × Nat) :=
  decicSecondarySymmNodeBlocks_RL ++ decicSecondarySymmNodeBlocks_RR

def decicSecondaryAllSymmBlocks : List (Nat × Nat) :=
  decicSecondarySymmNodeBlocks_L ++ decicSecondarySymmNodeBlocks_R

def decicSecondaryRects_LL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 0, 64), (0, 128, 64, 64), (0, 192, 128, 64), (0, 256, 192, 64), (0, 320, 256, 64), (0, 384, 320, 64), (0, 448, 384, 64), (0, 512, 448, 64), (0, 576, 512, 64), (0, 640, 576, 64)]

def decicSecondaryRects_LR : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 640, 64), (0, 768, 704, 64), (0, 832, 768, 64), (0, 896, 832, 64), (0, 960, 896, 64)]

def decicSecondaryRects_RL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1024, 960, 64), (0, 1088, 1024, 64), (0, 1152, 1088, 64), (0, 1216, 1152, 64), (0, 1280, 1216, 64)]

def decicSecondaryRects_RR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1309, 1280, 29)]

def decicSecondaryRectNode_L : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRects_LL ++ decicSecondaryRects_LR

def decicSecondaryRectNode_R : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRects_RL ++ decicSecondaryRects_RR

def decicSecondaryAllTileRects : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRectNode_L ++ decicSecondaryRectNode_R

theorem decicSecondary_sz_cov_ok :
    checkRangeCovers 1309 0 decicSecondarySizeChunks = true := by
  decide +kernel

theorem decicSecondary_sz_batch_ok :
    checkProductSizesBatch 107 107 1309 quinticPowerSizes quinticPowerSizes
      decicSecondarySizes decicSecondaryRowsPacked decicSecondarySizeChunks = true := by
  decide +kernel

theorem decicSecondary_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem decicSecondary_symm_cov_ok :
    checkSymmBlocksCover 1309 decicSecondaryAllSymmBlocks = true := by
  decide +kernel

theorem decicSecondary_cov_ok :
    checkTileListCovers 1309 decicSecondaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
