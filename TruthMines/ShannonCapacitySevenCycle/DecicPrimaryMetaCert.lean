import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def decicPrimarySizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 271)]

def decicPrimarySymmBlocks_LLL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def decicPrimarySymmBlocks_LLR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def decicPrimarySymmBlocks_LRL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def decicPrimarySymmBlocks_LRR : List (Nat × Nat) :=
  [(3, 3), (4, 0), (4, 1)]

def decicPrimarySymmBlocks_RLL : List (Nat × Nat) :=
  [(4, 2), (4, 3), (4, 4)]

def decicPrimarySymmBlocks_RLR : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2)]

def decicPrimarySymmBlocks_RRL : List (Nat × Nat) :=
  [(5, 3), (5, 4), (5, 5)]

def decicPrimarySymmNodeBlocks_LR : List (Nat × Nat) :=
  decicPrimarySymmBlocks_LLR ++ decicPrimarySymmBlocks_LRL

def decicPrimarySymmNodeBlocks_L : List (Nat × Nat) :=
  decicPrimarySymmBlocks_LLL ++ decicPrimarySymmNodeBlocks_LR

def decicPrimarySymmNodeBlocks_RL : List (Nat × Nat) :=
  decicPrimarySymmBlocks_LRR ++ decicPrimarySymmBlocks_RLL

def decicPrimarySymmNodeBlocks_RR : List (Nat × Nat) :=
  decicPrimarySymmBlocks_RLR ++ decicPrimarySymmBlocks_RRL

def decicPrimarySymmNodeBlocks_R : List (Nat × Nat) :=
  decicPrimarySymmNodeBlocks_RL ++ decicPrimarySymmNodeBlocks_RR

def decicPrimaryAllSymmBlocks : List (Nat × Nat) :=
  decicPrimarySymmNodeBlocks_L ++ decicPrimarySymmNodeBlocks_R

def decicPrimaryRects_LL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 0, 64), (0, 128, 64, 64), (0, 192, 128, 64), (0, 256, 192, 64), (0, 320, 256, 64), (0, 384, 320, 64), (0, 448, 384, 64), (0, 512, 448, 64), (0, 576, 512, 64), (0, 640, 576, 64)]

def decicPrimaryRects_LR : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 640, 64), (0, 768, 704, 64), (0, 832, 768, 64), (0, 896, 832, 64), (0, 960, 896, 64), (0, 1024, 960, 64)]

def decicPrimaryRects_RL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1024, 64), (0, 1152, 1088, 64), (0, 1216, 1152, 64), (0, 1280, 1216, 64), (0, 1295, 1280, 15)]

def decicPrimaryRectNode_R : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRects_LR ++ decicPrimaryRects_RL

def decicPrimaryAllTileRects : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRects_LL ++ decicPrimaryRectNode_R

theorem decicPrimary_sz_cov_ok :
    checkRangeCovers 1295 0 decicPrimarySizeChunks = true := by
  decide +kernel

theorem decicPrimary_sz_batch_ok :
    checkProductSizesBatch 107 107 1295 quinticPowerSizes quinticPowerSizes
      decicPrimarySizes decicPrimaryRowsPacked decicPrimarySizeChunks = true := by
  decide +kernel

theorem decicPrimary_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem decicPrimary_symm_cov_ok :
    checkSymmBlocksCover 1295 decicPrimaryAllSymmBlocks = true := by
  decide +kernel

theorem decicPrimary_cov_ok :
    checkTileListCovers 1295 decicPrimaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
