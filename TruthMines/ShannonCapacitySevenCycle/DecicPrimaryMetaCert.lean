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

def decicPrimaryRects_LLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32), (0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32), (0, 288, 256, 32)]

def decicPrimaryRects_LLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32), (0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32)]

def decicPrimaryRects_LRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 480, 32), (0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32)]

def decicPrimaryRects_LRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 640, 608, 32), (0, 672, 640, 32), (0, 704, 672, 32), (0, 736, 704, 32)]

def decicPrimaryRects_RLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 736, 32), (0, 800, 768, 32), (0, 832, 800, 32), (0, 864, 832, 32)]

def decicPrimaryRects_RLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 864, 32), (0, 928, 896, 32), (0, 960, 928, 32), (0, 992, 960, 32)]

def decicPrimaryRects_RRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1024, 992, 32), (0, 1056, 1024, 32), (0, 1088, 1056, 32), (0, 1120, 1088, 32), (0, 1152, 1120, 32), (0, 1184, 1152, 32)]

def decicPrimaryRects_RRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1216, 1184, 32), (0, 1248, 1216, 32), (0, 1280, 1248, 32), (0, 1295, 1280, 15)]

def decicPrimaryRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRects_LLL ++ decicPrimaryRects_LLR

def decicPrimaryRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRects_LRL ++ decicPrimaryRects_LRR

def decicPrimaryRectNode_L : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRectNode_LL ++ decicPrimaryRectNode_LR

def decicPrimaryRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRects_RLL ++ decicPrimaryRects_RLR

def decicPrimaryRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRects_RRL ++ decicPrimaryRects_RRR

def decicPrimaryRectNode_R : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRectNode_RL ++ decicPrimaryRectNode_RR

def decicPrimaryAllTileRects : List (Nat × Nat × Nat × Nat) :=
  decicPrimaryRectNode_L ++ decicPrimaryRectNode_R

theorem decicPrimary_sz_cov_ok :
    checkRangeCovers 1295 0 decicPrimarySizeChunks = true := by
  decide +kernel

theorem decicPrimary_sz_batch_ok :
    checkProductSizesBatch 107 107 1295 quinticPowerSizes quinticPowerSizes
      decicPrimarySizes decicPrimaryRowsPacked decicPrimarySizeChunks = true := by
  decide +kernel

theorem decicPrimary_symm_cov_ok :
    checkSymmBlocksCover 1295 decicPrimaryAllSymmBlocks = true := by
  decide +kernel

theorem decicPrimary_cov_ok :
    checkTileListCovers 1295 decicPrimaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
