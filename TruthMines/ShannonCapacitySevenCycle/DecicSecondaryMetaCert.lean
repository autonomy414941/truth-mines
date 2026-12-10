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

def decicSecondaryRects_LLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32), (0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32), (0, 288, 256, 32), (0, 320, 288, 32)]

def decicSecondaryRects_LLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 352, 320, 32), (0, 384, 352, 32), (0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32)]

def decicSecondaryRects_LLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32), (0, 640, 608, 32), (0, 672, 640, 32)]

def decicSecondaryRects_LLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 672, 32), (0, 736, 704, 32), (0, 768, 736, 32), (0, 800, 768, 32), (0, 832, 800, 32), (0, 864, 832, 32)]

def decicSecondaryRects_LRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 864, 32), (0, 928, 896, 32), (0, 960, 928, 32)]

def decicSecondaryRects_LRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 992, 960, 32), (0, 1024, 992, 32), (0, 1056, 1024, 32)]

def decicSecondaryRects_LRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1056, 32), (0, 1120, 1088, 32), (0, 1152, 1120, 32)]

def decicSecondaryRects_LRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1184, 1152, 32), (0, 1216, 1184, 32), (0, 1248, 1216, 32), (0, 1280, 1248, 32)]

def decicSecondaryRects_RLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1309, 1280, 29)]

def decicSecondaryRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRects_LLLL ++ decicSecondaryRects_LLLR

def decicSecondaryRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRects_LLRL ++ decicSecondaryRects_LLRR

def decicSecondaryRectNode_L : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRectNode_LL ++ decicSecondaryRectNode_LR

def decicSecondaryRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRects_LRLL ++ decicSecondaryRects_LRLR

def decicSecondaryRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRects_LRRR ++ decicSecondaryRects_RLLL

def decicSecondaryRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRects_LRRL ++ decicSecondaryRectNode_RRR

def decicSecondaryRectNode_R : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRectNode_RL ++ decicSecondaryRectNode_RR

def decicSecondaryAllTileRects : List (Nat × Nat × Nat × Nat) :=
  decicSecondaryRectNode_L ++ decicSecondaryRectNode_R

theorem decicSecondary_sz_cov_ok :
    checkRangeCovers 1309 0 decicSecondarySizeChunks = true := by
  decide +kernel

theorem decicSecondary_sz_batch_ok :
    checkProductSizesBatch 107 107 1309 quinticPowerSizes quinticPowerSizes
      decicSecondarySizes decicSecondaryRowsPacked decicSecondarySizeChunks = true := by
  decide +kernel

theorem decicSecondary_symm_cov_ok :
    checkSymmBlocksCover 1309 decicSecondaryAllSymmBlocks = true := by
  decide +kernel

theorem decicSecondary_cov_ok :
    checkTileListCovers 1309 decicSecondaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
