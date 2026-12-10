import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def midThirtyFiveTowerSizeChunks : List (Nat × Nat) := [(0, 386)]

def midThirtyFiveTowerSymmBlocks_Root : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def midThirtyFiveTowerAllSymmBlocks : List (Nat × Nat) := midThirtyFiveTowerSymmBlocks_Root

def midThirtyFiveTowerRects_LLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32)]

def midThirtyFiveTowerRects_LLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 46, 32, 32)]

def midThirtyFiveTowerRects_LLLRL : List (Nat × Nat × Nat × Nat) :=
  [(46, 18, 32, 32), (0, 96, 64, 32)]

def midThirtyFiveTowerRects_LLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 112, 96, 16)]

def midThirtyFiveTowerRects_LLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 112, 16), (0, 144, 128, 16)]

def midThirtyFiveTowerRects_LLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 157, 144, 16)]

def midThirtyFiveTowerRects_LLRRL : List (Nat × Nat × Nat × Nat) :=
  [(157, 3, 144, 16)]

def midThirtyFiveTowerRects_LLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 141, 160, 32)]

def midThirtyFiveTowerRects_LRLLL : List (Nat × Nat × Nat × Nat) :=
  [(141, 28, 160, 32)]

def midThirtyFiveTowerRects_LRLLR : List (Nat × Nat × Nat × Nat) :=
  [(169, 23, 160, 32)]

def midThirtyFiveTowerRects_LRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 200, 192, 8)]

def midThirtyFiveTowerRects_LRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 208, 200, 8)]

def midThirtyFiveTowerRects_LRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 207, 208, 16)]

def midThirtyFiveTowerRects_LRRLR : List (Nat × Nat × Nat × Nat) :=
  [(207, 17, 208, 16)]

def midThirtyFiveTowerRects_LRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 214, 224, 32)]

def midThirtyFiveTowerRects_LRRRR : List (Nat × Nat × Nat × Nat) :=
  [(214, 42, 224, 32)]

def midThirtyFiveTowerRects_RLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 264, 256, 8)]

def midThirtyFiveTowerRects_RLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 272, 264, 8)]

def midThirtyFiveTowerRects_RLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 245, 272, 16)]

def midThirtyFiveTowerRects_RLLRR : List (Nat × Nat × Nat × Nat) :=
  [(245, 43, 272, 16)]

def midThirtyFiveTowerRects_RLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 193, 288, 32)]

def midThirtyFiveTowerRects_RLRLR : List (Nat × Nat × Nat × Nat) :=
  [(193, 77, 288, 32)]

def midThirtyFiveTowerRects_RLRRL : List (Nat × Nat × Nat × Nat) :=
  [(270, 50, 288, 32)]

def midThirtyFiveTowerRects_RLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 205, 320, 32)]

def midThirtyFiveTowerRects_RRLLL : List (Nat × Nat × Nat × Nat) :=
  [(205, 71, 320, 32)]

def midThirtyFiveTowerRects_RRLLR : List (Nat × Nat × Nat × Nat) :=
  [(276, 76, 320, 32)]

def midThirtyFiveTowerRects_RRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 286, 352, 32)]

def midThirtyFiveTowerRects_RRLRR : List (Nat × Nat × Nat × Nat) :=
  [(286, 98, 352, 32), (0, 386, 384, 2)]

def midThirtyFiveTowerRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLLLR ++ midThirtyFiveTowerRects_LLLRL

def midThirtyFiveTowerRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLLLL ++ midThirtyFiveTowerRectNode_LLLR

def midThirtyFiveTowerRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLLRR ++ midThirtyFiveTowerRects_LLRLL

def midThirtyFiveTowerRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLRLR ++ midThirtyFiveTowerRects_LLRRL

def midThirtyFiveTowerRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_LLRL ++ midThirtyFiveTowerRectNode_LLRR

def midThirtyFiveTowerRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_LLL ++ midThirtyFiveTowerRectNode_LLR

def midThirtyFiveTowerRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRLLL ++ midThirtyFiveTowerRects_LRLLR

def midThirtyFiveTowerRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLRRR ++ midThirtyFiveTowerRectNode_LRLR

def midThirtyFiveTowerRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRLRL ++ midThirtyFiveTowerRects_LRLRR

def midThirtyFiveTowerRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRRLL ++ midThirtyFiveTowerRects_LRRLR

def midThirtyFiveTowerRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_LRRL ++ midThirtyFiveTowerRectNode_LRRR

def midThirtyFiveTowerRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_LRL ++ midThirtyFiveTowerRectNode_LRR

def midThirtyFiveTowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_LL ++ midThirtyFiveTowerRectNode_LR

def midThirtyFiveTowerRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRRRR ++ midThirtyFiveTowerRects_RLLLL

def midThirtyFiveTowerRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRRRL ++ midThirtyFiveTowerRectNode_RLLR

def midThirtyFiveTowerRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_RLLLR ++ midThirtyFiveTowerRects_RLLRL

def midThirtyFiveTowerRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_RLLRR ++ midThirtyFiveTowerRects_RLRLL

def midThirtyFiveTowerRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_RLRL ++ midThirtyFiveTowerRectNode_RLRR

def midThirtyFiveTowerRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_RLL ++ midThirtyFiveTowerRectNode_RLR

def midThirtyFiveTowerRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_RLRRL ++ midThirtyFiveTowerRects_RLRRR

def midThirtyFiveTowerRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_RLRLR ++ midThirtyFiveTowerRectNode_RRLR

def midThirtyFiveTowerRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_RRLLL ++ midThirtyFiveTowerRects_RRLLR

def midThirtyFiveTowerRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_RRLRL ++ midThirtyFiveTowerRects_RRLRR

def midThirtyFiveTowerRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_RRRL ++ midThirtyFiveTowerRectNode_RRRR

def midThirtyFiveTowerRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_RRL ++ midThirtyFiveTowerRectNode_RRR

def midThirtyFiveTowerRectNode_R : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_RL ++ midThirtyFiveTowerRectNode_RR

def midThirtyFiveTowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_L ++ midThirtyFiveTowerRectNode_R

theorem midThirtyFiveTower_sz_cov_ok :
    checkRangeCovers 386 0 midThirtyFiveTowerSizeChunks = true := by
  decide +kernel

theorem midThirtyFiveTower_sz_batch_ok :
    checkProductSizesBatch 1229 107 386 trigesimalPrimarySizes quinticPowerSizes
      midThirtyFiveTowerSizes midThirtyFiveTowerRowsPacked midThirtyFiveTowerSizeChunks = true := by
  decide +kernel

theorem midThirtyFiveTower_symm_cov_ok :
    checkSymmBlocksCover 386 midThirtyFiveTowerAllSymmBlocks = true := by
  decide +kernel

theorem midThirtyFiveTower_cov_ok :
    checkTileListCovers 386 midThirtyFiveTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
