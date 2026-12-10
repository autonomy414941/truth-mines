import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def fortyFiveBridgeSplitSizeChunks : List (Nat × Nat) := [(0, 76)]

def fortyFiveBridgeSplitSymmBlocks_Root : List (Nat × Nat) :=
  [(0, 0)]

def fortyFiveBridgeSplitAllSymmBlocks : List (Nat × Nat) := fortyFiveBridgeSplitSymmBlocks_Root

def fortyFiveBridgeSplitRects_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16), (0, 24, 16, 8), (0, 28, 24, 4)]

def fortyFiveBridgeSplitRects_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 30, 28, 2)]

def fortyFiveBridgeSplitRects_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 31, 30, 1), (0, 32, 31, 1)]

def fortyFiveBridgeSplitRects_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 33, 32, 1)]

def fortyFiveBridgeSplitRects_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 34, 33, 1)]

def fortyFiveBridgeSplitRects_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 35, 34, 1)]

def fortyFiveBridgeSplitRects_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 36, 35, 1)]

def fortyFiveBridgeSplitRects_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 38, 36, 2)]

def fortyFiveBridgeSplitRects_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 38, 1)]

def fortyFiveBridgeSplitRects_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 39, 1)]

def fortyFiveBridgeSplitRects_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 42, 40, 2)]

def fortyFiveBridgeSplitRects_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 43, 42, 1)]

def fortyFiveBridgeSplitRects_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 44, 43, 1)]

def fortyFiveBridgeSplitRects_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 46, 44, 2)]

def fortyFiveBridgeSplitRects_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 48, 46, 2)]

def fortyFiveBridgeSplitRects_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 50, 48, 2)]

def fortyFiveBridgeSplitRects_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 52, 50, 2)]

def fortyFiveBridgeSplitRects_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 54, 52, 2)]

def fortyFiveBridgeSplitRects_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 56, 54, 2)]

def fortyFiveBridgeSplitRects_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 51, 56, 2)]

def fortyFiveBridgeSplitRects_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(51, 7, 56, 2)]

def fortyFiveBridgeSplitRects_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 47, 58, 2)]

def fortyFiveBridgeSplitRects_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(47, 13, 58, 2)]

def fortyFiveBridgeSplitRects_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 59, 60, 2)]

def fortyFiveBridgeSplitRects_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(59, 3, 60, 2)]

def fortyFiveBridgeSplitRects_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 61, 62, 2)]

def fortyFiveBridgeSplitRects_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(61, 3, 62, 2)]

def fortyFiveBridgeSplitRects_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 55, 64, 2)]

def fortyFiveBridgeSplitRects_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(55, 11, 64, 2)]

def fortyFiveBridgeSplitRects_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 50, 66, 2)]

def fortyFiveBridgeSplitRects_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 18, 66, 2)]

def fortyFiveBridgeSplitRects_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 58, 68, 2)]

def fortyFiveBridgeSplitRects_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(58, 12, 68, 2)]

def fortyFiveBridgeSplitRects_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 61, 70, 2)]

def fortyFiveBridgeSplitRects_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(61, 11, 70, 2), (0, 76, 72, 4)]

def fortyFiveBridgeSplitRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLLLL ++ fortyFiveBridgeSplitRects_LLLLLR

def fortyFiveBridgeSplitRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLLRL ++ fortyFiveBridgeSplitRects_LLLLRR

def fortyFiveBridgeSplitRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLLL ++ fortyFiveBridgeSplitRectNode_LLLR

def fortyFiveBridgeSplitRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLRLL ++ fortyFiveBridgeSplitRects_LLLRLR

def fortyFiveBridgeSplitRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLRRL ++ fortyFiveBridgeSplitRects_LLLRRR

def fortyFiveBridgeSplitRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLRL ++ fortyFiveBridgeSplitRectNode_LLRR

def fortyFiveBridgeSplitRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLL ++ fortyFiveBridgeSplitRectNode_LLR

def fortyFiveBridgeSplitRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRLLL ++ fortyFiveBridgeSplitRects_LLRLLR

def fortyFiveBridgeSplitRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRLRL ++ fortyFiveBridgeSplitRects_LLRLRR

def fortyFiveBridgeSplitRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRLL ++ fortyFiveBridgeSplitRectNode_LRLR

def fortyFiveBridgeSplitRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRRLL ++ fortyFiveBridgeSplitRects_LLRRLR

def fortyFiveBridgeSplitRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRRRR ++ fortyFiveBridgeSplitRects_LRLLLL

def fortyFiveBridgeSplitRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRRRL ++ fortyFiveBridgeSplitRectNode_LRRRR

def fortyFiveBridgeSplitRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRRL ++ fortyFiveBridgeSplitRectNode_LRRR

def fortyFiveBridgeSplitRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRL ++ fortyFiveBridgeSplitRectNode_LRR

def fortyFiveBridgeSplitRectNode_L : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LL ++ fortyFiveBridgeSplitRectNode_LR

def fortyFiveBridgeSplitRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLLLR ++ fortyFiveBridgeSplitRects_LRLLRL

def fortyFiveBridgeSplitRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLLRR ++ fortyFiveBridgeSplitRects_LRLRLL

def fortyFiveBridgeSplitRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLLL ++ fortyFiveBridgeSplitRectNode_RLLR

def fortyFiveBridgeSplitRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLRLR ++ fortyFiveBridgeSplitRects_LRLRRL

def fortyFiveBridgeSplitRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRLLL ++ fortyFiveBridgeSplitRects_LRRLLR

def fortyFiveBridgeSplitRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLRRR ++ fortyFiveBridgeSplitRectNode_RLRRR

def fortyFiveBridgeSplitRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLRL ++ fortyFiveBridgeSplitRectNode_RLRR

def fortyFiveBridgeSplitRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLL ++ fortyFiveBridgeSplitRectNode_RLR

def fortyFiveBridgeSplitRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRLRL ++ fortyFiveBridgeSplitRects_LRRLRR

def fortyFiveBridgeSplitRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRRLL ++ fortyFiveBridgeSplitRects_LRRRLR

def fortyFiveBridgeSplitRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RRLL ++ fortyFiveBridgeSplitRectNode_RRLR

def fortyFiveBridgeSplitRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRRRL ++ fortyFiveBridgeSplitRects_LRRRRR

def fortyFiveBridgeSplitRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_RLLLLR ++ fortyFiveBridgeSplitRects_RLLLRL

def fortyFiveBridgeSplitRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_RLLLLL ++ fortyFiveBridgeSplitRectNode_RRRRR

def fortyFiveBridgeSplitRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RRRL ++ fortyFiveBridgeSplitRectNode_RRRR

def fortyFiveBridgeSplitRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RRL ++ fortyFiveBridgeSplitRectNode_RRR

def fortyFiveBridgeSplitRectNode_R : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RL ++ fortyFiveBridgeSplitRectNode_RR

def fortyFiveBridgeSplitAllTileRects : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_L ++ fortyFiveBridgeSplitRectNode_R

theorem fortyFiveBridgeSplit_sz_cov_ok :
    checkRangeCovers 76 0 fortyFiveBridgeSplitSizeChunks = true := by
  decide +kernel

theorem fortyFiveBridgeSplit_sz_batch_ok :
    checkProductSizesBatch 818 107 76 quadragesimalWideSizes quinticPowerSizes
      fortyFiveBridgeSplitSizes fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSizeChunks = true := by
  decide +kernel

theorem fortyFiveBridgeSplit_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem fortyFiveBridgeSplit_symm_cov_ok :
    checkSymmBlocksCover 76 fortyFiveBridgeSplitAllSymmBlocks = true := by
  decide +kernel

theorem fortyFiveBridgeSplit_cov_ok :
    checkTileListCovers 76 fortyFiveBridgeSplitAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
