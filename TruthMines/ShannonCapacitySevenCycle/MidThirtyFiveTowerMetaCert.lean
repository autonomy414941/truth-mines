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
  [(0, 64, 32, 32)]

def midThirtyFiveTowerRects_LLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 64, 64)]

def midThirtyFiveTowerRects_LLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32)]

def midThirtyFiveTowerRects_LLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 165, 160, 32)]

def midThirtyFiveTowerRects_LLRLR : List (Nat × Nat × Nat × Nat) :=
  [(165, 27, 160, 32)]

def midThirtyFiveTowerRects_LLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 208, 192, 16)]

def midThirtyFiveTowerRects_LLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 224, 208, 16)]

def midThirtyFiveTowerRects_LRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 240, 224, 16)]

def midThirtyFiveTowerRects_LRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 256, 240, 16)]

def midThirtyFiveTowerRects_LRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 248, 256, 32)]

def midThirtyFiveTowerRects_LRLRR : List (Nat × Nat × Nat × Nat) :=
  [(248, 40, 256, 32)]

def midThirtyFiveTowerRects_LRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 263, 288, 32)]

def midThirtyFiveTowerRects_LRRLR : List (Nat × Nat × Nat × Nat) :=
  [(263, 57, 288, 32)]

def midThirtyFiveTowerRects_LRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 218, 320, 64)]

def midThirtyFiveTowerRects_LRRRR : List (Nat × Nat × Nat × Nat) :=
  [(218, 156, 320, 64)]

def midThirtyFiveTowerRects_RLLLL : List (Nat × Nat × Nat × Nat) :=
  [(374, 10, 320, 64), (0, 386, 384, 2)]

def midThirtyFiveTowerRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLLLL ++ midThirtyFiveTowerRects_LLLLR

def midThirtyFiveTowerRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLLRL ++ midThirtyFiveTowerRects_LLLRR

def midThirtyFiveTowerRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_LLL ++ midThirtyFiveTowerRectNode_LLR

def midThirtyFiveTowerRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLRLL ++ midThirtyFiveTowerRects_LLRLR

def midThirtyFiveTowerRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LLRRL ++ midThirtyFiveTowerRects_LLRRR

def midThirtyFiveTowerRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_LRL ++ midThirtyFiveTowerRectNode_LRR

def midThirtyFiveTowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_LL ++ midThirtyFiveTowerRectNode_LR

def midThirtyFiveTowerRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRLLL ++ midThirtyFiveTowerRects_LRLLR

def midThirtyFiveTowerRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRLRL ++ midThirtyFiveTowerRects_LRLRR

def midThirtyFiveTowerRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRectNode_RLL ++ midThirtyFiveTowerRectNode_RLR

def midThirtyFiveTowerRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRRLL ++ midThirtyFiveTowerRects_LRRLR

def midThirtyFiveTowerRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRRRR ++ midThirtyFiveTowerRects_RLLLL

def midThirtyFiveTowerRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  midThirtyFiveTowerRects_LRRRL ++ midThirtyFiveTowerRectNode_RRRR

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

theorem midThirtyFiveTower_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem midThirtyFiveTower_symm_cov_ok :
    checkSymmBlocksCover 386 midThirtyFiveTowerAllSymmBlocks = true := by
  decide +kernel

theorem midThirtyFiveTower_cov_ok :
    checkTileListCovers 386 midThirtyFiveTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
