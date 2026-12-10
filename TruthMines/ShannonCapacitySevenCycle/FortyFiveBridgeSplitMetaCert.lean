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

def fortyFiveBridgeSplitRects_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 8, 0, 8), (0, 16, 8, 8), (0, 24, 16, 8)]

def fortyFiveBridgeSplitRects_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 28, 24, 4)]

def fortyFiveBridgeSplitRects_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 29, 28, 1)]

def fortyFiveBridgeSplitRects_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 30, 29, 1)]

def fortyFiveBridgeSplitRects_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 31, 30, 1)]

def fortyFiveBridgeSplitRects_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 31, 31, 1)]

def fortyFiveBridgeSplitRects_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(31, 1, 31, 1)]

def fortyFiveBridgeSplitRects_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 31, 32, 1)]

def fortyFiveBridgeSplitRects_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(31, 2, 32, 1)]

def fortyFiveBridgeSplitRects_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 34, 33, 1)]

def fortyFiveBridgeSplitRects_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 34, 1)]

def fortyFiveBridgeSplitRects_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(32, 3, 34, 1)]

def fortyFiveBridgeSplitRects_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 36, 35, 1)]

def fortyFiveBridgeSplitRects_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 37, 36, 1)]

def fortyFiveBridgeSplitRects_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 38, 37, 1)]

def fortyFiveBridgeSplitRects_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 31, 38, 1)]

def fortyFiveBridgeSplitRects_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(31, 7, 38, 1)]

def fortyFiveBridgeSplitRects_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(38, 1, 38, 1)]

def fortyFiveBridgeSplitRects_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 33, 39, 1)]

def fortyFiveBridgeSplitRects_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(33, 7, 39, 1)]

def fortyFiveBridgeSplitRects_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 41, 40, 1)]

def fortyFiveBridgeSplitRects_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 42, 41, 1)]

def fortyFiveBridgeSplitRects_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 33, 42, 1)]

def fortyFiveBridgeSplitRects_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(33, 9, 42, 1)]

def fortyFiveBridgeSplitRects_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(42, 1, 42, 1)]

def fortyFiveBridgeSplitRects_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 44, 43, 1)]

def fortyFiveBridgeSplitRects_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 45, 44, 1)]

def fortyFiveBridgeSplitRects_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 46, 45, 1)]

def fortyFiveBridgeSplitRects_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 47, 46, 1)]

def fortyFiveBridgeSplitRects_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 48, 47, 1)]

def fortyFiveBridgeSplitRects_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 49, 48, 1)]

def fortyFiveBridgeSplitRects_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 50, 49, 1)]

def fortyFiveBridgeSplitRects_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 45, 50, 2)]

def fortyFiveBridgeSplitRects_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(45, 7, 50, 2)]

def fortyFiveBridgeSplitRects_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 46, 52, 2)]

def fortyFiveBridgeSplitRects_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(46, 8, 52, 2)]

def fortyFiveBridgeSplitRects_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 46, 54, 2)]

def fortyFiveBridgeSplitRects_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(46, 10, 54, 2)]

def fortyFiveBridgeSplitRects_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 54, 56, 1)]

def fortyFiveBridgeSplitRects_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(54, 3, 56, 1)]

def fortyFiveBridgeSplitRects_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 48, 57, 1)]

def fortyFiveBridgeSplitRects_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(48, 10, 57, 1)]

def fortyFiveBridgeSplitRects_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 48, 58, 1)]

def fortyFiveBridgeSplitRects_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(48, 11, 58, 1)]

def fortyFiveBridgeSplitRects_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 46, 59, 1)]

def fortyFiveBridgeSplitRects_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(46, 14, 59, 1)]

def fortyFiveBridgeSplitRects_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 59, 60, 1)]

def fortyFiveBridgeSplitRects_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(59, 2, 60, 1)]

def fortyFiveBridgeSplitRects_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 60, 61, 1)]

def fortyFiveBridgeSplitRects_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(60, 2, 61, 1)]

def fortyFiveBridgeSplitRects_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 60, 62, 1)]

def fortyFiveBridgeSplitRects_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(60, 3, 62, 1)]

def fortyFiveBridgeSplitRects_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 61, 63, 1)]

def fortyFiveBridgeSplitRects_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(61, 3, 63, 1)]

def fortyFiveBridgeSplitRects_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 56, 64, 1)]

def fortyFiveBridgeSplitRects_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(56, 9, 64, 1)]

def fortyFiveBridgeSplitRects_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 53, 65, 1)]

def fortyFiveBridgeSplitRects_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(53, 13, 65, 1)]

def fortyFiveBridgeSplitRects_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 53, 66, 1)]

def fortyFiveBridgeSplitRects_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(53, 14, 66, 1)]

def fortyFiveBridgeSplitRects_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 49, 67, 1)]

def fortyFiveBridgeSplitRects_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(49, 19, 67, 1)]

def fortyFiveBridgeSplitRects_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 56, 68, 1)]

def fortyFiveBridgeSplitRects_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(56, 13, 68, 1)]

def fortyFiveBridgeSplitRects_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 57, 69, 1)]

def fortyFiveBridgeSplitRects_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(57, 13, 69, 1)]

def fortyFiveBridgeSplitRects_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 45, 70, 2)]

def fortyFiveBridgeSplitRects_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(45, 19, 70, 2)]

def fortyFiveBridgeSplitRects_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(64, 8, 70, 2), (0, 76, 72, 4)]

def fortyFiveBridgeSplitRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLLLLL ++ fortyFiveBridgeSplitRects_LLLLLLR

def fortyFiveBridgeSplitRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLLLRL ++ fortyFiveBridgeSplitRects_LLLLLRR

def fortyFiveBridgeSplitRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLLLL ++ fortyFiveBridgeSplitRectNode_LLLLR

def fortyFiveBridgeSplitRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLLRLL ++ fortyFiveBridgeSplitRects_LLLLRLR

def fortyFiveBridgeSplitRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLLRRL ++ fortyFiveBridgeSplitRects_LLLLRRR

def fortyFiveBridgeSplitRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLLRL ++ fortyFiveBridgeSplitRectNode_LLLRR

def fortyFiveBridgeSplitRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLLL ++ fortyFiveBridgeSplitRectNode_LLLR

def fortyFiveBridgeSplitRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLRLLL ++ fortyFiveBridgeSplitRects_LLLRLLR

def fortyFiveBridgeSplitRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLRLRL ++ fortyFiveBridgeSplitRects_LLLRLRR

def fortyFiveBridgeSplitRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLRLL ++ fortyFiveBridgeSplitRectNode_LLRLR

def fortyFiveBridgeSplitRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLRRLL ++ fortyFiveBridgeSplitRects_LLLRRLR

def fortyFiveBridgeSplitRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLRRRR ++ fortyFiveBridgeSplitRects_LLRLLLL

def fortyFiveBridgeSplitRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLLRRRL ++ fortyFiveBridgeSplitRectNode_LLRRRR

def fortyFiveBridgeSplitRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLRRL ++ fortyFiveBridgeSplitRectNode_LLRRR

def fortyFiveBridgeSplitRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLRL ++ fortyFiveBridgeSplitRectNode_LLRR

def fortyFiveBridgeSplitRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LLL ++ fortyFiveBridgeSplitRectNode_LLR

def fortyFiveBridgeSplitRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRLLLR ++ fortyFiveBridgeSplitRects_LLRLLRL

def fortyFiveBridgeSplitRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRLLRR ++ fortyFiveBridgeSplitRects_LLRLRLL

def fortyFiveBridgeSplitRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRLLL ++ fortyFiveBridgeSplitRectNode_LRLLR

def fortyFiveBridgeSplitRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRLRLR ++ fortyFiveBridgeSplitRects_LLRLRRL

def fortyFiveBridgeSplitRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRLRRR ++ fortyFiveBridgeSplitRects_LLRRLLL

def fortyFiveBridgeSplitRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRLRL ++ fortyFiveBridgeSplitRectNode_LRLRR

def fortyFiveBridgeSplitRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRLL ++ fortyFiveBridgeSplitRectNode_LRLR

def fortyFiveBridgeSplitRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRRLLR ++ fortyFiveBridgeSplitRects_LLRRLRL

def fortyFiveBridgeSplitRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRRLRR ++ fortyFiveBridgeSplitRects_LLRRRLL

def fortyFiveBridgeSplitRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRRLL ++ fortyFiveBridgeSplitRectNode_LRRLR

def fortyFiveBridgeSplitRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRRRLR ++ fortyFiveBridgeSplitRects_LLRRRRL

def fortyFiveBridgeSplitRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLLLLL ++ fortyFiveBridgeSplitRects_LRLLLLR

def fortyFiveBridgeSplitRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LLRRRRR ++ fortyFiveBridgeSplitRectNode_LRRRRR

def fortyFiveBridgeSplitRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRRRL ++ fortyFiveBridgeSplitRectNode_LRRRR

def fortyFiveBridgeSplitRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRRL ++ fortyFiveBridgeSplitRectNode_LRRR

def fortyFiveBridgeSplitRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LRL ++ fortyFiveBridgeSplitRectNode_LRR

def fortyFiveBridgeSplitRectNode_L : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_LL ++ fortyFiveBridgeSplitRectNode_LR

def fortyFiveBridgeSplitRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLLLRL ++ fortyFiveBridgeSplitRects_LRLLLRR

def fortyFiveBridgeSplitRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLLRLL ++ fortyFiveBridgeSplitRects_LRLLRLR

def fortyFiveBridgeSplitRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLLLL ++ fortyFiveBridgeSplitRectNode_RLLLR

def fortyFiveBridgeSplitRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLLRRL ++ fortyFiveBridgeSplitRects_LRLLRRR

def fortyFiveBridgeSplitRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLRLLL ++ fortyFiveBridgeSplitRects_LRLRLLR

def fortyFiveBridgeSplitRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLLRL ++ fortyFiveBridgeSplitRectNode_RLLRR

def fortyFiveBridgeSplitRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLLL ++ fortyFiveBridgeSplitRectNode_RLLR

def fortyFiveBridgeSplitRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLRLRL ++ fortyFiveBridgeSplitRects_LRLRLRR

def fortyFiveBridgeSplitRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLRRLL ++ fortyFiveBridgeSplitRects_LRLRRLR

def fortyFiveBridgeSplitRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLRLL ++ fortyFiveBridgeSplitRectNode_RLRLR

def fortyFiveBridgeSplitRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRLRRRL ++ fortyFiveBridgeSplitRects_LRLRRRR

def fortyFiveBridgeSplitRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRLLLR ++ fortyFiveBridgeSplitRects_LRRLLRL

def fortyFiveBridgeSplitRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRLLLL ++ fortyFiveBridgeSplitRectNode_RLRRRR

def fortyFiveBridgeSplitRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLRRL ++ fortyFiveBridgeSplitRectNode_RLRRR

def fortyFiveBridgeSplitRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLRL ++ fortyFiveBridgeSplitRectNode_RLRR

def fortyFiveBridgeSplitRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RLL ++ fortyFiveBridgeSplitRectNode_RLR

def fortyFiveBridgeSplitRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRLLRR ++ fortyFiveBridgeSplitRects_LRRLRLL

def fortyFiveBridgeSplitRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRLRLR ++ fortyFiveBridgeSplitRects_LRRLRRL

def fortyFiveBridgeSplitRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RRLLL ++ fortyFiveBridgeSplitRectNode_RRLLR

def fortyFiveBridgeSplitRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRLRRR ++ fortyFiveBridgeSplitRects_LRRRLLL

def fortyFiveBridgeSplitRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRRLRL ++ fortyFiveBridgeSplitRects_LRRRLRR

def fortyFiveBridgeSplitRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRRLLR ++ fortyFiveBridgeSplitRectNode_RRLRRR

def fortyFiveBridgeSplitRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RRLRL ++ fortyFiveBridgeSplitRectNode_RRLRR

def fortyFiveBridgeSplitRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RRLL ++ fortyFiveBridgeSplitRectNode_RRLR

def fortyFiveBridgeSplitRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRRRLL ++ fortyFiveBridgeSplitRects_LRRRRLR

def fortyFiveBridgeSplitRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_LRRRRRL ++ fortyFiveBridgeSplitRects_LRRRRRR

def fortyFiveBridgeSplitRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RRRLL ++ fortyFiveBridgeSplitRectNode_RRRLR

def fortyFiveBridgeSplitRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_RLLLLLL ++ fortyFiveBridgeSplitRects_RLLLLLR

def fortyFiveBridgeSplitRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_RLLLLRR ++ fortyFiveBridgeSplitRects_RLLLRLL

def fortyFiveBridgeSplitRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRects_RLLLLRL ++ fortyFiveBridgeSplitRectNode_RRRRRR

def fortyFiveBridgeSplitRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveBridgeSplitRectNode_RRRRL ++ fortyFiveBridgeSplitRectNode_RRRRR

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

theorem fortyFiveBridgeSplit_symm_cov_ok :
    checkSymmBlocksCover 76 fortyFiveBridgeSplitAllSymmBlocks = true := by
  decide +kernel

theorem fortyFiveBridgeSplit_cov_ok :
    checkTileListCovers 76 fortyFiveBridgeSplitAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
