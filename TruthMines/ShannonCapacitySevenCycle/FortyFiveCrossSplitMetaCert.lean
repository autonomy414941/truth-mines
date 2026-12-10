import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.FortyFiveCrossSplitData
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def fortyFiveCrossSplitSizeChunks : List (Nat × Nat) := [(0, 64)]

def fortyFiveCrossSplitSymmBlocks_Root : List (Nat × Nat) :=
  [(0, 0)]

def fortyFiveCrossSplitAllSymmBlocks : List (Nat × Nat) := fortyFiveCrossSplitSymmBlocks_Root

def fortyFiveCrossSplitRects_LLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 8, 0, 8), (0, 9, 8, 1)]

def fortyFiveCrossSplitRects_LLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 9, 1)]

def fortyFiveCrossSplitRects_LLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 9, 10, 1), (9, 1, 10, 1), (10, 1, 10, 1), (0, 9, 11, 1), (9, 1, 11, 1), (10, 1, 11, 1), (11, 1, 11, 1), (0, 9, 12, 1), (9, 1, 12, 1), (10, 1, 12, 1), (11, 1, 12, 1), (12, 1, 12, 1)]

def fortyFiveCrossSplitRects_LLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 11, 13, 1)]

def fortyFiveCrossSplitRects_LLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(11, 2, 13, 1)]

def fortyFiveCrossSplitRects_LLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(13, 1, 13, 1)]

def fortyFiveCrossSplitRects_LLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 11, 14, 1)]

def fortyFiveCrossSplitRects_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 14, 1)]

def fortyFiveCrossSplitRects_LLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 14, 1)]

def fortyFiveCrossSplitRects_LLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(14, 1, 14, 1), (0, 10, 15, 1)]

def fortyFiveCrossSplitRects_LLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 15, 1)]

def fortyFiveCrossSplitRects_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 15, 1)]

def fortyFiveCrossSplitRects_LLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 15, 1)]

def fortyFiveCrossSplitRects_LLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(14, 2, 15, 1)]

def fortyFiveCrossSplitRects_LLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 16, 1)]

def fortyFiveCrossSplitRects_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 16, 1)]

def fortyFiveCrossSplitRects_LLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 16, 1)]

def fortyFiveCrossSplitRects_LLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(12, 3, 16, 1)]

def fortyFiveCrossSplitRects_LLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(15, 2, 16, 1)]

def fortyFiveCrossSplitRects_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 17, 1)]

def fortyFiveCrossSplitRects_LLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 17, 1)]

def fortyFiveCrossSplitRects_LLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 17, 1)]

def fortyFiveCrossSplitRects_LLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(12, 1, 17, 1)]

def fortyFiveCrossSplitRects_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(13, 3, 17, 1)]

def fortyFiveCrossSplitRects_LLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(16, 2, 17, 1)]

def fortyFiveCrossSplitRects_LLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 11, 18, 1)]

def fortyFiveCrossSplitRects_LLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 18, 1)]

def fortyFiveCrossSplitRects_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(12, 3, 18, 1)]

def fortyFiveCrossSplitRects_LLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(15, 4, 18, 1)]

def fortyFiveCrossSplitRects_LLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 19, 1)]

def fortyFiveCrossSplitRects_LLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 19, 1)]

def fortyFiveCrossSplitRects_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 19, 1)]

def fortyFiveCrossSplitRects_LLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(12, 3, 19, 1)]

def fortyFiveCrossSplitRects_LLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(15, 3, 19, 1)]

def fortyFiveCrossSplitRects_LLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(18, 2, 19, 1)]

def fortyFiveCrossSplitRects_LLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 20, 1)]

def fortyFiveCrossSplitRects_LLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 20, 1)]

def fortyFiveCrossSplitRects_LLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 20, 1)]

def fortyFiveCrossSplitRects_LLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 20, 1)]

def fortyFiveCrossSplitRects_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(14, 3, 20, 1)]

def fortyFiveCrossSplitRects_LLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(17, 3, 20, 1)]

def fortyFiveCrossSplitRects_LLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 20, 1), (0, 10, 21, 1)]

def fortyFiveCrossSplitRects_LLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 21, 1)]

def fortyFiveCrossSplitRects_LLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(14, 3, 21, 1)]

def fortyFiveCrossSplitRects_LLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(17, 2, 21, 1)]

def fortyFiveCrossSplitRects_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(19, 3, 21, 1)]

def fortyFiveCrossSplitRects_LLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 22, 1)]

def fortyFiveCrossSplitRects_LLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 22, 1)]

def fortyFiveCrossSplitRects_LLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(14, 3, 22, 1)]

def fortyFiveCrossSplitRects_LLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(17, 3, 22, 1)]

def fortyFiveCrossSplitRects_LLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(20, 3, 22, 1)]

def fortyFiveCrossSplitRects_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 23, 1)]

def fortyFiveCrossSplitRects_LLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(12, 3, 23, 1)]

def fortyFiveCrossSplitRects_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(15, 2, 23, 1)]

def fortyFiveCrossSplitRects_LLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(17, 3, 23, 1)]

def fortyFiveCrossSplitRects_LLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(20, 3, 23, 1)]

def fortyFiveCrossSplitRects_LLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(23, 1, 23, 1), (0, 10, 24, 1)]

def fortyFiveCrossSplitRects_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 24, 1)]

def fortyFiveCrossSplitRects_LRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 24, 1)]

def fortyFiveCrossSplitRects_LRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 24, 1)]

def fortyFiveCrossSplitRects_LRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(14, 3, 24, 1)]

def fortyFiveCrossSplitRects_LRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(17, 2, 24, 1)]

def fortyFiveCrossSplitRects_LRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(19, 2, 24, 1)]

def fortyFiveCrossSplitRects_LRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(21, 2, 24, 1)]

def fortyFiveCrossSplitRects_LRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(23, 2, 24, 1)]

def fortyFiveCrossSplitRects_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 25, 1)]

def fortyFiveCrossSplitRects_LRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 25, 1)]

def fortyFiveCrossSplitRects_LRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 25, 1)]

def fortyFiveCrossSplitRects_LRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 25, 1)]

def fortyFiveCrossSplitRects_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(14, 2, 25, 1)]

def fortyFiveCrossSplitRects_LRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(16, 2, 25, 1)]

def fortyFiveCrossSplitRects_LRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(18, 3, 25, 1)]

def fortyFiveCrossSplitRects_LRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(21, 2, 25, 1)]

def fortyFiveCrossSplitRects_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(23, 2, 25, 1)]

def fortyFiveCrossSplitRects_LRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(25, 1, 25, 1), (0, 10, 26, 1)]

def fortyFiveCrossSplitRects_LRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 26, 1)]

def fortyFiveCrossSplitRects_LRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 26, 1)]

def fortyFiveCrossSplitRects_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 26, 1)]

def fortyFiveCrossSplitRects_LRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(14, 3, 26, 1)]

def fortyFiveCrossSplitRects_LRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(17, 2, 26, 1)]

def fortyFiveCrossSplitRects_LRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(19, 3, 26, 1)]

def fortyFiveCrossSplitRects_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(22, 2, 26, 1)]

def fortyFiveCrossSplitRects_LRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(24, 2, 26, 1)]

def fortyFiveCrossSplitRects_LRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(26, 1, 26, 1), (0, 10, 27, 1)]

def fortyFiveCrossSplitRects_LRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 27, 1)]

def fortyFiveCrossSplitRects_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 27, 1)]

def fortyFiveCrossSplitRects_LRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 27, 1)]

def fortyFiveCrossSplitRects_LRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(14, 3, 27, 1)]

def fortyFiveCrossSplitRects_LRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(17, 2, 27, 1)]

def fortyFiveCrossSplitRects_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(19, 3, 27, 1)]

def fortyFiveCrossSplitRects_LRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(22, 3, 27, 1)]

def fortyFiveCrossSplitRects_LRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(25, 3, 27, 1)]

def fortyFiveCrossSplitRects_LRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 11, 28, 4)]

def fortyFiveCrossSplitRects_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(11, 2, 28, 4)]

def fortyFiveCrossSplitRects_LRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(13, 4, 28, 4)]

def fortyFiveCrossSplitRects_LRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(17, 4, 28, 4)]

def fortyFiveCrossSplitRects_LRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(21, 4, 28, 4)]

def fortyFiveCrossSplitRects_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(25, 7, 28, 4), (0, 36, 32, 4), (0, 38, 36, 2)]

def fortyFiveCrossSplitRects_LRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 38, 1)]

def fortyFiveCrossSplitRects_LRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 39, 1), (39, 1, 39, 1)]

def fortyFiveCrossSplitRects_LRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 40, 1)]

def fortyFiveCrossSplitRects_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 40, 1), (40, 1, 40, 1), (0, 38, 41, 1)]

def fortyFiveCrossSplitRects_LRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(38, 1, 41, 1)]

def fortyFiveCrossSplitRects_LRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 41, 1), (40, 1, 41, 1), (41, 1, 41, 1), (0, 40, 42, 1)]

def fortyFiveCrossSplitRects_LRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(40, 2, 42, 1)]

def fortyFiveCrossSplitRects_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(42, 1, 42, 1)]

def fortyFiveCrossSplitRects_LRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 43, 1)]

def fortyFiveCrossSplitRects_LRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 43, 1)]

def fortyFiveCrossSplitRects_LRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(41, 3, 43, 1)]

def fortyFiveCrossSplitRects_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 44, 1)]

def fortyFiveCrossSplitRects_LRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 44, 1)]

def fortyFiveCrossSplitRects_LRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(41, 3, 44, 1)]

def fortyFiveCrossSplitRects_LRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(44, 1, 44, 1)]

def fortyFiveCrossSplitRects_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 45, 1)]

def fortyFiveCrossSplitRects_LRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 45, 1)]

def fortyFiveCrossSplitRects_LRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(41, 3, 45, 1)]

def fortyFiveCrossSplitRects_LRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(44, 2, 45, 1), (0, 39, 46, 1)]

def fortyFiveCrossSplitRects_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 46, 1)]

def fortyFiveCrossSplitRects_LRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 46, 1)]

def fortyFiveCrossSplitRects_LRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(41, 2, 46, 1)]

def fortyFiveCrossSplitRects_LRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(43, 3, 46, 1)]

def fortyFiveCrossSplitRects_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 46, 1)]

def fortyFiveCrossSplitRects_RLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 47, 1)]

def fortyFiveCrossSplitRects_RLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 47, 1)]

def fortyFiveCrossSplitRects_RLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(41, 4, 47, 1)]

def fortyFiveCrossSplitRects_RLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(45, 3, 47, 1)]

def fortyFiveCrossSplitRects_RLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 48, 1)]

def fortyFiveCrossSplitRects_RLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 48, 1)]

def fortyFiveCrossSplitRects_RLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(41, 3, 48, 1)]

def fortyFiveCrossSplitRects_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(44, 3, 48, 1)]

def fortyFiveCrossSplitRects_RLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(47, 2, 48, 1), (0, 39, 49, 1)]

def fortyFiveCrossSplitRects_RLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 49, 1)]

def fortyFiveCrossSplitRects_RLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 49, 1)]

def fortyFiveCrossSplitRects_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(41, 2, 49, 1)]

def fortyFiveCrossSplitRects_RLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(43, 3, 49, 1)]

def fortyFiveCrossSplitRects_RLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(46, 3, 49, 1)]

def fortyFiveCrossSplitRects_RLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 49, 1), (0, 39, 50, 1)]

def fortyFiveCrossSplitRects_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 50, 1)]

def fortyFiveCrossSplitRects_RLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 50, 1)]

def fortyFiveCrossSplitRects_RLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(41, 2, 50, 1)]

def fortyFiveCrossSplitRects_RLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(43, 3, 50, 1)]

def fortyFiveCrossSplitRects_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(46, 3, 50, 1)]

def fortyFiveCrossSplitRects_RLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(49, 2, 50, 1)]

def fortyFiveCrossSplitRects_RLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 51, 1)]

def fortyFiveCrossSplitRects_RLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 51, 1)]

def fortyFiveCrossSplitRects_RLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 51, 1)]

def fortyFiveCrossSplitRects_RLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(41, 3, 51, 1)]

def fortyFiveCrossSplitRects_RLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(44, 3, 51, 1)]

def fortyFiveCrossSplitRects_RLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(47, 3, 51, 1)]

def fortyFiveCrossSplitRects_RLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(50, 2, 51, 1)]

def fortyFiveCrossSplitRects_RLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 52, 1)]

def fortyFiveCrossSplitRects_RLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 52, 1)]

def fortyFiveCrossSplitRects_RLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 52, 1)]

def fortyFiveCrossSplitRects_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(41, 3, 52, 1)]

def fortyFiveCrossSplitRects_RLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(44, 3, 52, 1)]

def fortyFiveCrossSplitRects_RLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(47, 3, 52, 1)]

def fortyFiveCrossSplitRects_RLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 3, 52, 1)]

def fortyFiveCrossSplitRects_RLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 53, 1)]

def fortyFiveCrossSplitRects_RLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 53, 1)]

def fortyFiveCrossSplitRects_RLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 53, 1)]

def fortyFiveCrossSplitRects_RLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(41, 2, 53, 1)]

def fortyFiveCrossSplitRects_RLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(43, 3, 53, 1)]

def fortyFiveCrossSplitRects_RLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(46, 3, 53, 1)]

def fortyFiveCrossSplitRects_RLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(49, 2, 53, 1)]

def fortyFiveCrossSplitRects_RLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(51, 3, 53, 1)]

def fortyFiveCrossSplitRects_RLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 54, 1)]

def fortyFiveCrossSplitRects_RLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 54, 1)]

def fortyFiveCrossSplitRects_RLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 54, 1)]

def fortyFiveCrossSplitRects_RLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(41, 2, 54, 1)]

def fortyFiveCrossSplitRects_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(43, 3, 54, 1)]

def fortyFiveCrossSplitRects_RLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(46, 2, 54, 1)]

def fortyFiveCrossSplitRects_RLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(48, 2, 54, 1)]

def fortyFiveCrossSplitRects_RLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 2, 54, 1)]

def fortyFiveCrossSplitRects_RLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(52, 2, 54, 1)]

def fortyFiveCrossSplitRects_RLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(54, 1, 54, 1), (0, 39, 55, 1)]

def fortyFiveCrossSplitRects_RLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 55, 1)]

def fortyFiveCrossSplitRects_RLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 55, 1)]

def fortyFiveCrossSplitRects_RLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(41, 2, 55, 1)]

def fortyFiveCrossSplitRects_RLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(43, 3, 55, 1)]

def fortyFiveCrossSplitRects_RLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(46, 3, 55, 1)]

def fortyFiveCrossSplitRects_RLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(49, 3, 55, 1)]

def fortyFiveCrossSplitRects_RLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(52, 2, 55, 1)]

def fortyFiveCrossSplitRects_RLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(54, 2, 55, 1)]

def fortyFiveCrossSplitRects_RLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 56, 1)]

def fortyFiveCrossSplitRects_RLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 56, 1)]

def fortyFiveCrossSplitRects_RRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(41, 2, 56, 1)]

def fortyFiveCrossSplitRects_RRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(43, 3, 56, 1)]

def fortyFiveCrossSplitRects_RRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(46, 3, 56, 1)]

def fortyFiveCrossSplitRects_RRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(49, 3, 56, 1)]

def fortyFiveCrossSplitRects_RRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(52, 3, 56, 1)]

def fortyFiveCrossSplitRects_RRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(55, 2, 56, 1)]

def fortyFiveCrossSplitRects_RRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 57, 1)]

def fortyFiveCrossSplitRects_RRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(40, 2, 57, 1)]

def fortyFiveCrossSplitRects_RRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(42, 4, 57, 1)]

def fortyFiveCrossSplitRects_RRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(46, 4, 57, 1)]

def fortyFiveCrossSplitRects_RRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 4, 57, 1)]

def fortyFiveCrossSplitRects_RRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(54, 4, 57, 1), (0, 60, 58, 2), (0, 64, 60, 4)]

def fortyFiveCrossSplitRectNode_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLLLR ++ fortyFiveCrossSplitRects_LLLLLLRL

def fortyFiveCrossSplitRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLLLL ++ fortyFiveCrossSplitRectNode_LLLLLLR

def fortyFiveCrossSplitRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLRLL ++ fortyFiveCrossSplitRects_LLLLLRLR

def fortyFiveCrossSplitRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLLRR ++ fortyFiveCrossSplitRectNode_LLLLLRR

def fortyFiveCrossSplitRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLLL ++ fortyFiveCrossSplitRectNode_LLLLLR

def fortyFiveCrossSplitRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLRRR ++ fortyFiveCrossSplitRects_LLLLRLLL

def fortyFiveCrossSplitRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLRRL ++ fortyFiveCrossSplitRectNode_LLLLRLR

def fortyFiveCrossSplitRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRLRL ++ fortyFiveCrossSplitRects_LLLLRLRR

def fortyFiveCrossSplitRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRLLR ++ fortyFiveCrossSplitRectNode_LLLLRRR

def fortyFiveCrossSplitRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLRL ++ fortyFiveCrossSplitRectNode_LLLLRR

def fortyFiveCrossSplitRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLL ++ fortyFiveCrossSplitRectNode_LLLLR

def fortyFiveCrossSplitRectNode_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRRLR ++ fortyFiveCrossSplitRects_LLLLRRRL

def fortyFiveCrossSplitRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRRLL ++ fortyFiveCrossSplitRectNode_LLLRLLR

def fortyFiveCrossSplitRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLLLL ++ fortyFiveCrossSplitRects_LLLRLLLR

def fortyFiveCrossSplitRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRRRR ++ fortyFiveCrossSplitRectNode_LLLRLRR

def fortyFiveCrossSplitRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRLL ++ fortyFiveCrossSplitRectNode_LLLRLR

def fortyFiveCrossSplitRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLLRR ++ fortyFiveCrossSplitRects_LLLRLRLL

def fortyFiveCrossSplitRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLLRL ++ fortyFiveCrossSplitRectNode_LLLRRLR

def fortyFiveCrossSplitRectNode_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLRLR ++ fortyFiveCrossSplitRects_LLLRLRRL

def fortyFiveCrossSplitRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLRRR ++ fortyFiveCrossSplitRects_LLLRRLLL

def fortyFiveCrossSplitRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRRRL ++ fortyFiveCrossSplitRectNode_LLLRRRR

def fortyFiveCrossSplitRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRRL ++ fortyFiveCrossSplitRectNode_LLLRRR

def fortyFiveCrossSplitRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRL ++ fortyFiveCrossSplitRectNode_LLLRR

def fortyFiveCrossSplitRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLL ++ fortyFiveCrossSplitRectNode_LLLR

def fortyFiveCrossSplitRectNode_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRLRL ++ fortyFiveCrossSplitRects_LLLRRLRR

def fortyFiveCrossSplitRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRLLR ++ fortyFiveCrossSplitRectNode_LLRLLLR

def fortyFiveCrossSplitRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRRLR ++ fortyFiveCrossSplitRects_LLLRRRRL

def fortyFiveCrossSplitRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRRLL ++ fortyFiveCrossSplitRectNode_LLRLLRR

def fortyFiveCrossSplitRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLLL ++ fortyFiveCrossSplitRectNode_LLRLLR

def fortyFiveCrossSplitRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLLLL ++ fortyFiveCrossSplitRects_LLRLLLLR

def fortyFiveCrossSplitRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRRRR ++ fortyFiveCrossSplitRectNode_LLRLRLR

def fortyFiveCrossSplitRectNode_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLLRL ++ fortyFiveCrossSplitRects_LLRLLLRR

def fortyFiveCrossSplitRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLRLL ++ fortyFiveCrossSplitRects_LLRLLRLR

def fortyFiveCrossSplitRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLRRL ++ fortyFiveCrossSplitRectNode_LLRLRRR

def fortyFiveCrossSplitRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLRL ++ fortyFiveCrossSplitRectNode_LLRLRR

def fortyFiveCrossSplitRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLL ++ fortyFiveCrossSplitRectNode_LLRLR

def fortyFiveCrossSplitRectNode_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLRRR ++ fortyFiveCrossSplitRects_LLRLRLLL

def fortyFiveCrossSplitRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLRRL ++ fortyFiveCrossSplitRectNode_LLRRLLR

def fortyFiveCrossSplitRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRLRL ++ fortyFiveCrossSplitRects_LLRLRLRR

def fortyFiveCrossSplitRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRLLR ++ fortyFiveCrossSplitRectNode_LLRRLRR

def fortyFiveCrossSplitRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRRLL ++ fortyFiveCrossSplitRectNode_LLRRLR

def fortyFiveCrossSplitRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRRLR ++ fortyFiveCrossSplitRects_LLRLRRRL

def fortyFiveCrossSplitRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRRLL ++ fortyFiveCrossSplitRectNode_LLRRRLR

def fortyFiveCrossSplitRectNode_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRRRR ++ fortyFiveCrossSplitRects_LLRRLLLL

def fortyFiveCrossSplitRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLLLR ++ fortyFiveCrossSplitRects_LLRRLLRL

def fortyFiveCrossSplitRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRRRRL ++ fortyFiveCrossSplitRectNode_LLRRRRR

def fortyFiveCrossSplitRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRRRL ++ fortyFiveCrossSplitRectNode_LLRRRR

def fortyFiveCrossSplitRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRRL ++ fortyFiveCrossSplitRectNode_LLRRR

def fortyFiveCrossSplitRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRL ++ fortyFiveCrossSplitRectNode_LLRR

def fortyFiveCrossSplitRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLL ++ fortyFiveCrossSplitRectNode_LLR

def fortyFiveCrossSplitRectNode_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLRLL ++ fortyFiveCrossSplitRects_LLRRLRLR

def fortyFiveCrossSplitRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLLRR ++ fortyFiveCrossSplitRectNode_LRLLLLR

def fortyFiveCrossSplitRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLRRR ++ fortyFiveCrossSplitRects_LLRRRLLL

def fortyFiveCrossSplitRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLRRL ++ fortyFiveCrossSplitRectNode_LRLLLRR

def fortyFiveCrossSplitRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLLL ++ fortyFiveCrossSplitRectNode_LRLLLR

def fortyFiveCrossSplitRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRLRL ++ fortyFiveCrossSplitRects_LLRRRLRR

def fortyFiveCrossSplitRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRLLR ++ fortyFiveCrossSplitRectNode_LRLLRLR

def fortyFiveCrossSplitRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRRLR ++ fortyFiveCrossSplitRects_LLRRRRRL

def fortyFiveCrossSplitRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRRLL ++ fortyFiveCrossSplitRectNode_LRLLRRR

def fortyFiveCrossSplitRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLRL ++ fortyFiveCrossSplitRectNode_LRLLRR

def fortyFiveCrossSplitRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLL ++ fortyFiveCrossSplitRectNode_LRLLR

def fortyFiveCrossSplitRectNode_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLLLL ++ fortyFiveCrossSplitRects_LRLLLLLR

def fortyFiveCrossSplitRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRRRR ++ fortyFiveCrossSplitRectNode_LRLRLLR

def fortyFiveCrossSplitRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLLRR ++ fortyFiveCrossSplitRects_LRLLLRLL

def fortyFiveCrossSplitRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLLRL ++ fortyFiveCrossSplitRectNode_LRLRLRR

def fortyFiveCrossSplitRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRLL ++ fortyFiveCrossSplitRectNode_LRLRLR

def fortyFiveCrossSplitRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLRRL ++ fortyFiveCrossSplitRects_LRLLLRRR

def fortyFiveCrossSplitRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLRLR ++ fortyFiveCrossSplitRectNode_LRLRRLR

def fortyFiveCrossSplitRectNode_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRLLL ++ fortyFiveCrossSplitRects_LRLLRLLR

def fortyFiveCrossSplitRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRLRL ++ fortyFiveCrossSplitRects_LRLLRLRR

def fortyFiveCrossSplitRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRRRL ++ fortyFiveCrossSplitRectNode_LRLRRRR

def fortyFiveCrossSplitRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRRL ++ fortyFiveCrossSplitRectNode_LRLRRR

def fortyFiveCrossSplitRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRL ++ fortyFiveCrossSplitRectNode_LRLRR

def fortyFiveCrossSplitRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLL ++ fortyFiveCrossSplitRectNode_LRLR

def fortyFiveCrossSplitRectNode_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRRLR ++ fortyFiveCrossSplitRects_LRLLRRRL

def fortyFiveCrossSplitRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRRLL ++ fortyFiveCrossSplitRectNode_LRRLLLR

def fortyFiveCrossSplitRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLLLL ++ fortyFiveCrossSplitRects_LRLRLLLR

def fortyFiveCrossSplitRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRRRR ++ fortyFiveCrossSplitRectNode_LRRLLRR

def fortyFiveCrossSplitRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLLL ++ fortyFiveCrossSplitRectNode_LRRLLR

def fortyFiveCrossSplitRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLLRR ++ fortyFiveCrossSplitRects_LRLRLRLL

def fortyFiveCrossSplitRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLLRL ++ fortyFiveCrossSplitRectNode_LRRLRLR

def fortyFiveCrossSplitRectNode_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLRLR ++ fortyFiveCrossSplitRects_LRLRLRRL

def fortyFiveCrossSplitRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLRRR ++ fortyFiveCrossSplitRects_LRLRRLLL

def fortyFiveCrossSplitRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLRRL ++ fortyFiveCrossSplitRectNode_LRRLRRR

def fortyFiveCrossSplitRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLRL ++ fortyFiveCrossSplitRectNode_LRRLRR

def fortyFiveCrossSplitRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLL ++ fortyFiveCrossSplitRectNode_LRRLR

def fortyFiveCrossSplitRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRLRL ++ fortyFiveCrossSplitRects_LRLRRLRR

def fortyFiveCrossSplitRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRLLR ++ fortyFiveCrossSplitRectNode_LRRRLLR

def fortyFiveCrossSplitRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRRLR ++ fortyFiveCrossSplitRects_LRLRRRRL

def fortyFiveCrossSplitRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRRLL ++ fortyFiveCrossSplitRectNode_LRRRLRR

def fortyFiveCrossSplitRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRRLL ++ fortyFiveCrossSplitRectNode_LRRRLR

def fortyFiveCrossSplitRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLLLL ++ fortyFiveCrossSplitRects_LRRLLLLR

def fortyFiveCrossSplitRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRRRR ++ fortyFiveCrossSplitRectNode_LRRRRLR

def fortyFiveCrossSplitRectNode_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLLRL ++ fortyFiveCrossSplitRects_LRRLLLRR

def fortyFiveCrossSplitRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLRLL ++ fortyFiveCrossSplitRects_LRRLLRLR

def fortyFiveCrossSplitRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRRRRL ++ fortyFiveCrossSplitRectNode_LRRRRRR

def fortyFiveCrossSplitRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRRRL ++ fortyFiveCrossSplitRectNode_LRRRRR

def fortyFiveCrossSplitRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRRL ++ fortyFiveCrossSplitRectNode_LRRRR

def fortyFiveCrossSplitRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRL ++ fortyFiveCrossSplitRectNode_LRRR

def fortyFiveCrossSplitRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRL ++ fortyFiveCrossSplitRectNode_LRR

def fortyFiveCrossSplitRectNode_L : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LL ++ fortyFiveCrossSplitRectNode_LR

def fortyFiveCrossSplitRectNode_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLRRR ++ fortyFiveCrossSplitRects_LRRLRLLL

def fortyFiveCrossSplitRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLRRL ++ fortyFiveCrossSplitRectNode_RLLLLLR

def fortyFiveCrossSplitRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRLRL ++ fortyFiveCrossSplitRects_LRRLRLRR

def fortyFiveCrossSplitRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRLLR ++ fortyFiveCrossSplitRectNode_RLLLLRR

def fortyFiveCrossSplitRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLLL ++ fortyFiveCrossSplitRectNode_RLLLLR

def fortyFiveCrossSplitRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRRLR ++ fortyFiveCrossSplitRects_LRRLRRRL

def fortyFiveCrossSplitRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRRLL ++ fortyFiveCrossSplitRectNode_RLLLRLR

def fortyFiveCrossSplitRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLLLL ++ fortyFiveCrossSplitRects_LRRRLLLR

def fortyFiveCrossSplitRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRRRR ++ fortyFiveCrossSplitRectNode_RLLLRRR

def fortyFiveCrossSplitRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLRL ++ fortyFiveCrossSplitRectNode_RLLLRR

def fortyFiveCrossSplitRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLL ++ fortyFiveCrossSplitRectNode_RLLLR

def fortyFiveCrossSplitRectNode_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLLRR ++ fortyFiveCrossSplitRects_LRRRLRLL

def fortyFiveCrossSplitRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLLRL ++ fortyFiveCrossSplitRectNode_RLLRLLR

def fortyFiveCrossSplitRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLRRL ++ fortyFiveCrossSplitRects_LRRRLRRR

def fortyFiveCrossSplitRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLRLR ++ fortyFiveCrossSplitRectNode_RLLRLRR

def fortyFiveCrossSplitRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRLL ++ fortyFiveCrossSplitRectNode_RLLRLR

def fortyFiveCrossSplitRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRLLR ++ fortyFiveCrossSplitRects_LRRRRLRL

def fortyFiveCrossSplitRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRLLL ++ fortyFiveCrossSplitRectNode_RLLRRLR

def fortyFiveCrossSplitRectNode_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRLRR ++ fortyFiveCrossSplitRects_LRRRRRLL

def fortyFiveCrossSplitRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRRLR ++ fortyFiveCrossSplitRects_LRRRRRRL

def fortyFiveCrossSplitRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRRRL ++ fortyFiveCrossSplitRectNode_RLLRRRR

def fortyFiveCrossSplitRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRRL ++ fortyFiveCrossSplitRectNode_RLLRRR

def fortyFiveCrossSplitRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRL ++ fortyFiveCrossSplitRectNode_RLLRR

def fortyFiveCrossSplitRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLL ++ fortyFiveCrossSplitRectNode_RLLR

def fortyFiveCrossSplitRectNode_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLLLL ++ fortyFiveCrossSplitRects_RLLLLLLR

def fortyFiveCrossSplitRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRRRR ++ fortyFiveCrossSplitRectNode_RLRLLLR

def fortyFiveCrossSplitRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLLRR ++ fortyFiveCrossSplitRects_RLLLLRLL

def fortyFiveCrossSplitRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLLRL ++ fortyFiveCrossSplitRectNode_RLRLLRR

def fortyFiveCrossSplitRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLLL ++ fortyFiveCrossSplitRectNode_RLRLLR

def fortyFiveCrossSplitRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLRRL ++ fortyFiveCrossSplitRects_RLLLLRRR

def fortyFiveCrossSplitRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLRLR ++ fortyFiveCrossSplitRectNode_RLRLRLR

def fortyFiveCrossSplitRectNode_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLRLLL ++ fortyFiveCrossSplitRects_RLLLRLLR

def fortyFiveCrossSplitRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLRLRL ++ fortyFiveCrossSplitRects_RLLLRLRR

def fortyFiveCrossSplitRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLRRL ++ fortyFiveCrossSplitRectNode_RLRLRRR

def fortyFiveCrossSplitRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLRL ++ fortyFiveCrossSplitRectNode_RLRLRR

def fortyFiveCrossSplitRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLL ++ fortyFiveCrossSplitRectNode_RLRLR

def fortyFiveCrossSplitRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLRRLR ++ fortyFiveCrossSplitRects_RLLLRRRL

def fortyFiveCrossSplitRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLRRLL ++ fortyFiveCrossSplitRectNode_RLRRLLR

def fortyFiveCrossSplitRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRLLLL ++ fortyFiveCrossSplitRects_RLLRLLLR

def fortyFiveCrossSplitRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLRRRR ++ fortyFiveCrossSplitRectNode_RLRRLRR

def fortyFiveCrossSplitRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRRLL ++ fortyFiveCrossSplitRectNode_RLRRLR

def fortyFiveCrossSplitRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRLLRR ++ fortyFiveCrossSplitRects_RLLRLRLL

def fortyFiveCrossSplitRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRLLRL ++ fortyFiveCrossSplitRectNode_RLRRRLR

def fortyFiveCrossSplitRectNode_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRLRLR ++ fortyFiveCrossSplitRects_RLLRLRRL

def fortyFiveCrossSplitRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRLRRR ++ fortyFiveCrossSplitRects_RLLRRLLL

def fortyFiveCrossSplitRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRRRRL ++ fortyFiveCrossSplitRectNode_RLRRRRR

def fortyFiveCrossSplitRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRRRL ++ fortyFiveCrossSplitRectNode_RLRRRR

def fortyFiveCrossSplitRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRRL ++ fortyFiveCrossSplitRectNode_RLRRR

def fortyFiveCrossSplitRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRL ++ fortyFiveCrossSplitRectNode_RLRR

def fortyFiveCrossSplitRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLL ++ fortyFiveCrossSplitRectNode_RLR

def fortyFiveCrossSplitRectNode_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRRLRL ++ fortyFiveCrossSplitRects_RLLRRLRR

def fortyFiveCrossSplitRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRRLLR ++ fortyFiveCrossSplitRectNode_RRLLLLR

def fortyFiveCrossSplitRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRRRLR ++ fortyFiveCrossSplitRects_RLLRRRRL

def fortyFiveCrossSplitRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRRRLL ++ fortyFiveCrossSplitRectNode_RRLLLRR

def fortyFiveCrossSplitRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLLL ++ fortyFiveCrossSplitRectNode_RRLLLR

def fortyFiveCrossSplitRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLLLLL ++ fortyFiveCrossSplitRects_RLRLLLLR

def fortyFiveCrossSplitRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLRRRRR ++ fortyFiveCrossSplitRectNode_RRLLRLR

def fortyFiveCrossSplitRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLLLRR ++ fortyFiveCrossSplitRects_RLRLLRLL

def fortyFiveCrossSplitRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLLLRL ++ fortyFiveCrossSplitRectNode_RRLLRRR

def fortyFiveCrossSplitRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLRL ++ fortyFiveCrossSplitRectNode_RRLLRR

def fortyFiveCrossSplitRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLL ++ fortyFiveCrossSplitRectNode_RRLLR

def fortyFiveCrossSplitRectNode_RRLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLLRRL ++ fortyFiveCrossSplitRects_RLRLLRRR

def fortyFiveCrossSplitRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLLRLR ++ fortyFiveCrossSplitRectNode_RRLRLLR

def fortyFiveCrossSplitRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLRLLR ++ fortyFiveCrossSplitRects_RLRLRLRL

def fortyFiveCrossSplitRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLRLLL ++ fortyFiveCrossSplitRectNode_RRLRLRR

def fortyFiveCrossSplitRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRLL ++ fortyFiveCrossSplitRectNode_RRLRLR

def fortyFiveCrossSplitRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLRRLL ++ fortyFiveCrossSplitRects_RLRLRRLR

def fortyFiveCrossSplitRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLRLRR ++ fortyFiveCrossSplitRectNode_RRLRRLR

def fortyFiveCrossSplitRectNode_RRLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRLRRRL ++ fortyFiveCrossSplitRects_RLRLRRRR

def fortyFiveCrossSplitRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRLLLL ++ fortyFiveCrossSplitRects_RLRRLLLR

def fortyFiveCrossSplitRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRRRL ++ fortyFiveCrossSplitRectNode_RRLRRRR

def fortyFiveCrossSplitRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRRL ++ fortyFiveCrossSplitRectNode_RRLRRR

def fortyFiveCrossSplitRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRL ++ fortyFiveCrossSplitRectNode_RRLRR

def fortyFiveCrossSplitRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLL ++ fortyFiveCrossSplitRectNode_RRLR

def fortyFiveCrossSplitRectNode_RRRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRLLRR ++ fortyFiveCrossSplitRects_RLRRLRLL

def fortyFiveCrossSplitRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRLLRL ++ fortyFiveCrossSplitRectNode_RRRLLLR

def fortyFiveCrossSplitRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRLRRL ++ fortyFiveCrossSplitRects_RLRRLRRR

def fortyFiveCrossSplitRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRLRLR ++ fortyFiveCrossSplitRectNode_RRRLLRR

def fortyFiveCrossSplitRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLLL ++ fortyFiveCrossSplitRectNode_RRRLLR

def fortyFiveCrossSplitRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRRLLR ++ fortyFiveCrossSplitRects_RLRRRLRL

def fortyFiveCrossSplitRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRRLLL ++ fortyFiveCrossSplitRectNode_RRRLRLR

def fortyFiveCrossSplitRectNode_RRRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRRLRR ++ fortyFiveCrossSplitRects_RLRRRRLL

def fortyFiveCrossSplitRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRRRLR ++ fortyFiveCrossSplitRects_RLRRRRRL

def fortyFiveCrossSplitRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLRRL ++ fortyFiveCrossSplitRectNode_RRRLRRR

def fortyFiveCrossSplitRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLRL ++ fortyFiveCrossSplitRectNode_RRRLRR

def fortyFiveCrossSplitRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLL ++ fortyFiveCrossSplitRectNode_RRRLR

def fortyFiveCrossSplitRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RRLLLLLL ++ fortyFiveCrossSplitRects_RRLLLLLR

def fortyFiveCrossSplitRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLRRRRRR ++ fortyFiveCrossSplitRectNode_RRRRLLR

def fortyFiveCrossSplitRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RRLLLLRR ++ fortyFiveCrossSplitRects_RRLLLRLL

def fortyFiveCrossSplitRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RRLLLLRL ++ fortyFiveCrossSplitRectNode_RRRRLRR

def fortyFiveCrossSplitRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRRLL ++ fortyFiveCrossSplitRectNode_RRRRLR

def fortyFiveCrossSplitRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RRLLLRRL ++ fortyFiveCrossSplitRects_RRLLLRRR

def fortyFiveCrossSplitRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RRLLLRLR ++ fortyFiveCrossSplitRectNode_RRRRRLR

def fortyFiveCrossSplitRectNode_RRRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RRLLRLLL ++ fortyFiveCrossSplitRects_RRLLRLLR

def fortyFiveCrossSplitRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RRLLRLRL ++ fortyFiveCrossSplitRects_RRLLRLRR

def fortyFiveCrossSplitRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRRRRL ++ fortyFiveCrossSplitRectNode_RRRRRRR

def fortyFiveCrossSplitRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRRRL ++ fortyFiveCrossSplitRectNode_RRRRRR

def fortyFiveCrossSplitRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRRL ++ fortyFiveCrossSplitRectNode_RRRRR

def fortyFiveCrossSplitRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRL ++ fortyFiveCrossSplitRectNode_RRRR

def fortyFiveCrossSplitRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRL ++ fortyFiveCrossSplitRectNode_RRR

def fortyFiveCrossSplitRectNode_R : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RL ++ fortyFiveCrossSplitRectNode_RR

def fortyFiveCrossSplitAllTileRects : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_L ++ fortyFiveCrossSplitRectNode_R

theorem fortyFiveCrossSplit_sz_cov_ok :
    checkRangeCovers 64 0 fortyFiveCrossSplitSizeChunks = true := by
  decide +kernel

theorem fortyFiveCrossSplit_sz_batch_ok :
    checkProductSizesBatch 1968 4892 64 trigesimalCrossSizes pentadecicTowerSizes
      fortyFiveCrossSplitSizes fortyFiveCrossSplitRowsPacked fortyFiveCrossSplitSizeChunks = true := by
  decide +kernel

theorem fortyFiveCrossSplit_rpacked_ok :
    checkRPackedSound 4892 pentadecicTowerSepRPacked pentadecicTowerSepByA = true := by
  decide +kernel

theorem fortyFiveCrossSplit_symm_cov_ok :
    checkSymmBlocksCover 64 fortyFiveCrossSplitAllSymmBlocks = true := by
  decide +kernel

theorem fortyFiveCrossSplit_cov_ok :
    checkTileListCovers 64 fortyFiveCrossSplitAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
