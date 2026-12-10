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

def fortyFiveCrossSplitRects_LLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 8, 0, 8), (0, 9, 8, 1), (0, 9, 9, 1), (9, 1, 9, 1), (0, 9, 10, 1), (9, 1, 10, 1), (10, 1, 10, 1), (0, 9, 11, 1), (9, 1, 11, 1), (10, 1, 11, 1), (11, 1, 11, 1), (0, 9, 12, 1)]

def fortyFiveCrossSplitRects_LLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(9, 1, 12, 1), (10, 1, 12, 1), (11, 1, 12, 1), (12, 1, 12, 1)]

def fortyFiveCrossSplitRects_LLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 13, 1)]

def fortyFiveCrossSplitRects_LLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 13, 1)]

def fortyFiveCrossSplitRects_LLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 13, 1)]

def fortyFiveCrossSplitRects_LLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(12, 1, 13, 1)]

def fortyFiveCrossSplitRects_LLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(13, 1, 13, 1)]

def fortyFiveCrossSplitRects_LLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 14, 1)]

def fortyFiveCrossSplitRects_LLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 14, 1)]

def fortyFiveCrossSplitRects_LLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 14, 1)]

def fortyFiveCrossSplitRects_LLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(12, 1, 14, 1)]

def fortyFiveCrossSplitRects_LLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(13, 2, 14, 1)]

def fortyFiveCrossSplitRects_LLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 15, 1)]

def fortyFiveCrossSplitRects_LLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 15, 1), (11, 1, 15, 1), (12, 1, 15, 1)]

def fortyFiveCrossSplitRects_LLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(13, 2, 15, 1)]

def fortyFiveCrossSplitRects_LLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 15, 1)]

def fortyFiveCrossSplitRects_LLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 16, 1), (10, 1, 16, 1)]

def fortyFiveCrossSplitRects_LLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 16, 1), (12, 1, 16, 1), (13, 2, 16, 1)]

def fortyFiveCrossSplitRects_LLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(15, 2, 16, 1), (0, 9, 17, 1)]

def fortyFiveCrossSplitRects_LLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(9, 1, 17, 1), (10, 1, 17, 1), (11, 1, 17, 1), (12, 1, 17, 1), (13, 1, 17, 1)]

def fortyFiveCrossSplitRects_LLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(14, 1, 17, 1)]

def fortyFiveCrossSplitRects_LLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 17, 1)]

def fortyFiveCrossSplitRects_LLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 17, 1)]

def fortyFiveCrossSplitRects_LLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 17, 1)]

def fortyFiveCrossSplitRects_LLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 18, 1)]

def fortyFiveCrossSplitRects_LLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 18, 1), (11, 1, 18, 1)]

def fortyFiveCrossSplitRects_LLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(12, 1, 18, 1)]

def fortyFiveCrossSplitRects_LLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(13, 2, 18, 1)]

def fortyFiveCrossSplitRects_LLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(15, 2, 18, 1)]

def fortyFiveCrossSplitRects_LLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(17, 2, 18, 1)]

def fortyFiveCrossSplitRects_LLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 19, 1), (10, 1, 19, 1), (11, 1, 19, 1)]

def fortyFiveCrossSplitRects_LLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(12, 1, 19, 1)]

def fortyFiveCrossSplitRects_LLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(13, 2, 19, 1)]

def fortyFiveCrossSplitRects_LLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(15, 2, 19, 1)]

def fortyFiveCrossSplitRects_LLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 19, 1)]

def fortyFiveCrossSplitRects_LLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(18, 2, 19, 1), (0, 9, 20, 1)]

def fortyFiveCrossSplitRects_LLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(9, 1, 20, 1), (10, 1, 20, 1), (11, 1, 20, 1), (12, 1, 20, 1)]

def fortyFiveCrossSplitRects_LLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(13, 2, 20, 1)]

def fortyFiveCrossSplitRects_LLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 20, 1)]

def fortyFiveCrossSplitRects_LLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 20, 1)]

def fortyFiveCrossSplitRects_LLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 20, 1)]

def fortyFiveCrossSplitRects_LLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(18, 2, 20, 1)]

def fortyFiveCrossSplitRects_LLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 20, 1), (0, 9, 21, 1), (9, 1, 21, 1), (10, 1, 21, 1), (11, 1, 21, 1), (12, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(13, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(14, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(18, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(19, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(21, 1, 21, 1)]

def fortyFiveCrossSplitRects_LLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 22, 1), (10, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 22, 1), (12, 1, 22, 1), (13, 2, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(18, 2, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(21, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(22, 1, 22, 1)]

def fortyFiveCrossSplitRects_LLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 23, 1), (10, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 23, 1), (12, 1, 23, 1), (13, 2, 23, 1)]

def fortyFiveCrossSplitRects_LLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(18, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(19, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(21, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(22, 1, 23, 1)]

def fortyFiveCrossSplitRects_LLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(23, 1, 23, 1), (0, 9, 24, 1), (9, 1, 24, 1), (10, 1, 24, 1), (11, 1, 24, 1), (12, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(13, 2, 24, 1)]

def fortyFiveCrossSplitRects_LLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(18, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(19, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(21, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(22, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(23, 1, 24, 1)]

def fortyFiveCrossSplitRects_LLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(24, 1, 24, 1), (0, 9, 25, 1), (9, 1, 25, 1), (10, 1, 25, 1), (11, 1, 25, 1), (12, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(13, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(14, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(18, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(19, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(21, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(22, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(23, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(24, 1, 25, 1)]

def fortyFiveCrossSplitRects_LLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(25, 1, 25, 1), (0, 9, 26, 1), (9, 1, 26, 1), (10, 1, 26, 1), (11, 1, 26, 1), (12, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(13, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(14, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(18, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(19, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(21, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(22, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(23, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(24, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(25, 1, 26, 1)]

def fortyFiveCrossSplitRects_LLRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(26, 1, 26, 1), (0, 9, 27, 1), (9, 1, 27, 1), (10, 1, 27, 1), (11, 1, 27, 1), (12, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(13, 2, 27, 1)]

def fortyFiveCrossSplitRects_LLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(17, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(18, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(19, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(20, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(21, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(22, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(23, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(24, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(25, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(26, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(27, 1, 27, 1)]

def fortyFiveCrossSplitRects_LLRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 10, 28, 4)]

def fortyFiveCrossSplitRects_LLRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 28, 4)]

def fortyFiveCrossSplitRects_LLRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 28, 4)]

def fortyFiveCrossSplitRects_LLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(12, 2, 28, 4)]

def fortyFiveCrossSplitRects_LRLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(14, 2, 28, 4)]

def fortyFiveCrossSplitRects_LRLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(16, 1, 28, 4)]

def fortyFiveCrossSplitRects_LRLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(17, 2, 28, 4)]

def fortyFiveCrossSplitRects_LRLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(19, 2, 28, 4)]

def fortyFiveCrossSplitRects_LRLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(21, 2, 28, 4)]

def fortyFiveCrossSplitRects_LRLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(23, 2, 28, 4)]

def fortyFiveCrossSplitRects_LRLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(25, 2, 28, 4)]

def fortyFiveCrossSplitRects_LRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(27, 5, 28, 4), (0, 36, 32, 4), (0, 38, 36, 2), (0, 38, 38, 1), (38, 1, 38, 1), (0, 38, 39, 1)]

def fortyFiveCrossSplitRects_LRLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(38, 1, 39, 1), (39, 1, 39, 1), (0, 38, 40, 1), (38, 1, 40, 1), (39, 1, 40, 1), (40, 1, 40, 1), (0, 38, 41, 1), (38, 1, 41, 1), (39, 1, 41, 1), (40, 1, 41, 1), (41, 1, 41, 1)]

def fortyFiveCrossSplitRects_LRLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 42, 1)]

def fortyFiveCrossSplitRects_LRLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 42, 1)]

def fortyFiveCrossSplitRects_LRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 42, 1)]

def fortyFiveCrossSplitRects_LRLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(41, 1, 42, 1)]

def fortyFiveCrossSplitRects_LRLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(42, 1, 42, 1)]

def fortyFiveCrossSplitRects_LRLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 43, 1)]

def fortyFiveCrossSplitRects_LRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 43, 1)]

def fortyFiveCrossSplitRects_LRLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 43, 1)]

def fortyFiveCrossSplitRects_LRLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(41, 1, 43, 1)]

def fortyFiveCrossSplitRects_LRLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(42, 2, 43, 1)]

def fortyFiveCrossSplitRects_LRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 44, 1)]

def fortyFiveCrossSplitRects_LRLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 44, 1)]

def fortyFiveCrossSplitRects_LRLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 44, 1)]

def fortyFiveCrossSplitRects_LRLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(41, 1, 44, 1)]

def fortyFiveCrossSplitRects_LRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(42, 2, 44, 1)]

def fortyFiveCrossSplitRects_LRLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(44, 1, 44, 1)]

def fortyFiveCrossSplitRects_LRLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 45, 1)]

def fortyFiveCrossSplitRects_LRLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 45, 1), (40, 1, 45, 1)]

def fortyFiveCrossSplitRects_LRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(41, 1, 45, 1)]

def fortyFiveCrossSplitRects_LRLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(42, 3, 45, 1)]

def fortyFiveCrossSplitRects_LRLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(45, 1, 45, 1), (0, 38, 46, 1), (38, 1, 46, 1), (39, 1, 46, 1), (40, 1, 46, 1), (41, 1, 46, 1)]

def fortyFiveCrossSplitRects_LRLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(42, 2, 46, 1)]

def fortyFiveCrossSplitRects_LRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(44, 1, 46, 1)]

def fortyFiveCrossSplitRects_LRLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(45, 1, 46, 1)]

def fortyFiveCrossSplitRects_LRLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 46, 1)]

def fortyFiveCrossSplitRects_LRLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 47, 1)]

def fortyFiveCrossSplitRects_LRLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 47, 1)]

def fortyFiveCrossSplitRects_LRLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 47, 1)]

def fortyFiveCrossSplitRects_LRLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(41, 1, 47, 1)]

def fortyFiveCrossSplitRects_LRLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(42, 3, 47, 1)]

def fortyFiveCrossSplitRects_LRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(45, 2, 47, 1)]

def fortyFiveCrossSplitRects_LRLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(47, 1, 47, 1)]

def fortyFiveCrossSplitRects_LRLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 48, 1)]

def fortyFiveCrossSplitRects_LRLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 48, 1)]

def fortyFiveCrossSplitRects_LRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 48, 1)]

def fortyFiveCrossSplitRects_LRLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(41, 1, 48, 1)]

def fortyFiveCrossSplitRects_LRLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(42, 2, 48, 1)]

def fortyFiveCrossSplitRects_LRLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(44, 2, 48, 1)]

def fortyFiveCrossSplitRects_LRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 48, 1)]

def fortyFiveCrossSplitRects_LRLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(47, 2, 48, 1)]

def fortyFiveCrossSplitRects_LRLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 49, 1), (39, 1, 49, 1)]

def fortyFiveCrossSplitRects_LRLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 49, 1), (41, 1, 49, 1), (42, 2, 49, 1)]

def fortyFiveCrossSplitRects_LRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(44, 2, 49, 1)]

def fortyFiveCrossSplitRects_LRLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 49, 1)]

def fortyFiveCrossSplitRects_LRLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(47, 2, 49, 1)]

def fortyFiveCrossSplitRects_LRLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 49, 1), (0, 38, 50, 1), (38, 1, 50, 1), (39, 1, 50, 1), (40, 1, 50, 1), (41, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(42, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(43, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(44, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(45, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(47, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(48, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(50, 1, 50, 1)]

def fortyFiveCrossSplitRects_LRRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 51, 1), (39, 1, 51, 1), (40, 1, 51, 1), (41, 1, 51, 1)]

def fortyFiveCrossSplitRects_LRRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(42, 2, 51, 1)]

def fortyFiveCrossSplitRects_LRRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(44, 2, 51, 1)]

def fortyFiveCrossSplitRects_LRRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 51, 1)]

def fortyFiveCrossSplitRects_LRRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(47, 2, 51, 1)]

def fortyFiveCrossSplitRects_LRRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 51, 1)]

def fortyFiveCrossSplitRects_LRRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 1, 51, 1)]

def fortyFiveCrossSplitRects_LRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(51, 1, 51, 1)]

def fortyFiveCrossSplitRects_LRRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 52, 1), (39, 1, 52, 1), (40, 1, 52, 1), (41, 1, 52, 1)]

def fortyFiveCrossSplitRects_LRRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(42, 2, 52, 1)]

def fortyFiveCrossSplitRects_LRRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(44, 2, 52, 1)]

def fortyFiveCrossSplitRects_LRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 52, 1)]

def fortyFiveCrossSplitRects_LRRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(47, 2, 52, 1)]

def fortyFiveCrossSplitRects_LRRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 52, 1)]

def fortyFiveCrossSplitRects_LRRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 1, 52, 1)]

def fortyFiveCrossSplitRects_LRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(51, 1, 52, 1)]

def fortyFiveCrossSplitRects_LRRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(52, 1, 52, 1)]

def fortyFiveCrossSplitRects_LRRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 53, 1), (40, 1, 53, 1), (41, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(42, 2, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(44, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(45, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(47, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(48, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(51, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(52, 1, 53, 1)]

def fortyFiveCrossSplitRects_LRRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(53, 1, 53, 1), (0, 38, 54, 1), (38, 1, 54, 1), (39, 1, 54, 1), (40, 1, 54, 1), (41, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(42, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(43, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(44, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(45, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(47, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(48, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(51, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(52, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(53, 1, 54, 1)]

def fortyFiveCrossSplitRects_LRRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(54, 1, 54, 1), (0, 38, 55, 1), (38, 1, 55, 1), (39, 1, 55, 1), (40, 1, 55, 1), (41, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(42, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(43, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(44, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(45, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(47, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(48, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(50, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(51, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(52, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(53, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(54, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(55, 1, 55, 1)]

def fortyFiveCrossSplitRects_LRRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 56, 1)]

def fortyFiveCrossSplitRects_LRRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 56, 1), (40, 1, 56, 1), (41, 1, 56, 1)]

def fortyFiveCrossSplitRects_LRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(42, 2, 56, 1)]

def fortyFiveCrossSplitRects_LRRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(44, 1, 56, 1)]

def fortyFiveCrossSplitRects_LRRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(45, 1, 56, 1)]

def fortyFiveCrossSplitRects_LRRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 56, 1)]

def fortyFiveCrossSplitRects_LRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(47, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(48, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(49, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(50, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(51, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(52, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(53, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(54, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(55, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(56, 1, 56, 1)]

def fortyFiveCrossSplitRects_RLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 39, 57, 1)]

def fortyFiveCrossSplitRects_RLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(39, 1, 57, 1)]

def fortyFiveCrossSplitRects_RLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 57, 1)]

def fortyFiveCrossSplitRects_RLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(41, 2, 57, 1)]

def fortyFiveCrossSplitRects_RLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(43, 2, 57, 1)]

def fortyFiveCrossSplitRects_RLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(45, 2, 57, 1)]

def fortyFiveCrossSplitRects_RLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(47, 2, 57, 1)]

def fortyFiveCrossSplitRects_RLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(49, 2, 57, 1)]

def fortyFiveCrossSplitRects_RLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(51, 2, 57, 1)]

def fortyFiveCrossSplitRects_RLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(53, 2, 57, 1)]

def fortyFiveCrossSplitRects_RLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(55, 2, 57, 1)]

def fortyFiveCrossSplitRects_RLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(57, 1, 57, 1), (0, 60, 58, 2), (0, 64, 60, 4)]

def fortyFiveCrossSplitRectNode_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLLLLL ++ fortyFiveCrossSplitRects_LLLLLLLLR

def fortyFiveCrossSplitRectNode_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLLLRL ++ fortyFiveCrossSplitRects_LLLLLLLRR

def fortyFiveCrossSplitRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLLLL ++ fortyFiveCrossSplitRectNode_LLLLLLR

def fortyFiveCrossSplitRectNode_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLLRLL ++ fortyFiveCrossSplitRects_LLLLLLRLR

def fortyFiveCrossSplitRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLLRRL ++ fortyFiveCrossSplitRects_LLLLLLRRR

def fortyFiveCrossSplitRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLLRL ++ fortyFiveCrossSplitRectNode_LLLLLRR

def fortyFiveCrossSplitRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLLL ++ fortyFiveCrossSplitRectNode_LLLLLR

def fortyFiveCrossSplitRectNode_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLRLLL ++ fortyFiveCrossSplitRects_LLLLLRLLR

def fortyFiveCrossSplitRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLRLRL ++ fortyFiveCrossSplitRects_LLLLLRLRR

def fortyFiveCrossSplitRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLRLL ++ fortyFiveCrossSplitRectNode_LLLLRLR

def fortyFiveCrossSplitRectNode_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLRRLL ++ fortyFiveCrossSplitRects_LLLLLRRLR

def fortyFiveCrossSplitRectNode_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLRRRR ++ fortyFiveCrossSplitRects_LLLLRLLLL

def fortyFiveCrossSplitRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLLRRRL ++ fortyFiveCrossSplitRectNode_LLLLRRRR

def fortyFiveCrossSplitRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLRRL ++ fortyFiveCrossSplitRectNode_LLLLRRR

def fortyFiveCrossSplitRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLRL ++ fortyFiveCrossSplitRectNode_LLLLRR

def fortyFiveCrossSplitRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLLL ++ fortyFiveCrossSplitRectNode_LLLLR

def fortyFiveCrossSplitRectNode_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRLLLR ++ fortyFiveCrossSplitRects_LLLLRLLRL

def fortyFiveCrossSplitRectNode_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRLLRR ++ fortyFiveCrossSplitRects_LLLLRLRLL

def fortyFiveCrossSplitRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRLLL ++ fortyFiveCrossSplitRectNode_LLLRLLR

def fortyFiveCrossSplitRectNode_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRLRLR ++ fortyFiveCrossSplitRects_LLLLRLRRL

def fortyFiveCrossSplitRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRLRRR ++ fortyFiveCrossSplitRects_LLLLRRLLL

def fortyFiveCrossSplitRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRLRL ++ fortyFiveCrossSplitRectNode_LLLRLRR

def fortyFiveCrossSplitRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRLL ++ fortyFiveCrossSplitRectNode_LLLRLR

def fortyFiveCrossSplitRectNode_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRRLLR ++ fortyFiveCrossSplitRects_LLLLRRLRL

def fortyFiveCrossSplitRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRRLRR ++ fortyFiveCrossSplitRects_LLLLRRRLL

def fortyFiveCrossSplitRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRRLL ++ fortyFiveCrossSplitRectNode_LLLRRLR

def fortyFiveCrossSplitRectNode_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRRRLR ++ fortyFiveCrossSplitRects_LLLLRRRRL

def fortyFiveCrossSplitRectNode_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLLLLL ++ fortyFiveCrossSplitRects_LLLRLLLLR

def fortyFiveCrossSplitRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLLRRRRR ++ fortyFiveCrossSplitRectNode_LLLRRRRR

def fortyFiveCrossSplitRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRRRL ++ fortyFiveCrossSplitRectNode_LLLRRRR

def fortyFiveCrossSplitRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRRL ++ fortyFiveCrossSplitRectNode_LLLRRR

def fortyFiveCrossSplitRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLRL ++ fortyFiveCrossSplitRectNode_LLLRR

def fortyFiveCrossSplitRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLLL ++ fortyFiveCrossSplitRectNode_LLLR

def fortyFiveCrossSplitRectNode_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLLLRL ++ fortyFiveCrossSplitRects_LLLRLLLRR

def fortyFiveCrossSplitRectNode_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLLRLL ++ fortyFiveCrossSplitRects_LLLRLLRLR

def fortyFiveCrossSplitRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLLLL ++ fortyFiveCrossSplitRectNode_LLRLLLR

def fortyFiveCrossSplitRectNode_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLLRRL ++ fortyFiveCrossSplitRects_LLLRLLRRR

def fortyFiveCrossSplitRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLRLLL ++ fortyFiveCrossSplitRects_LLLRLRLLR

def fortyFiveCrossSplitRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLLRL ++ fortyFiveCrossSplitRectNode_LLRLLRR

def fortyFiveCrossSplitRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLLL ++ fortyFiveCrossSplitRectNode_LLRLLR

def fortyFiveCrossSplitRectNode_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLRLRL ++ fortyFiveCrossSplitRects_LLLRLRLRR

def fortyFiveCrossSplitRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLRRLL ++ fortyFiveCrossSplitRects_LLLRLRRLR

def fortyFiveCrossSplitRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLRLL ++ fortyFiveCrossSplitRectNode_LLRLRLR

def fortyFiveCrossSplitRectNode_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRLRRRL ++ fortyFiveCrossSplitRects_LLLRLRRRR

def fortyFiveCrossSplitRectNode_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRLLLR ++ fortyFiveCrossSplitRects_LLLRRLLRL

def fortyFiveCrossSplitRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRLLLL ++ fortyFiveCrossSplitRectNode_LLRLRRRR

def fortyFiveCrossSplitRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLRRL ++ fortyFiveCrossSplitRectNode_LLRLRRR

def fortyFiveCrossSplitRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLRL ++ fortyFiveCrossSplitRectNode_LLRLRR

def fortyFiveCrossSplitRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRLL ++ fortyFiveCrossSplitRectNode_LLRLR

def fortyFiveCrossSplitRectNode_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRLLRR ++ fortyFiveCrossSplitRects_LLLRRLRLL

def fortyFiveCrossSplitRectNode_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRLRLR ++ fortyFiveCrossSplitRects_LLLRRLRRL

def fortyFiveCrossSplitRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRRLLL ++ fortyFiveCrossSplitRectNode_LLRRLLR

def fortyFiveCrossSplitRectNode_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRLRRR ++ fortyFiveCrossSplitRects_LLLRRRLLL

def fortyFiveCrossSplitRectNode_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRRLRL ++ fortyFiveCrossSplitRects_LLLRRRLRR

def fortyFiveCrossSplitRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRRLLR ++ fortyFiveCrossSplitRectNode_LLRRLRRR

def fortyFiveCrossSplitRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRRLRL ++ fortyFiveCrossSplitRectNode_LLRRLRR

def fortyFiveCrossSplitRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRRLL ++ fortyFiveCrossSplitRectNode_LLRRLR

def fortyFiveCrossSplitRectNode_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRRRLL ++ fortyFiveCrossSplitRects_LLLRRRRLR

def fortyFiveCrossSplitRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLLRRRRRL ++ fortyFiveCrossSplitRects_LLLRRRRRR

def fortyFiveCrossSplitRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LLRRRLL ++ fortyFiveCrossSplitRectNode_LLRRRLR

def fortyFiveCrossSplitRectNode_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLLLLL ++ fortyFiveCrossSplitRects_LLRLLLLLR

def fortyFiveCrossSplitRectNode_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLLLRR ++ fortyFiveCrossSplitRects_LLRLLLRLL

def fortyFiveCrossSplitRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLLLRL ++ fortyFiveCrossSplitRectNode_LLRRRRRR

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

def fortyFiveCrossSplitRectNode_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLLRLR ++ fortyFiveCrossSplitRects_LLRLLLRRL

def fortyFiveCrossSplitRectNode_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLLRRR ++ fortyFiveCrossSplitRects_LLRLLRLLL

def fortyFiveCrossSplitRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLLLL ++ fortyFiveCrossSplitRectNode_LRLLLLR

def fortyFiveCrossSplitRectNode_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLRLLR ++ fortyFiveCrossSplitRects_LLRLLRLRL

def fortyFiveCrossSplitRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLRLRR ++ fortyFiveCrossSplitRects_LLRLLRRLL

def fortyFiveCrossSplitRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLLRL ++ fortyFiveCrossSplitRectNode_LRLLLRR

def fortyFiveCrossSplitRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLLL ++ fortyFiveCrossSplitRectNode_LRLLLR

def fortyFiveCrossSplitRectNode_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLRRLR ++ fortyFiveCrossSplitRects_LLRLLRRRL

def fortyFiveCrossSplitRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLLRRRR ++ fortyFiveCrossSplitRects_LLRLRLLLL

def fortyFiveCrossSplitRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLRLL ++ fortyFiveCrossSplitRectNode_LRLLRLR

def fortyFiveCrossSplitRectNode_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRLLLR ++ fortyFiveCrossSplitRects_LLRLRLLRL

def fortyFiveCrossSplitRectNode_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRLRLL ++ fortyFiveCrossSplitRects_LLRLRLRLR

def fortyFiveCrossSplitRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRLLRR ++ fortyFiveCrossSplitRectNode_LRLLRRRR

def fortyFiveCrossSplitRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLRRL ++ fortyFiveCrossSplitRectNode_LRLLRRR

def fortyFiveCrossSplitRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLRL ++ fortyFiveCrossSplitRectNode_LRLLRR

def fortyFiveCrossSplitRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLLL ++ fortyFiveCrossSplitRectNode_LRLLR

def fortyFiveCrossSplitRectNode_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRLRRL ++ fortyFiveCrossSplitRects_LLRLRLRRR

def fortyFiveCrossSplitRectNode_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRRLLL ++ fortyFiveCrossSplitRects_LLRLRRLLR

def fortyFiveCrossSplitRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRLLL ++ fortyFiveCrossSplitRectNode_LRLRLLR

def fortyFiveCrossSplitRectNode_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRRLRL ++ fortyFiveCrossSplitRects_LLRLRRLRR

def fortyFiveCrossSplitRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRRRLL ++ fortyFiveCrossSplitRects_LLRLRRRLR

def fortyFiveCrossSplitRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRLRL ++ fortyFiveCrossSplitRectNode_LRLRLRR

def fortyFiveCrossSplitRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRLL ++ fortyFiveCrossSplitRectNode_LRLRLR

def fortyFiveCrossSplitRectNode_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRLRRRRL ++ fortyFiveCrossSplitRects_LLRLRRRRR

def fortyFiveCrossSplitRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLLLLL ++ fortyFiveCrossSplitRects_LLRRLLLLR

def fortyFiveCrossSplitRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRRLL ++ fortyFiveCrossSplitRectNode_LRLRRLR

def fortyFiveCrossSplitRectNode_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLLLRL ++ fortyFiveCrossSplitRects_LLRRLLLRR

def fortyFiveCrossSplitRectNode_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLLRLR ++ fortyFiveCrossSplitRects_LLRRLLRRL

def fortyFiveCrossSplitRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLLRLL ++ fortyFiveCrossSplitRectNode_LRLRRRRR

def fortyFiveCrossSplitRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRRRL ++ fortyFiveCrossSplitRectNode_LRLRRRR

def fortyFiveCrossSplitRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRRL ++ fortyFiveCrossSplitRectNode_LRLRRR

def fortyFiveCrossSplitRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLRL ++ fortyFiveCrossSplitRectNode_LRLRR

def fortyFiveCrossSplitRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRLL ++ fortyFiveCrossSplitRectNode_LRLR

def fortyFiveCrossSplitRectNode_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLLRRR ++ fortyFiveCrossSplitRects_LLRRLRLLL

def fortyFiveCrossSplitRectNode_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLRLLR ++ fortyFiveCrossSplitRects_LLRRLRLRL

def fortyFiveCrossSplitRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLLLL ++ fortyFiveCrossSplitRectNode_LRRLLLR

def fortyFiveCrossSplitRectNode_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLRLRR ++ fortyFiveCrossSplitRects_LLRRLRRLL

def fortyFiveCrossSplitRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLRRLR ++ fortyFiveCrossSplitRects_LLRRLRRRL

def fortyFiveCrossSplitRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLLRL ++ fortyFiveCrossSplitRectNode_LRRLLRR

def fortyFiveCrossSplitRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLLL ++ fortyFiveCrossSplitRectNode_LRRLLR

def fortyFiveCrossSplitRectNode_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRLRRRR ++ fortyFiveCrossSplitRects_LLRRRLLLL

def fortyFiveCrossSplitRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRLLLR ++ fortyFiveCrossSplitRects_LLRRRLLRL

def fortyFiveCrossSplitRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLRLL ++ fortyFiveCrossSplitRectNode_LRRLRLR

def fortyFiveCrossSplitRectNode_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRLLRR ++ fortyFiveCrossSplitRects_LLRRRLRLL

def fortyFiveCrossSplitRectNode_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRLRRL ++ fortyFiveCrossSplitRects_LLRRRLRRR

def fortyFiveCrossSplitRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRLRLR ++ fortyFiveCrossSplitRectNode_LRRLRRRR

def fortyFiveCrossSplitRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLRRL ++ fortyFiveCrossSplitRectNode_LRRLRRR

def fortyFiveCrossSplitRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLRL ++ fortyFiveCrossSplitRectNode_LRRLRR

def fortyFiveCrossSplitRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRLL ++ fortyFiveCrossSplitRectNode_LRRLR

def fortyFiveCrossSplitRectNode_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRRLLL ++ fortyFiveCrossSplitRects_LLRRRRLLR

def fortyFiveCrossSplitRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRRLRL ++ fortyFiveCrossSplitRects_LLRRRRLRR

def fortyFiveCrossSplitRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRRLLL ++ fortyFiveCrossSplitRectNode_LRRRLLR

def fortyFiveCrossSplitRectNode_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRRRLL ++ fortyFiveCrossSplitRects_LLRRRRRLR

def fortyFiveCrossSplitRectNode_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRRRRR ++ fortyFiveCrossSplitRects_LRLLLLLLL

def fortyFiveCrossSplitRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LLRRRRRRL ++ fortyFiveCrossSplitRectNode_LRRRLRRR

def fortyFiveCrossSplitRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRRLRL ++ fortyFiveCrossSplitRectNode_LRRRLRR

def fortyFiveCrossSplitRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRRLL ++ fortyFiveCrossSplitRectNode_LRRRLR

def fortyFiveCrossSplitRectNode_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLLLLR ++ fortyFiveCrossSplitRects_LRLLLLLRL

def fortyFiveCrossSplitRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLLLRR ++ fortyFiveCrossSplitRects_LRLLLLRLL

def fortyFiveCrossSplitRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_LRRRRLL ++ fortyFiveCrossSplitRectNode_LRRRRLR

def fortyFiveCrossSplitRectNode_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLLRLR ++ fortyFiveCrossSplitRects_LRLLLLRRL

def fortyFiveCrossSplitRectNode_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLRLLL ++ fortyFiveCrossSplitRects_LRLLLRLLR

def fortyFiveCrossSplitRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLLRRR ++ fortyFiveCrossSplitRectNode_LRRRRRRR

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

def fortyFiveCrossSplitRectNode_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLRLRL ++ fortyFiveCrossSplitRects_LRLLLRLRR

def fortyFiveCrossSplitRectNode_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLRRLL ++ fortyFiveCrossSplitRects_LRLLLRRLR

def fortyFiveCrossSplitRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLLLL ++ fortyFiveCrossSplitRectNode_RLLLLLR

def fortyFiveCrossSplitRectNode_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLLRRRL ++ fortyFiveCrossSplitRects_LRLLLRRRR

def fortyFiveCrossSplitRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRLLLL ++ fortyFiveCrossSplitRects_LRLLRLLLR

def fortyFiveCrossSplitRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLLRL ++ fortyFiveCrossSplitRectNode_RLLLLRR

def fortyFiveCrossSplitRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLLL ++ fortyFiveCrossSplitRectNode_RLLLLR

def fortyFiveCrossSplitRectNode_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRLLRL ++ fortyFiveCrossSplitRects_LRLLRLLRR

def fortyFiveCrossSplitRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRLRLL ++ fortyFiveCrossSplitRects_LRLLRLRLR

def fortyFiveCrossSplitRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLRLL ++ fortyFiveCrossSplitRectNode_RLLLRLR

def fortyFiveCrossSplitRectNode_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRLRRL ++ fortyFiveCrossSplitRects_LRLLRLRRR

def fortyFiveCrossSplitRectNode_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRRLLR ++ fortyFiveCrossSplitRects_LRLLRRLRL

def fortyFiveCrossSplitRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRRLLL ++ fortyFiveCrossSplitRectNode_RLLLRRRR

def fortyFiveCrossSplitRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLRRL ++ fortyFiveCrossSplitRectNode_RLLLRRR

def fortyFiveCrossSplitRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLRL ++ fortyFiveCrossSplitRectNode_RLLLRR

def fortyFiveCrossSplitRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLLL ++ fortyFiveCrossSplitRectNode_RLLLR

def fortyFiveCrossSplitRectNode_RLLRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRRLRR ++ fortyFiveCrossSplitRects_LRLLRRRLL

def fortyFiveCrossSplitRectNode_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRRRLR ++ fortyFiveCrossSplitRects_LRLLRRRRL

def fortyFiveCrossSplitRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRLLL ++ fortyFiveCrossSplitRectNode_RLLRLLR

def fortyFiveCrossSplitRectNode_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLLRRRRR ++ fortyFiveCrossSplitRects_LRLRLLLLL

def fortyFiveCrossSplitRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLLLLR ++ fortyFiveCrossSplitRects_LRLRLLLRL

def fortyFiveCrossSplitRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRLRL ++ fortyFiveCrossSplitRectNode_RLLRLRR

def fortyFiveCrossSplitRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRLL ++ fortyFiveCrossSplitRectNode_RLLRLR

def fortyFiveCrossSplitRectNode_RLLRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLLLRR ++ fortyFiveCrossSplitRects_LRLRLLRLL

def fortyFiveCrossSplitRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLLRLR ++ fortyFiveCrossSplitRects_LRLRLLRRL

def fortyFiveCrossSplitRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRRLL ++ fortyFiveCrossSplitRectNode_RLLRRLR

def fortyFiveCrossSplitRectNode_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLLRRR ++ fortyFiveCrossSplitRects_LRLRLRLLL

def fortyFiveCrossSplitRectNode_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLRLRL ++ fortyFiveCrossSplitRects_LRLRLRLRR

def fortyFiveCrossSplitRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLRLLR ++ fortyFiveCrossSplitRectNode_RLLRRRRR

def fortyFiveCrossSplitRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRRRL ++ fortyFiveCrossSplitRectNode_RLLRRRR

def fortyFiveCrossSplitRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRRL ++ fortyFiveCrossSplitRectNode_RLLRRR

def fortyFiveCrossSplitRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLRL ++ fortyFiveCrossSplitRectNode_RLLRR

def fortyFiveCrossSplitRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLLL ++ fortyFiveCrossSplitRectNode_RLLR

def fortyFiveCrossSplitRectNode_RLRLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLRRLL ++ fortyFiveCrossSplitRects_LRLRLRRLR

def fortyFiveCrossSplitRectNode_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRLRRRL ++ fortyFiveCrossSplitRects_LRLRLRRRR

def fortyFiveCrossSplitRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLLLL ++ fortyFiveCrossSplitRectNode_RLRLLLR

def fortyFiveCrossSplitRectNode_RLRLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRLLLL ++ fortyFiveCrossSplitRects_LRLRRLLLR

def fortyFiveCrossSplitRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRLLRL ++ fortyFiveCrossSplitRects_LRLRRLLRR

def fortyFiveCrossSplitRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLLRL ++ fortyFiveCrossSplitRectNode_RLRLLRR

def fortyFiveCrossSplitRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLLL ++ fortyFiveCrossSplitRectNode_RLRLLR

def fortyFiveCrossSplitRectNode_RLRLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRLRLL ++ fortyFiveCrossSplitRects_LRLRRLRLR

def fortyFiveCrossSplitRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRLRRL ++ fortyFiveCrossSplitRects_LRLRRLRRR

def fortyFiveCrossSplitRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLRLL ++ fortyFiveCrossSplitRectNode_RLRLRLR

def fortyFiveCrossSplitRectNode_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRRLLL ++ fortyFiveCrossSplitRects_LRLRRRLLR

def fortyFiveCrossSplitRectNode_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRRLRR ++ fortyFiveCrossSplitRects_LRLRRRRLL

def fortyFiveCrossSplitRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRRLRL ++ fortyFiveCrossSplitRectNode_RLRLRRRR

def fortyFiveCrossSplitRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLRRL ++ fortyFiveCrossSplitRectNode_RLRLRRR

def fortyFiveCrossSplitRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLRL ++ fortyFiveCrossSplitRectNode_RLRLRR

def fortyFiveCrossSplitRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRLL ++ fortyFiveCrossSplitRectNode_RLRLR

def fortyFiveCrossSplitRectNode_RLRRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRRRLR ++ fortyFiveCrossSplitRects_LRLRRRRRL

def fortyFiveCrossSplitRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRLRRRRRR ++ fortyFiveCrossSplitRects_LRRLLLLLL

def fortyFiveCrossSplitRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRRLLL ++ fortyFiveCrossSplitRectNode_RLRRLLR

def fortyFiveCrossSplitRectNode_RLRRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLLLLR ++ fortyFiveCrossSplitRects_LRRLLLLRL

def fortyFiveCrossSplitRectNode_RLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLLRLL ++ fortyFiveCrossSplitRects_LRRLLLRLR

def fortyFiveCrossSplitRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLLLRR ++ fortyFiveCrossSplitRectNode_RLRRLRRR

def fortyFiveCrossSplitRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRRLRL ++ fortyFiveCrossSplitRectNode_RLRRLRR

def fortyFiveCrossSplitRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRRLL ++ fortyFiveCrossSplitRectNode_RLRRLR

def fortyFiveCrossSplitRectNode_RLRRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLLRRL ++ fortyFiveCrossSplitRects_LRRLLLRRR

def fortyFiveCrossSplitRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLRLLL ++ fortyFiveCrossSplitRects_LRRLLRLLR

def fortyFiveCrossSplitRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RLRRRLL ++ fortyFiveCrossSplitRectNode_RLRRRLR

def fortyFiveCrossSplitRectNode_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLRLRL ++ fortyFiveCrossSplitRects_LRRLLRLRR

def fortyFiveCrossSplitRectNode_RLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLRRLR ++ fortyFiveCrossSplitRects_LRRLLRRRL

def fortyFiveCrossSplitRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLRRLL ++ fortyFiveCrossSplitRectNode_RLRRRRRR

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

def fortyFiveCrossSplitRectNode_RRLLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLLRRRR ++ fortyFiveCrossSplitRects_LRRLRLLLL

def fortyFiveCrossSplitRectNode_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRLLLR ++ fortyFiveCrossSplitRects_LRRLRLLRL

def fortyFiveCrossSplitRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLLLL ++ fortyFiveCrossSplitRectNode_RRLLLLR

def fortyFiveCrossSplitRectNode_RRLLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRLLRR ++ fortyFiveCrossSplitRects_LRRLRLRLL

def fortyFiveCrossSplitRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRLRLR ++ fortyFiveCrossSplitRects_LRRLRLRRL

def fortyFiveCrossSplitRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLLRL ++ fortyFiveCrossSplitRectNode_RRLLLRR

def fortyFiveCrossSplitRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLLL ++ fortyFiveCrossSplitRectNode_RRLLLR

def fortyFiveCrossSplitRectNode_RRLLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRLRRR ++ fortyFiveCrossSplitRects_LRRLRRLLL

def fortyFiveCrossSplitRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRRLLR ++ fortyFiveCrossSplitRects_LRRLRRLRL

def fortyFiveCrossSplitRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLRLL ++ fortyFiveCrossSplitRectNode_RRLLRLR

def fortyFiveCrossSplitRectNode_RRLLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRRLRR ++ fortyFiveCrossSplitRects_LRRLRRRLL

def fortyFiveCrossSplitRectNode_RRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRRRRL ++ fortyFiveCrossSplitRects_LRRLRRRRR

def fortyFiveCrossSplitRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRLRRRLR ++ fortyFiveCrossSplitRectNode_RRLLRRRR

def fortyFiveCrossSplitRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLRRL ++ fortyFiveCrossSplitRectNode_RRLLRRR

def fortyFiveCrossSplitRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLRL ++ fortyFiveCrossSplitRectNode_RRLLRR

def fortyFiveCrossSplitRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLLL ++ fortyFiveCrossSplitRectNode_RRLLR

def fortyFiveCrossSplitRectNode_RRLRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLLLLL ++ fortyFiveCrossSplitRects_LRRRLLLLR

def fortyFiveCrossSplitRectNode_RRLRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLLLRL ++ fortyFiveCrossSplitRects_LRRRLLLRR

def fortyFiveCrossSplitRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRLLL ++ fortyFiveCrossSplitRectNode_RRLRLLR

def fortyFiveCrossSplitRectNode_RRLRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLLRLL ++ fortyFiveCrossSplitRects_LRRRLLRLR

def fortyFiveCrossSplitRectNode_RRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLLRRR ++ fortyFiveCrossSplitRects_LRRRLRLLL

def fortyFiveCrossSplitRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLLRRL ++ fortyFiveCrossSplitRectNode_RRLRLRRR

def fortyFiveCrossSplitRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRLRL ++ fortyFiveCrossSplitRectNode_RRLRLRR

def fortyFiveCrossSplitRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRLL ++ fortyFiveCrossSplitRectNode_RRLRLR

def fortyFiveCrossSplitRectNode_RRLRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLRLLR ++ fortyFiveCrossSplitRects_LRRRLRLRL

def fortyFiveCrossSplitRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLRLRR ++ fortyFiveCrossSplitRects_LRRRLRRLL

def fortyFiveCrossSplitRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRRLL ++ fortyFiveCrossSplitRectNode_RRLRRLR

def fortyFiveCrossSplitRectNode_RRLRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLRRLR ++ fortyFiveCrossSplitRects_LRRRLRRRL

def fortyFiveCrossSplitRectNode_RRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRLLLL ++ fortyFiveCrossSplitRects_LRRRRLLLR

def fortyFiveCrossSplitRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRLRRRR ++ fortyFiveCrossSplitRectNode_RRLRRRRR

def fortyFiveCrossSplitRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRRRL ++ fortyFiveCrossSplitRectNode_RRLRRRR

def fortyFiveCrossSplitRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRRL ++ fortyFiveCrossSplitRectNode_RRLRRR

def fortyFiveCrossSplitRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLRL ++ fortyFiveCrossSplitRectNode_RRLRR

def fortyFiveCrossSplitRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRLL ++ fortyFiveCrossSplitRectNode_RRLR

def fortyFiveCrossSplitRectNode_RRRLLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRLLRL ++ fortyFiveCrossSplitRects_LRRRRLLRR

def fortyFiveCrossSplitRectNode_RRRLLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRLRLL ++ fortyFiveCrossSplitRects_LRRRRLRLR

def fortyFiveCrossSplitRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLLLL ++ fortyFiveCrossSplitRectNode_RRRLLLR

def fortyFiveCrossSplitRectNode_RRRLLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRLRRL ++ fortyFiveCrossSplitRects_LRRRRLRRR

def fortyFiveCrossSplitRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRRLLL ++ fortyFiveCrossSplitRects_LRRRRRLLR

def fortyFiveCrossSplitRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLLRL ++ fortyFiveCrossSplitRectNode_RRRLLRR

def fortyFiveCrossSplitRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLLL ++ fortyFiveCrossSplitRectNode_RRRLLR

def fortyFiveCrossSplitRectNode_RRRLRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRRLRL ++ fortyFiveCrossSplitRects_LRRRRRLRR

def fortyFiveCrossSplitRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRRRLL ++ fortyFiveCrossSplitRects_LRRRRRRLR

def fortyFiveCrossSplitRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLRLL ++ fortyFiveCrossSplitRectNode_RRRLRLR

def fortyFiveCrossSplitRectNode_RRRLRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_LRRRRRRRL ++ fortyFiveCrossSplitRects_LRRRRRRRR

def fortyFiveCrossSplitRectNode_RRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLLLLR ++ fortyFiveCrossSplitRects_RLLLLLLRL

def fortyFiveCrossSplitRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLLLLL ++ fortyFiveCrossSplitRectNode_RRRLRRRR

def fortyFiveCrossSplitRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLRRL ++ fortyFiveCrossSplitRectNode_RRRLRRR

def fortyFiveCrossSplitRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLRL ++ fortyFiveCrossSplitRectNode_RRRLRR

def fortyFiveCrossSplitRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRLL ++ fortyFiveCrossSplitRectNode_RRRLR

def fortyFiveCrossSplitRectNode_RRRRLLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLLLRR ++ fortyFiveCrossSplitRects_RLLLLLRLL

def fortyFiveCrossSplitRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLLRLR ++ fortyFiveCrossSplitRects_RLLLLLRRL

def fortyFiveCrossSplitRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRRLLL ++ fortyFiveCrossSplitRectNode_RRRRLLR

def fortyFiveCrossSplitRectNode_RRRRLRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLLRRR ++ fortyFiveCrossSplitRects_RLLLLRLLL

def fortyFiveCrossSplitRectNode_RRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLRLRL ++ fortyFiveCrossSplitRects_RLLLLRLRR

def fortyFiveCrossSplitRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLRLLR ++ fortyFiveCrossSplitRectNode_RRRRLRRR

def fortyFiveCrossSplitRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRRLRL ++ fortyFiveCrossSplitRectNode_RRRRLRR

def fortyFiveCrossSplitRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRRLL ++ fortyFiveCrossSplitRectNode_RRRRLR

def fortyFiveCrossSplitRectNode_RRRRRLL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLRRLL ++ fortyFiveCrossSplitRects_RLLLLRRLR

def fortyFiveCrossSplitRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLLRRRL ++ fortyFiveCrossSplitRects_RLLLLRRRR

def fortyFiveCrossSplitRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRectNode_RRRRRLL ++ fortyFiveCrossSplitRectNode_RRRRRLR

def fortyFiveCrossSplitRectNode_RRRRRRL : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLRLLLL ++ fortyFiveCrossSplitRects_RLLLRLLLR

def fortyFiveCrossSplitRectNode_RRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLRLLRR ++ fortyFiveCrossSplitRects_RLLLRLRLL

def fortyFiveCrossSplitRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  fortyFiveCrossSplitRects_RLLLRLLRL ++ fortyFiveCrossSplitRectNode_RRRRRRRR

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

theorem fortyFiveCrossSplit_symm_cov_ok :
    checkSymmBlocksCover 64 fortyFiveCrossSplitAllSymmBlocks = true := by
  decide +kernel

theorem fortyFiveCrossSplit_cov_ok :
    checkTileListCovers 64 fortyFiveCrossSplitAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
