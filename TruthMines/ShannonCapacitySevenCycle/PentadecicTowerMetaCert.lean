import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def pentadecicTowerSizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 512), (1536, 512), (2048, 512), (2560, 512), (3072, 512), (3584, 512), (4096, 512), (4608, 284)]

def pentadecicTowerSymmBlocks_LLLLLLL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def pentadecicTowerSymmBlocks_LLLLLLR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def pentadecicTowerSymmBlocks_LLLLLRL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def pentadecicTowerSymmBlocks_LLLLLRR : List (Nat × Nat) :=
  [(3, 3), (4, 0), (4, 1)]

def pentadecicTowerSymmBlocks_LLLLRLL : List (Nat × Nat) :=
  [(4, 2), (4, 3), (4, 4)]

def pentadecicTowerSymmBlocks_LLLLRLR : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2)]

def pentadecicTowerSymmBlocks_LLLLRRL : List (Nat × Nat) :=
  [(5, 3), (5, 4), (5, 5)]

def pentadecicTowerSymmBlocks_LLLLRRR : List (Nat × Nat) :=
  [(6, 0), (6, 1), (6, 2)]

def pentadecicTowerSymmBlocks_LLLRLLL : List (Nat × Nat) :=
  [(6, 3), (6, 4), (6, 5)]

def pentadecicTowerSymmBlocks_LLLRLLR : List (Nat × Nat) :=
  [(6, 6), (7, 0), (7, 1)]

def pentadecicTowerSymmBlocks_LLLRLRL : List (Nat × Nat) :=
  [(7, 2), (7, 3), (7, 4)]

def pentadecicTowerSymmBlocks_LLLRLRR : List (Nat × Nat) :=
  [(7, 5), (7, 6), (7, 7)]

def pentadecicTowerSymmBlocks_LLLRRLL : List (Nat × Nat) :=
  [(8, 0), (8, 1), (8, 2)]

def pentadecicTowerSymmBlocks_LLLRRLR : List (Nat × Nat) :=
  [(8, 3), (8, 4), (8, 5)]

def pentadecicTowerSymmBlocks_LLLRRRL : List (Nat × Nat) :=
  [(8, 6), (8, 7), (8, 8)]

def pentadecicTowerSymmBlocks_LLLRRRR : List (Nat × Nat) :=
  [(9, 0), (9, 1), (9, 2)]

def pentadecicTowerSymmBlocks_LLRLLLL : List (Nat × Nat) :=
  [(9, 3), (9, 4), (9, 5)]

def pentadecicTowerSymmBlocks_LLRLLLR : List (Nat × Nat) :=
  [(9, 6), (9, 7), (9, 8)]

def pentadecicTowerSymmBlocks_LLRLLRL : List (Nat × Nat) :=
  [(9, 9), (10, 0), (10, 1)]

def pentadecicTowerSymmBlocks_LLRLLRR : List (Nat × Nat) :=
  [(10, 2), (10, 3), (10, 4)]

def pentadecicTowerSymmBlocks_LLRLRLL : List (Nat × Nat) :=
  [(10, 5), (10, 6), (10, 7)]

def pentadecicTowerSymmBlocks_LLRLRLR : List (Nat × Nat) :=
  [(10, 8), (10, 9), (10, 10)]

def pentadecicTowerSymmBlocks_LLRLRRL : List (Nat × Nat) :=
  [(11, 0), (11, 1), (11, 2)]

def pentadecicTowerSymmBlocks_LLRLRRR : List (Nat × Nat) :=
  [(11, 3), (11, 4), (11, 5)]

def pentadecicTowerSymmBlocks_LLRRLLL : List (Nat × Nat) :=
  [(11, 6), (11, 7), (11, 8)]

def pentadecicTowerSymmBlocks_LLRRLLR : List (Nat × Nat) :=
  [(11, 9), (11, 10), (11, 11)]

def pentadecicTowerSymmBlocks_LLRRLRL : List (Nat × Nat) :=
  [(12, 0), (12, 1), (12, 2)]

def pentadecicTowerSymmBlocks_LLRRLRR : List (Nat × Nat) :=
  [(12, 3), (12, 4), (12, 5)]

def pentadecicTowerSymmBlocks_LLRRRLL : List (Nat × Nat) :=
  [(12, 6), (12, 7), (12, 8)]

def pentadecicTowerSymmBlocks_LLRRRLR : List (Nat × Nat) :=
  [(12, 9), (12, 10), (12, 11)]

def pentadecicTowerSymmBlocks_LLRRRRL : List (Nat × Nat) :=
  [(12, 12), (13, 0), (13, 1)]

def pentadecicTowerSymmBlocks_LLRRRRR : List (Nat × Nat) :=
  [(13, 2), (13, 3), (13, 4)]

def pentadecicTowerSymmBlocks_LRLLLLL : List (Nat × Nat) :=
  [(13, 5), (13, 6), (13, 7)]

def pentadecicTowerSymmBlocks_LRLLLLR : List (Nat × Nat) :=
  [(13, 8), (13, 9), (13, 10)]

def pentadecicTowerSymmBlocks_LRLLLRL : List (Nat × Nat) :=
  [(13, 11), (13, 12), (13, 13)]

def pentadecicTowerSymmBlocks_LRLLLRR : List (Nat × Nat) :=
  [(14, 0), (14, 1), (14, 2)]

def pentadecicTowerSymmBlocks_LRLLRLL : List (Nat × Nat) :=
  [(14, 3), (14, 4), (14, 5)]

def pentadecicTowerSymmBlocks_LRLLRLR : List (Nat × Nat) :=
  [(14, 6), (14, 7), (14, 8)]

def pentadecicTowerSymmBlocks_LRLLRRL : List (Nat × Nat) :=
  [(14, 9), (14, 10), (14, 11)]

def pentadecicTowerSymmBlocks_LRLLRRR : List (Nat × Nat) :=
  [(14, 12), (14, 13), (14, 14)]

def pentadecicTowerSymmBlocks_LRLRLLL : List (Nat × Nat) :=
  [(15, 0), (15, 1), (15, 2)]

def pentadecicTowerSymmBlocks_LRLRLLR : List (Nat × Nat) :=
  [(15, 3), (15, 4), (15, 5)]

def pentadecicTowerSymmBlocks_LRLRLRL : List (Nat × Nat) :=
  [(15, 6), (15, 7), (15, 8)]

def pentadecicTowerSymmBlocks_LRLRLRR : List (Nat × Nat) :=
  [(15, 9), (15, 10), (15, 11)]

def pentadecicTowerSymmBlocks_LRLRRLL : List (Nat × Nat) :=
  [(15, 12), (15, 13), (15, 14)]

def pentadecicTowerSymmBlocks_LRLRRLR : List (Nat × Nat) :=
  [(15, 15), (16, 0), (16, 1)]

def pentadecicTowerSymmBlocks_LRLRRRL : List (Nat × Nat) :=
  [(16, 2), (16, 3), (16, 4)]

def pentadecicTowerSymmBlocks_LRLRRRR : List (Nat × Nat) :=
  [(16, 5), (16, 6), (16, 7)]

def pentadecicTowerSymmBlocks_LRRLLLL : List (Nat × Nat) :=
  [(16, 8), (16, 9), (16, 10)]

def pentadecicTowerSymmBlocks_LRRLLLR : List (Nat × Nat) :=
  [(16, 11), (16, 12), (16, 13)]

def pentadecicTowerSymmBlocks_LRRLLRL : List (Nat × Nat) :=
  [(16, 14), (16, 15), (16, 16)]

def pentadecicTowerSymmBlocks_LRRLLRR : List (Nat × Nat) :=
  [(17, 0), (17, 1), (17, 2)]

def pentadecicTowerSymmBlocks_LRRLRLL : List (Nat × Nat) :=
  [(17, 3), (17, 4), (17, 5)]

def pentadecicTowerSymmBlocks_LRRLRLR : List (Nat × Nat) :=
  [(17, 6), (17, 7), (17, 8)]

def pentadecicTowerSymmBlocks_LRRLRRL : List (Nat × Nat) :=
  [(17, 9), (17, 10), (17, 11)]

def pentadecicTowerSymmBlocks_LRRLRRR : List (Nat × Nat) :=
  [(17, 12), (17, 13), (17, 14)]

def pentadecicTowerSymmBlocks_LRRRLLL : List (Nat × Nat) :=
  [(17, 15), (17, 16), (17, 17)]

def pentadecicTowerSymmBlocks_LRRRLLR : List (Nat × Nat) :=
  [(18, 0), (18, 1), (18, 2)]

def pentadecicTowerSymmBlocks_LRRRLRL : List (Nat × Nat) :=
  [(18, 3), (18, 4), (18, 5)]

def pentadecicTowerSymmBlocks_LRRRLRR : List (Nat × Nat) :=
  [(18, 6), (18, 7), (18, 8)]

def pentadecicTowerSymmBlocks_LRRRRLL : List (Nat × Nat) :=
  [(18, 9), (18, 10), (18, 11)]

def pentadecicTowerSymmBlocks_LRRRRLR : List (Nat × Nat) :=
  [(18, 12), (18, 13), (18, 14)]

def pentadecicTowerSymmBlocks_LRRRRRL : List (Nat × Nat) :=
  [(18, 15), (18, 16), (18, 17)]

def pentadecicTowerSymmBlocks_LRRRRRR : List (Nat × Nat) :=
  [(18, 18), (19, 0), (19, 1)]

def pentadecicTowerSymmBlocks_RLLLLLL : List (Nat × Nat) :=
  [(19, 2), (19, 3), (19, 4)]

def pentadecicTowerSymmBlocks_RLLLLLR : List (Nat × Nat) :=
  [(19, 5), (19, 6), (19, 7)]

def pentadecicTowerSymmBlocks_RLLLLRL : List (Nat × Nat) :=
  [(19, 8), (19, 9), (19, 10), (19, 11), (19, 12)]

def pentadecicTowerSymmBlocks_RLLLLRR : List (Nat × Nat) :=
  [(19, 13), (19, 14), (19, 15)]

def pentadecicTowerSymmBlocks_RLLLRLL : List (Nat × Nat) :=
  [(19, 16), (19, 17), (19, 18)]

def pentadecicTowerSymmBlocks_RLLLRLR : List (Nat × Nat) :=
  [(19, 19)]

def pentadecicTowerSymmNodeBlocks_LLLLL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLLLLL ++ pentadecicTowerSymmBlocks_LLLLLLR

def pentadecicTowerSymmNodeBlocks_LLLLR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLLLRL ++ pentadecicTowerSymmBlocks_LLLLLRR

def pentadecicTowerSymmNodeBlocks_LLLL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LLLLL ++ pentadecicTowerSymmNodeBlocks_LLLLR

def pentadecicTowerSymmNodeBlocks_LLLRL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLLRLL ++ pentadecicTowerSymmBlocks_LLLLRLR

def pentadecicTowerSymmNodeBlocks_LLLRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLLRRL ++ pentadecicTowerSymmBlocks_LLLLRRR

def pentadecicTowerSymmNodeBlocks_LLLR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LLLRL ++ pentadecicTowerSymmNodeBlocks_LLLRR

def pentadecicTowerSymmNodeBlocks_LLL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LLLL ++ pentadecicTowerSymmNodeBlocks_LLLR

def pentadecicTowerSymmNodeBlocks_LLRLL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLRLLL ++ pentadecicTowerSymmBlocks_LLLRLLR

def pentadecicTowerSymmNodeBlocks_LLRLR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLRLRL ++ pentadecicTowerSymmBlocks_LLLRLRR

def pentadecicTowerSymmNodeBlocks_LLRL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LLRLL ++ pentadecicTowerSymmNodeBlocks_LLRLR

def pentadecicTowerSymmNodeBlocks_LLRRL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLRRLL ++ pentadecicTowerSymmBlocks_LLLRRLR

def pentadecicTowerSymmNodeBlocks_LLRRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLRRRR ++ pentadecicTowerSymmBlocks_LLRLLLL

def pentadecicTowerSymmNodeBlocks_LLRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLLRRRL ++ pentadecicTowerSymmNodeBlocks_LLRRRR

def pentadecicTowerSymmNodeBlocks_LLRR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LLRRL ++ pentadecicTowerSymmNodeBlocks_LLRRR

def pentadecicTowerSymmNodeBlocks_LLR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LLRL ++ pentadecicTowerSymmNodeBlocks_LLRR

def pentadecicTowerSymmNodeBlocks_LL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LLL ++ pentadecicTowerSymmNodeBlocks_LLR

def pentadecicTowerSymmNodeBlocks_LRLLL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLRLLLR ++ pentadecicTowerSymmBlocks_LLRLLRL

def pentadecicTowerSymmNodeBlocks_LRLLR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLRLLRR ++ pentadecicTowerSymmBlocks_LLRLRLL

def pentadecicTowerSymmNodeBlocks_LRLL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LRLLL ++ pentadecicTowerSymmNodeBlocks_LRLLR

def pentadecicTowerSymmNodeBlocks_LRLRL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLRLRLR ++ pentadecicTowerSymmBlocks_LLRLRRL

def pentadecicTowerSymmNodeBlocks_LRLRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLRRLLL ++ pentadecicTowerSymmBlocks_LLRRLLR

def pentadecicTowerSymmNodeBlocks_LRLRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLRLRRR ++ pentadecicTowerSymmNodeBlocks_LRLRRR

def pentadecicTowerSymmNodeBlocks_LRLR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LRLRL ++ pentadecicTowerSymmNodeBlocks_LRLRR

def pentadecicTowerSymmNodeBlocks_LRL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LRLL ++ pentadecicTowerSymmNodeBlocks_LRLR

def pentadecicTowerSymmNodeBlocks_LRRLL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLRRLRL ++ pentadecicTowerSymmBlocks_LLRRLRR

def pentadecicTowerSymmNodeBlocks_LRRLR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLRRRLL ++ pentadecicTowerSymmBlocks_LLRRRLR

def pentadecicTowerSymmNodeBlocks_LRRL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LRRLL ++ pentadecicTowerSymmNodeBlocks_LRRLR

def pentadecicTowerSymmNodeBlocks_LRRRL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LLRRRRL ++ pentadecicTowerSymmBlocks_LLRRRRR

def pentadecicTowerSymmNodeBlocks_LRRRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLLLLR ++ pentadecicTowerSymmBlocks_LRLLLRL

def pentadecicTowerSymmNodeBlocks_LRRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLLLLL ++ pentadecicTowerSymmNodeBlocks_LRRRRR

def pentadecicTowerSymmNodeBlocks_LRRR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LRRRL ++ pentadecicTowerSymmNodeBlocks_LRRRR

def pentadecicTowerSymmNodeBlocks_LRR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LRRL ++ pentadecicTowerSymmNodeBlocks_LRRR

def pentadecicTowerSymmNodeBlocks_LR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LRL ++ pentadecicTowerSymmNodeBlocks_LRR

def pentadecicTowerSymmNodeBlocks_L : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_LL ++ pentadecicTowerSymmNodeBlocks_LR

def pentadecicTowerSymmNodeBlocks_RLLLL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLLLRR ++ pentadecicTowerSymmBlocks_LRLLRLL

def pentadecicTowerSymmNodeBlocks_RLLLR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLLRLR ++ pentadecicTowerSymmBlocks_LRLLRRL

def pentadecicTowerSymmNodeBlocks_RLLL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RLLLL ++ pentadecicTowerSymmNodeBlocks_RLLLR

def pentadecicTowerSymmNodeBlocks_RLLRL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLLRRR ++ pentadecicTowerSymmBlocks_LRLRLLL

def pentadecicTowerSymmNodeBlocks_RLLRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLRLLR ++ pentadecicTowerSymmBlocks_LRLRLRL

def pentadecicTowerSymmNodeBlocks_RLLR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RLLRL ++ pentadecicTowerSymmNodeBlocks_RLLRR

def pentadecicTowerSymmNodeBlocks_RLL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RLLL ++ pentadecicTowerSymmNodeBlocks_RLLR

def pentadecicTowerSymmNodeBlocks_RLRLL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLRLRR ++ pentadecicTowerSymmBlocks_LRLRRLL

def pentadecicTowerSymmNodeBlocks_RLRLR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLRRLR ++ pentadecicTowerSymmBlocks_LRLRRRL

def pentadecicTowerSymmNodeBlocks_RLRL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RLRLL ++ pentadecicTowerSymmNodeBlocks_RLRLR

def pentadecicTowerSymmNodeBlocks_RLRRL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRLRRRR ++ pentadecicTowerSymmBlocks_LRRLLLL

def pentadecicTowerSymmNodeBlocks_RLRRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRLLRL ++ pentadecicTowerSymmBlocks_LRRLLRR

def pentadecicTowerSymmNodeBlocks_RLRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRLLLR ++ pentadecicTowerSymmNodeBlocks_RLRRRR

def pentadecicTowerSymmNodeBlocks_RLRR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RLRRL ++ pentadecicTowerSymmNodeBlocks_RLRRR

def pentadecicTowerSymmNodeBlocks_RLR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RLRL ++ pentadecicTowerSymmNodeBlocks_RLRR

def pentadecicTowerSymmNodeBlocks_RL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RLL ++ pentadecicTowerSymmNodeBlocks_RLR

def pentadecicTowerSymmNodeBlocks_RRLLL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRLRLL ++ pentadecicTowerSymmBlocks_LRRLRLR

def pentadecicTowerSymmNodeBlocks_RRLLR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRLRRL ++ pentadecicTowerSymmBlocks_LRRLRRR

def pentadecicTowerSymmNodeBlocks_RRLL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RRLLL ++ pentadecicTowerSymmNodeBlocks_RRLLR

def pentadecicTowerSymmNodeBlocks_RRLRL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRRLLL ++ pentadecicTowerSymmBlocks_LRRRLLR

def pentadecicTowerSymmNodeBlocks_RRLRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRRLRR ++ pentadecicTowerSymmBlocks_LRRRRLL

def pentadecicTowerSymmNodeBlocks_RRLRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRRLRL ++ pentadecicTowerSymmNodeBlocks_RRLRRR

def pentadecicTowerSymmNodeBlocks_RRLR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RRLRL ++ pentadecicTowerSymmNodeBlocks_RRLRR

def pentadecicTowerSymmNodeBlocks_RRL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RRLL ++ pentadecicTowerSymmNodeBlocks_RRLR

def pentadecicTowerSymmNodeBlocks_RRRLL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRRRLR ++ pentadecicTowerSymmBlocks_LRRRRRL

def pentadecicTowerSymmNodeBlocks_RRRLR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_LRRRRRR ++ pentadecicTowerSymmBlocks_RLLLLLL

def pentadecicTowerSymmNodeBlocks_RRRL : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RRRLL ++ pentadecicTowerSymmNodeBlocks_RRRLR

def pentadecicTowerSymmNodeBlocks_RRRRL : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_RLLLLLR ++ pentadecicTowerSymmBlocks_RLLLLRL

def pentadecicTowerSymmNodeBlocks_RRRRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_RLLLRLL ++ pentadecicTowerSymmBlocks_RLLLRLR

def pentadecicTowerSymmNodeBlocks_RRRRR : List (Nat × Nat) :=
  pentadecicTowerSymmBlocks_RLLLLRR ++ pentadecicTowerSymmNodeBlocks_RRRRRR

def pentadecicTowerSymmNodeBlocks_RRRR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RRRRL ++ pentadecicTowerSymmNodeBlocks_RRRRR

def pentadecicTowerSymmNodeBlocks_RRR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RRRL ++ pentadecicTowerSymmNodeBlocks_RRRR

def pentadecicTowerSymmNodeBlocks_RR : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RRL ++ pentadecicTowerSymmNodeBlocks_RRR

def pentadecicTowerSymmNodeBlocks_R : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_RL ++ pentadecicTowerSymmNodeBlocks_RR

def pentadecicTowerAllSymmBlocks : List (Nat × Nat) :=
  pentadecicTowerSymmNodeBlocks_L ++ pentadecicTowerSymmNodeBlocks_R

def pentadecicTowerRects_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 0, 64), (0, 128, 64, 64)]

def pentadecicTowerRects_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 128, 64), (0, 256, 192, 64)]

def pentadecicTowerRects_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 256, 64)]

def pentadecicTowerRects_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 320, 64)]

def pentadecicTowerRects_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 384, 64)]

def pentadecicTowerRects_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 448, 64)]

def pentadecicTowerRects_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 512, 64)]

def pentadecicTowerRects_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 640, 576, 64)]

def pentadecicTowerRects_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 640, 64)]

def pentadecicTowerRects_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 767, 704, 64)]

def pentadecicTowerRects_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(767, 1, 704, 64), (0, 800, 768, 32)]

def pentadecicTowerRects_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 832, 800, 32)]

def pentadecicTowerRects_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 864, 832, 32)]

def pentadecicTowerRects_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 864, 32)]

def pentadecicTowerRects_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 928, 896, 32)]

def pentadecicTowerRects_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 928, 32)]

def pentadecicTowerRects_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 992, 960, 32)]

def pentadecicTowerRects_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1024, 992, 32)]

def pentadecicTowerRects_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1024, 64)]

def pentadecicTowerRects_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1152, 1088, 64)]

def pentadecicTowerRects_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1216, 1152, 64)]

def pentadecicTowerRects_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1280, 1216, 64)]

def pentadecicTowerRects_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1344, 1280, 64)]

def pentadecicTowerRects_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1408, 1344, 64)]

def pentadecicTowerRects_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1472, 1408, 64)]

def pentadecicTowerRects_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1536, 1472, 64)]

def pentadecicTowerRects_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1600, 1536, 64)]

def pentadecicTowerRects_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1664, 1600, 64)]

def pentadecicTowerRects_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1728, 1664, 64)]

def pentadecicTowerRects_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1792, 1728, 64), (0, 1856, 1792, 64)]

def pentadecicTowerRects_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1920, 1856, 64)]

def pentadecicTowerRects_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1984, 1920, 64)]

def pentadecicTowerRects_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2048, 1984, 64)]

def pentadecicTowerRects_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2112, 2048, 64)]

def pentadecicTowerRects_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2176, 2112, 64)]

def pentadecicTowerRects_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2240, 2176, 64)]

def pentadecicTowerRects_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2304, 2240, 64)]

def pentadecicTowerRects_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2336, 2304, 32)]

def pentadecicTowerRects_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2368, 2336, 32)]

def pentadecicTowerRects_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2432, 2368, 64)]

def pentadecicTowerRects_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2496, 2432, 64)]

def pentadecicTowerRects_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2560, 2496, 64)]

def pentadecicTowerRects_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2624, 2560, 64)]

def pentadecicTowerRects_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2688, 2624, 64)]

def pentadecicTowerRects_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2752, 2688, 64)]

def pentadecicTowerRects_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2816, 2752, 64)]

def pentadecicTowerRects_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2880, 2816, 64)]

def pentadecicTowerRects_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2944, 2880, 64)]

def pentadecicTowerRects_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3008, 2944, 64), (0, 3072, 3008, 64)]

def pentadecicTowerRects_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3136, 3072, 64)]

def pentadecicTowerRects_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3200, 3136, 64)]

def pentadecicTowerRects_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3232, 3200, 32)]

def pentadecicTowerRects_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3264, 3232, 32)]

def pentadecicTowerRects_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3328, 3264, 64)]

def pentadecicTowerRects_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3392, 3328, 64)]

def pentadecicTowerRects_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3456, 3392, 64)]

def pentadecicTowerRects_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3520, 3456, 64)]

def pentadecicTowerRects_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3552, 3520, 32)]

def pentadecicTowerRects_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3584, 3552, 32)]

def pentadecicTowerRects_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3616, 3584, 32)]

def pentadecicTowerRects_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3648, 3616, 32)]

def pentadecicTowerRects_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3680, 3648, 32)]

def pentadecicTowerRects_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3712, 3680, 32)]

def pentadecicTowerRects_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3744, 3712, 32)]

def pentadecicTowerRects_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3776, 3744, 32)]

def pentadecicTowerRects_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3840, 3776, 64)]

def pentadecicTowerRects_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3872, 3840, 32)]

def pentadecicTowerRects_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3904, 3872, 32)]

def pentadecicTowerRects_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3968, 3904, 64)]

def pentadecicTowerRects_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4000, 3968, 32)]

def pentadecicTowerRects_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4032, 4000, 32)]

def pentadecicTowerRects_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4064, 4032, 32)]

def pentadecicTowerRects_RLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4096, 4064, 32)]

def pentadecicTowerRects_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4128, 4096, 32)]

def pentadecicTowerRects_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4160, 4128, 32)]

def pentadecicTowerRects_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4218, 4160, 64)]

def pentadecicTowerRects_RLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(4218, 6, 4160, 64)]

def pentadecicTowerRects_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4286, 4224, 64)]

def pentadecicTowerRects_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(4286, 2, 4224, 64), (0, 4352, 4288, 64)]

def pentadecicTowerRects_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4416, 4352, 64)]

def pentadecicTowerRects_RLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4480, 4416, 64)]

def pentadecicTowerRects_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4544, 4480, 64)]

def pentadecicTowerRects_RLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4576, 4544, 32)]

def pentadecicTowerRects_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4608, 4576, 32), (0, 4640, 4608, 32)]

def pentadecicTowerRects_RLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4672, 4640, 32)]

def pentadecicTowerRects_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4704, 4672, 32)]

def pentadecicTowerRects_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4736, 4704, 32)]

def pentadecicTowerRects_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4800, 4736, 64)]

def pentadecicTowerRects_RLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4832, 4800, 32)]

def pentadecicTowerRects_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4864, 4832, 32)]

def pentadecicTowerRects_RLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4892, 4864, 28)]

def pentadecicTowerRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLLLL ++ pentadecicTowerRects_LLLLLLR

def pentadecicTowerRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLLRR ++ pentadecicTowerRects_LLLLRLL

def pentadecicTowerRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLLRL ++ pentadecicTowerRectNode_LLLLRR

def pentadecicTowerRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLLL ++ pentadecicTowerRectNode_LLLLR

def pentadecicTowerRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLRRL ++ pentadecicTowerRects_LLLLRRR

def pentadecicTowerRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLRLR ++ pentadecicTowerRectNode_LLLRLR

def pentadecicTowerRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRLLR ++ pentadecicTowerRects_LLLRLRL

def pentadecicTowerRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRLLL ++ pentadecicTowerRectNode_LLLRRR

def pentadecicTowerRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLRL ++ pentadecicTowerRectNode_LLLRR

def pentadecicTowerRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLL ++ pentadecicTowerRectNode_LLLR

def pentadecicTowerRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRLRR ++ pentadecicTowerRects_LLLRRLL

def pentadecicTowerRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRRRL ++ pentadecicTowerRects_LLLRRRR

def pentadecicTowerRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRRLR ++ pentadecicTowerRectNode_LLRLRR

def pentadecicTowerRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRLL ++ pentadecicTowerRectNode_LLRLR

def pentadecicTowerRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLLLR ++ pentadecicTowerRects_LLRLLRL

def pentadecicTowerRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLLLL ++ pentadecicTowerRectNode_LLRRLR

def pentadecicTowerRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLRLL ++ pentadecicTowerRects_LLRLRLR

def pentadecicTowerRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLLRR ++ pentadecicTowerRectNode_LLRRRR

def pentadecicTowerRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRRL ++ pentadecicTowerRectNode_LLRRR

def pentadecicTowerRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRL ++ pentadecicTowerRectNode_LLRR

def pentadecicTowerRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLL ++ pentadecicTowerRectNode_LLR

def pentadecicTowerRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLRRL ++ pentadecicTowerRects_LLRLRRR

def pentadecicTowerRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRLLR ++ pentadecicTowerRects_LLRRLRL

def pentadecicTowerRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRLLL ++ pentadecicTowerRectNode_LRLLRR

def pentadecicTowerRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLLL ++ pentadecicTowerRectNode_LRLLR

def pentadecicTowerRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRRLL ++ pentadecicTowerRects_LLRRRLR

def pentadecicTowerRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRLRR ++ pentadecicTowerRectNode_LRLRLR

def pentadecicTowerRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRRRR ++ pentadecicTowerRects_LRLLLLL

def pentadecicTowerRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRRRL ++ pentadecicTowerRectNode_LRLRRR

def pentadecicTowerRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLRL ++ pentadecicTowerRectNode_LRLRR

def pentadecicTowerRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLL ++ pentadecicTowerRectNode_LRLR

def pentadecicTowerRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLLRL ++ pentadecicTowerRects_LRLLLRR

def pentadecicTowerRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLLLR ++ pentadecicTowerRectNode_LRRLLR

def pentadecicTowerRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLRLR ++ pentadecicTowerRects_LRLLRRL

def pentadecicTowerRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLRLL ++ pentadecicTowerRectNode_LRRLRR

def pentadecicTowerRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRLL ++ pentadecicTowerRectNode_LRRLR

def pentadecicTowerRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLLL ++ pentadecicTowerRects_LRLRLLR

def pentadecicTowerRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLRRR ++ pentadecicTowerRectNode_LRRRLR

def pentadecicTowerRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLRR ++ pentadecicTowerRects_LRLRRLL

def pentadecicTowerRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLRL ++ pentadecicTowerRectNode_LRRRRR

def pentadecicTowerRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRRL ++ pentadecicTowerRectNode_LRRRR

def pentadecicTowerRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRL ++ pentadecicTowerRectNode_LRRR

def pentadecicTowerRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRL ++ pentadecicTowerRectNode_LRR

def pentadecicTowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LL ++ pentadecicTowerRectNode_LR

def pentadecicTowerRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRRLR ++ pentadecicTowerRects_LRLRRRL

def pentadecicTowerRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLLLL ++ pentadecicTowerRects_LRRLLLR

def pentadecicTowerRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRRRR ++ pentadecicTowerRectNode_RLLLRR

def pentadecicTowerRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLLL ++ pentadecicTowerRectNode_RLLLR

def pentadecicTowerRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLLRR ++ pentadecicTowerRects_LRRLRLL

def pentadecicTowerRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLLRL ++ pentadecicTowerRectNode_RLLRLR

def pentadecicTowerRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLRRL ++ pentadecicTowerRects_LRRLRRR

def pentadecicTowerRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLRLR ++ pentadecicTowerRectNode_RLLRRR

def pentadecicTowerRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLRL ++ pentadecicTowerRectNode_RLLRR

def pentadecicTowerRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLL ++ pentadecicTowerRectNode_RLLR

def pentadecicTowerRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRLLR ++ pentadecicTowerRects_LRRRLRL

def pentadecicTowerRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRLLL ++ pentadecicTowerRectNode_RLRLLR

def pentadecicTowerRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRRLL ++ pentadecicTowerRects_LRRRRLR

def pentadecicTowerRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRLRR ++ pentadecicTowerRectNode_RLRLRR

def pentadecicTowerRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRLL ++ pentadecicTowerRectNode_RLRLR

def pentadecicTowerRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRRRR ++ pentadecicTowerRects_RLLLLLL

def pentadecicTowerRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRRRL ++ pentadecicTowerRectNode_RLRRLR

def pentadecicTowerRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLLRL ++ pentadecicTowerRects_RLLLLRR

def pentadecicTowerRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLLLR ++ pentadecicTowerRectNode_RLRRRR

def pentadecicTowerRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRRL ++ pentadecicTowerRectNode_RLRRR

def pentadecicTowerRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRL ++ pentadecicTowerRectNode_RLRR

def pentadecicTowerRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLL ++ pentadecicTowerRectNode_RLR

def pentadecicTowerRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRLL ++ pentadecicTowerRects_RLLLRLR

def pentadecicTowerRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRRR ++ pentadecicTowerRects_RLLRLLL

def pentadecicTowerRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRRL ++ pentadecicTowerRectNode_RRLLRR

def pentadecicTowerRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLLL ++ pentadecicTowerRectNode_RRLLR

def pentadecicTowerRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRLRL ++ pentadecicTowerRects_RLLRLRR

def pentadecicTowerRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRLLR ++ pentadecicTowerRectNode_RRLRLR

def pentadecicTowerRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRRLR ++ pentadecicTowerRects_RLLRRRL

def pentadecicTowerRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRRLL ++ pentadecicTowerRectNode_RRLRRR

def pentadecicTowerRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLRL ++ pentadecicTowerRectNode_RRLRR

def pentadecicTowerRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLL ++ pentadecicTowerRectNode_RRLR

def pentadecicTowerRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLLLL ++ pentadecicTowerRects_RLRLLLR

def pentadecicTowerRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRRRR ++ pentadecicTowerRectNode_RRRLLR

def pentadecicTowerRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLLRR ++ pentadecicTowerRects_RLRLRLL

def pentadecicTowerRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLLRL ++ pentadecicTowerRectNode_RRRLRR

def pentadecicTowerRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRRLL ++ pentadecicTowerRectNode_RRRLR

def pentadecicTowerRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLRRL ++ pentadecicTowerRects_RLRLRRR

def pentadecicTowerRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLRLR ++ pentadecicTowerRectNode_RRRRLR

def pentadecicTowerRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRRLLR ++ pentadecicTowerRects_RLRRLRL

def pentadecicTowerRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRRLLL ++ pentadecicTowerRectNode_RRRRRR

def pentadecicTowerRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRRRL ++ pentadecicTowerRectNode_RRRRR

def pentadecicTowerRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRRL ++ pentadecicTowerRectNode_RRRR

def pentadecicTowerRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRL ++ pentadecicTowerRectNode_RRR

def pentadecicTowerRectNode_R : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RL ++ pentadecicTowerRectNode_RR

def pentadecicTowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_L ++ pentadecicTowerRectNode_R

theorem pentadecicTower_sz_cov_ok :
    checkRangeCovers 4892 0 pentadecicTowerSizeChunks = true := by
  decide +kernel

theorem pentadecicTower_sz_batch_ok :
    checkProductSizesBatch 1295 107 4892 decicPrimarySizes quinticPowerSizes
      pentadecicTowerSizes pentadecicTowerRowsPacked pentadecicTowerSizeChunks = true := by
  decide +kernel

theorem pentadecicTower_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem pentadecicTower_symm_cov_ok :
    checkSymmBlocksCover 4892 pentadecicTowerAllSymmBlocks = true := by
  decide +kernel

theorem pentadecicTower_cov_ok :
    checkTileListCovers 4892 pentadecicTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
