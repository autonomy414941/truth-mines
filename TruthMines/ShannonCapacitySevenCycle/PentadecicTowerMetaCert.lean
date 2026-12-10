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

def pentadecicTowerRects_LLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32), (0, 64, 32, 32)]

def pentadecicTowerRects_LLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 64, 32), (0, 128, 96, 32)]

def pentadecicTowerRects_LLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32), (0, 192, 160, 32)]

def pentadecicTowerRects_LLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 224, 192, 32)]

def pentadecicTowerRects_LLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 256, 224, 32)]

def pentadecicTowerRects_LLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 288, 256, 32)]

def pentadecicTowerRects_LLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 304, 288, 16)]

def pentadecicTowerRects_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 304, 16)]

def pentadecicTowerRects_LLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 352, 320, 32)]

def pentadecicTowerRects_LLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 352, 32)]

def pentadecicTowerRects_LLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 416, 384, 32)]

def pentadecicTowerRects_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 416, 32)]

def pentadecicTowerRects_LLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 480, 448, 32)]

def pentadecicTowerRects_LLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 480, 32)]

def pentadecicTowerRects_LLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 544, 512, 32)]

def pentadecicTowerRects_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 544, 32)]

def pentadecicTowerRects_LLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 608, 576, 32)]

def pentadecicTowerRects_LLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 640, 608, 32)]

def pentadecicTowerRects_LLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 656, 640, 16)]

def pentadecicTowerRects_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 672, 656, 16)]

def pentadecicTowerRects_LLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 672, 32)]

def pentadecicTowerRects_LLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 720, 704, 16)]

def pentadecicTowerRects_LLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 736, 720, 16)]

def pentadecicTowerRects_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 736, 32)]

def pentadecicTowerRects_LLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 784, 768, 16)]

def pentadecicTowerRects_LLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 800, 784, 16)]

def pentadecicTowerRects_LLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 832, 800, 32)]

def pentadecicTowerRects_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 848, 832, 16)]

def pentadecicTowerRects_LLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 864, 848, 16)]

def pentadecicTowerRects_LLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 880, 864, 16)]

def pentadecicTowerRects_LLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 880, 16)]

def pentadecicTowerRects_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 912, 896, 16)]

def pentadecicTowerRects_LLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 928, 912, 16)]

def pentadecicTowerRects_LLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 944, 928, 16)]

def pentadecicTowerRects_LLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 944, 16)]

def pentadecicTowerRects_LLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 976, 960, 16)]

def pentadecicTowerRects_LLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 992, 976, 16)]

def pentadecicTowerRects_LLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1008, 992, 16)]

def pentadecicTowerRects_LLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1024, 1008, 16)]

def pentadecicTowerRects_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1040, 1024, 16)]

def pentadecicTowerRects_LLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1040, 16)]

def pentadecicTowerRects_LLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1056, 32)]

def pentadecicTowerRects_LLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1120, 1088, 32)]

def pentadecicTowerRects_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1152, 1120, 32)]

def pentadecicTowerRects_LLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1184, 1152, 32)]

def pentadecicTowerRects_LLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1216, 1184, 32)]

def pentadecicTowerRects_LLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1248, 1216, 32)]

def pentadecicTowerRects_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1280, 1248, 32)]

def pentadecicTowerRects_LLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1312, 1280, 32)]

def pentadecicTowerRects_LLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1344, 1312, 32)]

def pentadecicTowerRects_LLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1376, 1344, 32)]

def pentadecicTowerRects_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1408, 1376, 32)]

def pentadecicTowerRects_LLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1440, 1408, 32)]

def pentadecicTowerRects_LLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1472, 1440, 32)]

def pentadecicTowerRects_LLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1500, 1472, 32)]

def pentadecicTowerRects_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1500, 4, 1472, 32)]

def pentadecicTowerRects_LLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1536, 1504, 32)]

def pentadecicTowerRects_LLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1568, 1536, 32)]

def pentadecicTowerRects_LLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1600, 1568, 32)]

def pentadecicTowerRects_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1632, 1600, 32)]

def pentadecicTowerRects_LLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1664, 1632, 32)]

def pentadecicTowerRects_LLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1696, 1664, 32)]

def pentadecicTowerRects_LLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1728, 1696, 32), (0, 1760, 1728, 32)]

def pentadecicTowerRects_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1792, 1760, 32)]

def pentadecicTowerRects_LRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1824, 1792, 32)]

def pentadecicTowerRects_LRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1856, 1824, 32)]

def pentadecicTowerRects_LRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1888, 1856, 32)]

def pentadecicTowerRects_LRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1920, 1888, 32)]

def pentadecicTowerRects_LRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1952, 1920, 32)]

def pentadecicTowerRects_LRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1984, 1952, 32)]

def pentadecicTowerRects_LRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2016, 1984, 32)]

def pentadecicTowerRects_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2048, 2016, 32)]

def pentadecicTowerRects_LRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2080, 2048, 32)]

def pentadecicTowerRects_LRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2112, 2080, 32)]

def pentadecicTowerRects_LRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2144, 2112, 32)]

def pentadecicTowerRects_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2176, 2144, 32)]

def pentadecicTowerRects_LRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2208, 2176, 32)]

def pentadecicTowerRects_LRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2240, 2208, 32)]

def pentadecicTowerRects_LRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2272, 2240, 32)]

def pentadecicTowerRects_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2304, 2272, 32)]

def pentadecicTowerRects_LRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2320, 2304, 16)]

def pentadecicTowerRects_LRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2336, 2320, 16)]

def pentadecicTowerRects_LRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2352, 2336, 16)]

def pentadecicTowerRects_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2368, 2352, 16)]

def pentadecicTowerRects_LRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2400, 2368, 32)]

def pentadecicTowerRects_LRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2432, 2400, 32)]

def pentadecicTowerRects_LRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2464, 2432, 32)]

def pentadecicTowerRects_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2496, 2464, 32)]

def pentadecicTowerRects_LRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2528, 2496, 32)]

def pentadecicTowerRects_LRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2560, 2528, 32)]

def pentadecicTowerRects_LRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2592, 2560, 32)]

def pentadecicTowerRects_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2608, 2592, 16), (0, 2624, 2608, 16)]

def pentadecicTowerRects_LRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2656, 2624, 32), (0, 2688, 2656, 32)]

def pentadecicTowerRects_LRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2720, 2688, 32)]

def pentadecicTowerRects_LRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2752, 2720, 32)]

def pentadecicTowerRects_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2784, 2752, 32)]

def pentadecicTowerRects_LRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2816, 2784, 32)]

def pentadecicTowerRects_LRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2848, 2816, 32)]

def pentadecicTowerRects_LRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2880, 2848, 32)]

def pentadecicTowerRects_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2912, 2880, 32)]

def pentadecicTowerRects_LRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2944, 2912, 32)]

def pentadecicTowerRects_LRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2976, 2944, 32)]

def pentadecicTowerRects_LRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3008, 2976, 32), (0, 3040, 3008, 32)]

def pentadecicTowerRects_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3072, 3040, 32)]

def pentadecicTowerRects_LRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3104, 3072, 32)]

def pentadecicTowerRects_LRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3136, 3104, 32)]

def pentadecicTowerRects_LRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3168, 3136, 32)]

def pentadecicTowerRects_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3200, 3168, 32)]

def pentadecicTowerRects_LRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3216, 3200, 16)]

def pentadecicTowerRects_LRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3232, 3216, 16)]

def pentadecicTowerRects_LRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3264, 3232, 32)]

def pentadecicTowerRects_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3296, 3264, 32)]

def pentadecicTowerRects_LRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3328, 3296, 32)]

def pentadecicTowerRects_LRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3360, 3328, 32)]

def pentadecicTowerRects_LRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3392, 3360, 32)]

def pentadecicTowerRects_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3288, 3392, 32)]

def pentadecicTowerRects_LRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(3288, 136, 3392, 32)]

def pentadecicTowerRects_LRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3456, 3424, 32)]

def pentadecicTowerRects_LRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3472, 3456, 16), (0, 3488, 3472, 16)]

def pentadecicTowerRects_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3520, 3488, 32)]

def pentadecicTowerRects_LRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3552, 3520, 32)]

def pentadecicTowerRects_LRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3568, 3552, 16)]

def pentadecicTowerRects_LRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3584, 3568, 16)]

def pentadecicTowerRects_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3600, 3584, 16)]

def pentadecicTowerRects_LRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3616, 3600, 16)]

def pentadecicTowerRects_LRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3632, 3616, 16)]

def pentadecicTowerRects_LRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3648, 3632, 16)]

def pentadecicTowerRects_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3664, 3648, 16)]

def pentadecicTowerRects_RLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3680, 3664, 16)]

def pentadecicTowerRects_RLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3712, 3680, 32)]

def pentadecicTowerRects_RLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3728, 3712, 16)]

def pentadecicTowerRects_RLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3744, 3728, 16)]

def pentadecicTowerRects_RLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3760, 3744, 16)]

def pentadecicTowerRects_RLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3776, 3760, 16)]

def pentadecicTowerRects_RLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3808, 3776, 32)]

def pentadecicTowerRects_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3824, 3808, 16)]

def pentadecicTowerRects_RLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3840, 3824, 16)]

def pentadecicTowerRects_RLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3872, 3840, 32)]

def pentadecicTowerRects_RLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3888, 3872, 16)]

def pentadecicTowerRects_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3904, 3888, 16)]

def pentadecicTowerRects_RLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3936, 3904, 32)]

def pentadecicTowerRects_RLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3968, 3936, 32)]

def pentadecicTowerRects_RLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3984, 3968, 16)]

def pentadecicTowerRects_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4000, 3984, 16)]

def pentadecicTowerRects_RLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4027, 4000, 32)]

def pentadecicTowerRects_RLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(4027, 5, 4000, 32), (0, 4048, 4032, 16)]

def pentadecicTowerRects_RLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4064, 4048, 16)]

def pentadecicTowerRects_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4096, 4064, 32)]

def pentadecicTowerRects_RLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4128, 4096, 32)]

def pentadecicTowerRects_RLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4114, 4128, 32)]

def pentadecicTowerRects_RLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(4114, 46, 4128, 32)]

def pentadecicTowerRects_RLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4179, 4160, 32)]

def pentadecicTowerRects_RLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(4179, 13, 4160, 32), (0, 4208, 4192, 16)]

def pentadecicTowerRects_RLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4224, 4208, 16)]

def pentadecicTowerRects_RLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4240, 4224, 16)]

def pentadecicTowerRects_RLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4256, 4240, 16)]

def pentadecicTowerRects_RLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4288, 4256, 32)]

def pentadecicTowerRects_RLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4304, 4288, 16), (0, 4320, 4304, 16)]

def pentadecicTowerRects_RLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4352, 4320, 32)]

def pentadecicTowerRects_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4384, 4352, 32)]

def pentadecicTowerRects_RLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4416, 4384, 32)]

def pentadecicTowerRects_RLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4448, 4416, 32)]

def pentadecicTowerRects_RLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4480, 4448, 32)]

def pentadecicTowerRects_RLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4512, 4480, 32)]

def pentadecicTowerRects_RLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4544, 4512, 32)]

def pentadecicTowerRects_RLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4557, 4544, 32)]

def pentadecicTowerRects_RLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(4557, 19, 4544, 32), (0, 4608, 4576, 32)]

def pentadecicTowerRects_RLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4640, 4608, 32)]

def pentadecicTowerRects_RLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4656, 4640, 16)]

def pentadecicTowerRects_RLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4672, 4656, 16)]

def pentadecicTowerRects_RLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4704, 4672, 32)]

def pentadecicTowerRects_RLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4720, 4704, 16)]

def pentadecicTowerRects_RLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4736, 4720, 16)]

def pentadecicTowerRects_RLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4768, 4736, 32)]

def pentadecicTowerRects_RLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4800, 4768, 32)]

def pentadecicTowerRects_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4832, 4800, 32)]

def pentadecicTowerRects_RLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4848, 4832, 16)]

def pentadecicTowerRects_RLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4864, 4848, 16)]

def pentadecicTowerRects_RLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4892, 4864, 28)]

def pentadecicTowerRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLLLLL ++ pentadecicTowerRects_LLLLLLLR

def pentadecicTowerRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLLLRR ++ pentadecicTowerRects_LLLLLRLL

def pentadecicTowerRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLLLRL ++ pentadecicTowerRectNode_LLLLLRR

def pentadecicTowerRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLLLL ++ pentadecicTowerRectNode_LLLLLR

def pentadecicTowerRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLLRRL ++ pentadecicTowerRects_LLLLLRRR

def pentadecicTowerRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLLRLR ++ pentadecicTowerRectNode_LLLLRLR

def pentadecicTowerRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLRLLR ++ pentadecicTowerRects_LLLLRLRL

def pentadecicTowerRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLRLLL ++ pentadecicTowerRectNode_LLLLRRR

def pentadecicTowerRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLLRL ++ pentadecicTowerRectNode_LLLLRR

def pentadecicTowerRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLLL ++ pentadecicTowerRectNode_LLLLR

def pentadecicTowerRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLRLRR ++ pentadecicTowerRects_LLLLRRLL

def pentadecicTowerRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLRRRL ++ pentadecicTowerRects_LLLLRRRR

def pentadecicTowerRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLLRRLR ++ pentadecicTowerRectNode_LLLRLRR

def pentadecicTowerRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLRLL ++ pentadecicTowerRectNode_LLLRLR

def pentadecicTowerRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRLLLR ++ pentadecicTowerRects_LLLRLLRL

def pentadecicTowerRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRLLLL ++ pentadecicTowerRectNode_LLLRRLR

def pentadecicTowerRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRLRLL ++ pentadecicTowerRects_LLLRLRLR

def pentadecicTowerRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRLLRR ++ pentadecicTowerRectNode_LLLRRRR

def pentadecicTowerRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLRRL ++ pentadecicTowerRectNode_LLLRRR

def pentadecicTowerRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLRL ++ pentadecicTowerRectNode_LLLRR

def pentadecicTowerRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLLL ++ pentadecicTowerRectNode_LLLR

def pentadecicTowerRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRLRRL ++ pentadecicTowerRects_LLLRLRRR

def pentadecicTowerRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRRLLR ++ pentadecicTowerRects_LLLRRLRL

def pentadecicTowerRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRRLLL ++ pentadecicTowerRectNode_LLRLLRR

def pentadecicTowerRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRLLL ++ pentadecicTowerRectNode_LLRLLR

def pentadecicTowerRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRRRLL ++ pentadecicTowerRects_LLLRRRLR

def pentadecicTowerRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRRLRR ++ pentadecicTowerRectNode_LLRLRLR

def pentadecicTowerRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRRRRR ++ pentadecicTowerRects_LLRLLLLL

def pentadecicTowerRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLLRRRRL ++ pentadecicTowerRectNode_LLRLRRR

def pentadecicTowerRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRLRL ++ pentadecicTowerRectNode_LLRLRR

def pentadecicTowerRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRLL ++ pentadecicTowerRectNode_LLRLR

def pentadecicTowerRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLLLLR ++ pentadecicTowerRects_LLRLLLRL

def pentadecicTowerRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLLRLL ++ pentadecicTowerRects_LLRLLRLR

def pentadecicTowerRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLLLRR ++ pentadecicTowerRectNode_LLRRLRR

def pentadecicTowerRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRRLL ++ pentadecicTowerRectNode_LLRRLR

def pentadecicTowerRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLLRRR ++ pentadecicTowerRects_LLRLRLLL

def pentadecicTowerRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLLRRL ++ pentadecicTowerRectNode_LLRRRLR

def pentadecicTowerRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLRLRL ++ pentadecicTowerRects_LLRLRLRR

def pentadecicTowerRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLRLLR ++ pentadecicTowerRectNode_LLRRRRR

def pentadecicTowerRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRRRL ++ pentadecicTowerRectNode_LLRRRR

def pentadecicTowerRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRRL ++ pentadecicTowerRectNode_LLRRR

def pentadecicTowerRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLRL ++ pentadecicTowerRectNode_LLRR

def pentadecicTowerRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LLL ++ pentadecicTowerRectNode_LLR

def pentadecicTowerRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLRRLL ++ pentadecicTowerRects_LLRLRRLR

def pentadecicTowerRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLRRRR ++ pentadecicTowerRects_LLRRLLLL

def pentadecicTowerRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRLRRRL ++ pentadecicTowerRectNode_LRLLLRR

def pentadecicTowerRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLLLL ++ pentadecicTowerRectNode_LRLLLR

def pentadecicTowerRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRLLRL ++ pentadecicTowerRects_LLRRLLRR

def pentadecicTowerRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRLLLR ++ pentadecicTowerRectNode_LRLLRLR

def pentadecicTowerRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRLRLR ++ pentadecicTowerRects_LLRRLRRL

def pentadecicTowerRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRLRLL ++ pentadecicTowerRectNode_LRLLRRR

def pentadecicTowerRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLLRL ++ pentadecicTowerRectNode_LRLLRR

def pentadecicTowerRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLLL ++ pentadecicTowerRectNode_LRLLR

def pentadecicTowerRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRLRRR ++ pentadecicTowerRects_LLRRRLLL

def pentadecicTowerRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRRLRL ++ pentadecicTowerRects_LLRRRLRR

def pentadecicTowerRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRRLLR ++ pentadecicTowerRectNode_LRLRLRR

def pentadecicTowerRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLRLL ++ pentadecicTowerRectNode_LRLRLR

def pentadecicTowerRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRRRLR ++ pentadecicTowerRects_LLRRRRRL

def pentadecicTowerRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRRRLL ++ pentadecicTowerRectNode_LRLRRLR

def pentadecicTowerRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLLLLL ++ pentadecicTowerRects_LRLLLLLR

def pentadecicTowerRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LLRRRRRR ++ pentadecicTowerRectNode_LRLRRRR

def pentadecicTowerRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLRRL ++ pentadecicTowerRectNode_LRLRRR

def pentadecicTowerRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLRL ++ pentadecicTowerRectNode_LRLRR

def pentadecicTowerRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRLL ++ pentadecicTowerRectNode_LRLR

def pentadecicTowerRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLLLRL ++ pentadecicTowerRects_LRLLLLRR

def pentadecicTowerRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLLRLR ++ pentadecicTowerRects_LRLLLRRL

def pentadecicTowerRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLLRLL ++ pentadecicTowerRectNode_LRRLLRR

def pentadecicTowerRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRLLL ++ pentadecicTowerRectNode_LRRLLR

def pentadecicTowerRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLRLLL ++ pentadecicTowerRects_LRLLRLLR

def pentadecicTowerRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLLRRR ++ pentadecicTowerRectNode_LRRLRLR

def pentadecicTowerRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLRLRR ++ pentadecicTowerRects_LRLLRRLL

def pentadecicTowerRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLRLRL ++ pentadecicTowerRectNode_LRRLRRR

def pentadecicTowerRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRLRL ++ pentadecicTowerRectNode_LRRLRR

def pentadecicTowerRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRLL ++ pentadecicTowerRectNode_LRRLR

def pentadecicTowerRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLRRRL ++ pentadecicTowerRects_LRLLRRRR

def pentadecicTowerRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLLRRLR ++ pentadecicTowerRectNode_LRRRLLR

def pentadecicTowerRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLLLR ++ pentadecicTowerRects_LRLRLLRL

def pentadecicTowerRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLLLL ++ pentadecicTowerRectNode_LRRRLRR

def pentadecicTowerRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRRLL ++ pentadecicTowerRectNode_LRRRLR

def pentadecicTowerRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLRLL ++ pentadecicTowerRects_LRLRLRLR

def pentadecicTowerRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLLRR ++ pentadecicTowerRectNode_LRRRRLR

def pentadecicTowerRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLRRR ++ pentadecicTowerRects_LRLRRLLL

def pentadecicTowerRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRLRRL ++ pentadecicTowerRectNode_LRRRRRR

def pentadecicTowerRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRRRL ++ pentadecicTowerRectNode_LRRRRR

def pentadecicTowerRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRRL ++ pentadecicTowerRectNode_LRRRR

def pentadecicTowerRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRRL ++ pentadecicTowerRectNode_LRRR

def pentadecicTowerRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LRL ++ pentadecicTowerRectNode_LRR

def pentadecicTowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_LL ++ pentadecicTowerRectNode_LR

def pentadecicTowerRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRRLLR ++ pentadecicTowerRects_LRLRRLRL

def pentadecicTowerRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRRRLL ++ pentadecicTowerRects_LRLRRRLR

def pentadecicTowerRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRRLRR ++ pentadecicTowerRectNode_RLLLLRR

def pentadecicTowerRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLLLL ++ pentadecicTowerRectNode_RLLLLR

def pentadecicTowerRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRRRRR ++ pentadecicTowerRects_LRRLLLLL

def pentadecicTowerRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRLRRRRL ++ pentadecicTowerRectNode_RLLLRLR

def pentadecicTowerRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLLLRL ++ pentadecicTowerRects_LRRLLLRR

def pentadecicTowerRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLLLLR ++ pentadecicTowerRectNode_RLLLRRR

def pentadecicTowerRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLLRL ++ pentadecicTowerRectNode_RLLLRR

def pentadecicTowerRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLLL ++ pentadecicTowerRectNode_RLLLR

def pentadecicTowerRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLLRLL ++ pentadecicTowerRects_LRRLLRLR

def pentadecicTowerRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLLRRR ++ pentadecicTowerRects_LRRLRLLL

def pentadecicTowerRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLLRRL ++ pentadecicTowerRectNode_RLLRLRR

def pentadecicTowerRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLRLL ++ pentadecicTowerRectNode_RLLRLR

def pentadecicTowerRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLRLRL ++ pentadecicTowerRects_LRRLRLRR

def pentadecicTowerRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLRLLR ++ pentadecicTowerRectNode_RLLRRLR

def pentadecicTowerRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLRRLR ++ pentadecicTowerRects_LRRLRRRL

def pentadecicTowerRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLRRLL ++ pentadecicTowerRectNode_RLLRRRR

def pentadecicTowerRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLRRL ++ pentadecicTowerRectNode_RLLRRR

def pentadecicTowerRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLRL ++ pentadecicTowerRectNode_RLLRR

def pentadecicTowerRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLLL ++ pentadecicTowerRectNode_RLLR

def pentadecicTowerRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRLRRRR ++ pentadecicTowerRects_LRRRLLLL

def pentadecicTowerRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRLLRL ++ pentadecicTowerRects_LRRRLLRR

def pentadecicTowerRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRLLLR ++ pentadecicTowerRectNode_RLRLLRR

def pentadecicTowerRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRLLL ++ pentadecicTowerRectNode_RLRLLR

def pentadecicTowerRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRLRLR ++ pentadecicTowerRects_LRRRLRRL

def pentadecicTowerRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRLRLL ++ pentadecicTowerRectNode_RLRLRLR

def pentadecicTowerRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRRLLL ++ pentadecicTowerRects_LRRRRLLR

def pentadecicTowerRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRLRRR ++ pentadecicTowerRectNode_RLRLRRR

def pentadecicTowerRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRLRL ++ pentadecicTowerRectNode_RLRLRR

def pentadecicTowerRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRLL ++ pentadecicTowerRectNode_RLRLR

def pentadecicTowerRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRRLRR ++ pentadecicTowerRects_LRRRRRLL

def pentadecicTowerRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRRLRL ++ pentadecicTowerRectNode_RLRRLLR

def pentadecicTowerRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRRRRL ++ pentadecicTowerRects_LRRRRRRR

def pentadecicTowerRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_LRRRRRLR ++ pentadecicTowerRectNode_RLRRLRR

def pentadecicTowerRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRRLL ++ pentadecicTowerRectNode_RLRRLR

def pentadecicTowerRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLLLLR ++ pentadecicTowerRects_RLLLLLRL

def pentadecicTowerRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLLLLL ++ pentadecicTowerRectNode_RLRRRLR

def pentadecicTowerRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLLRLL ++ pentadecicTowerRects_RLLLLRLR

def pentadecicTowerRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLLLRR ++ pentadecicTowerRectNode_RLRRRRR

def pentadecicTowerRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRRRL ++ pentadecicTowerRectNode_RLRRRR

def pentadecicTowerRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRRL ++ pentadecicTowerRectNode_RLRRR

def pentadecicTowerRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLRL ++ pentadecicTowerRectNode_RLRR

def pentadecicTowerRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RLL ++ pentadecicTowerRectNode_RLR

def pentadecicTowerRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLLRRL ++ pentadecicTowerRects_RLLLLRRR

def pentadecicTowerRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRLLR ++ pentadecicTowerRects_RLLLRLRL

def pentadecicTowerRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRLLL ++ pentadecicTowerRectNode_RRLLLRR

def pentadecicTowerRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLLLL ++ pentadecicTowerRectNode_RRLLLR

def pentadecicTowerRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRRLL ++ pentadecicTowerRects_RLLLRRLR

def pentadecicTowerRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRLRR ++ pentadecicTowerRectNode_RRLLRLR

def pentadecicTowerRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRRRR ++ pentadecicTowerRects_RLLRLLLL

def pentadecicTowerRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLLRRRL ++ pentadecicTowerRectNode_RRLLRRR

def pentadecicTowerRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLLRL ++ pentadecicTowerRectNode_RRLLRR

def pentadecicTowerRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLLL ++ pentadecicTowerRectNode_RRLLR

def pentadecicTowerRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRLLLR ++ pentadecicTowerRects_RLLRLLRL

def pentadecicTowerRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRLRLL ++ pentadecicTowerRects_RLLRLRLR

def pentadecicTowerRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRLLRR ++ pentadecicTowerRectNode_RRLRLRR

def pentadecicTowerRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLRLL ++ pentadecicTowerRectNode_RRLRLR

def pentadecicTowerRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRLRRR ++ pentadecicTowerRects_RLLRRLLL

def pentadecicTowerRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRLRRL ++ pentadecicTowerRectNode_RRLRRLR

def pentadecicTowerRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRRLRL ++ pentadecicTowerRects_RLLRRLRR

def pentadecicTowerRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRRLLR ++ pentadecicTowerRectNode_RRLRRRR

def pentadecicTowerRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLRRL ++ pentadecicTowerRectNode_RRLRRR

def pentadecicTowerRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLRL ++ pentadecicTowerRectNode_RRLRR

def pentadecicTowerRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRLL ++ pentadecicTowerRectNode_RRLR

def pentadecicTowerRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRRRLL ++ pentadecicTowerRects_RLLRRRLR

def pentadecicTowerRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRRRRR ++ pentadecicTowerRects_RLRLLLLL

def pentadecicTowerRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLLRRRRL ++ pentadecicTowerRectNode_RRRLLRR

def pentadecicTowerRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRRLLL ++ pentadecicTowerRectNode_RRRLLR

def pentadecicTowerRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLLLRL ++ pentadecicTowerRects_RLRLLLRR

def pentadecicTowerRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLLLLR ++ pentadecicTowerRectNode_RRRLRLR

def pentadecicTowerRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLLRLR ++ pentadecicTowerRects_RLRLLRRL

def pentadecicTowerRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLLRLL ++ pentadecicTowerRectNode_RRRLRRR

def pentadecicTowerRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRRLRL ++ pentadecicTowerRectNode_RRRLRR

def pentadecicTowerRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRRLL ++ pentadecicTowerRectNode_RRRLR

def pentadecicTowerRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLRLLL ++ pentadecicTowerRects_RLRLRLLR

def pentadecicTowerRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLLRRR ++ pentadecicTowerRectNode_RRRRLLR

def pentadecicTowerRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLRLRR ++ pentadecicTowerRects_RLRLRRLL

def pentadecicTowerRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLRLRL ++ pentadecicTowerRectNode_RRRRLRR

def pentadecicTowerRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRRRLL ++ pentadecicTowerRectNode_RRRRLR

def pentadecicTowerRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLRRRL ++ pentadecicTowerRects_RLRLRRRR

def pentadecicTowerRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRLRRLR ++ pentadecicTowerRectNode_RRRRRLR

def pentadecicTowerRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRRLLLR ++ pentadecicTowerRects_RLRRLLRL

def pentadecicTowerRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRects_RLRRLLLL ++ pentadecicTowerRectNode_RRRRRRR

def pentadecicTowerRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  pentadecicTowerRectNode_RRRRRL ++ pentadecicTowerRectNode_RRRRRR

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

theorem pentadecicTower_symm_cov_ok :
    checkSymmBlocksCover 4892 pentadecicTowerAllSymmBlocks = true := by
  decide +kernel

theorem pentadecicTower_cov_ok :
    checkTileListCovers 4892 pentadecicTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
