import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def vigesimalPrimarySizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 512), (1536, 512), (2048, 512), (2560, 512), (3072, 512), (3584, 512), (4096, 512), (4608, 120)]

def vigesimalPrimarySymmBlocks_LLLLLL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def vigesimalPrimarySymmBlocks_LLLLLR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def vigesimalPrimarySymmBlocks_LLLLRL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def vigesimalPrimarySymmBlocks_LLLLRR : List (Nat × Nat) :=
  [(3, 3), (4, 0), (4, 1)]

def vigesimalPrimarySymmBlocks_LLLRLL : List (Nat × Nat) :=
  [(4, 2), (4, 3), (4, 4)]

def vigesimalPrimarySymmBlocks_LLLRLR : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2)]

def vigesimalPrimarySymmBlocks_LLLRRL : List (Nat × Nat) :=
  [(5, 3), (5, 4), (5, 5)]

def vigesimalPrimarySymmBlocks_LLLRRR : List (Nat × Nat) :=
  [(6, 0), (6, 1), (6, 2)]

def vigesimalPrimarySymmBlocks_LLRLLL : List (Nat × Nat) :=
  [(6, 3), (6, 4), (6, 5)]

def vigesimalPrimarySymmBlocks_LLRLLR : List (Nat × Nat) :=
  [(6, 6), (7, 0), (7, 1)]

def vigesimalPrimarySymmBlocks_LLRLRL : List (Nat × Nat) :=
  [(7, 2), (7, 3), (7, 4)]

def vigesimalPrimarySymmBlocks_LLRLRR : List (Nat × Nat) :=
  [(7, 5), (7, 6), (7, 7)]

def vigesimalPrimarySymmBlocks_LLRRLL : List (Nat × Nat) :=
  [(8, 0), (8, 1), (8, 2)]

def vigesimalPrimarySymmBlocks_LLRRLR : List (Nat × Nat) :=
  [(8, 3), (8, 4), (8, 5)]

def vigesimalPrimarySymmBlocks_LLRRRL : List (Nat × Nat) :=
  [(8, 6), (8, 7), (8, 8)]

def vigesimalPrimarySymmBlocks_LLRRRR : List (Nat × Nat) :=
  [(9, 0), (9, 1), (9, 2)]

def vigesimalPrimarySymmBlocks_LRLLLL : List (Nat × Nat) :=
  [(9, 3), (9, 4), (9, 5)]

def vigesimalPrimarySymmBlocks_LRLLLR : List (Nat × Nat) :=
  [(9, 6), (9, 7), (9, 8)]

def vigesimalPrimarySymmBlocks_LRLLRL : List (Nat × Nat) :=
  [(9, 9), (10, 0), (10, 1)]

def vigesimalPrimarySymmBlocks_LRLLRR : List (Nat × Nat) :=
  [(10, 2), (10, 3), (10, 4), (10, 5)]

def vigesimalPrimarySymmBlocks_LRLRLL : List (Nat × Nat) :=
  [(10, 6), (10, 7), (10, 8)]

def vigesimalPrimarySymmBlocks_LRLRLR : List (Nat × Nat) :=
  [(10, 9), (10, 10), (11, 0)]

def vigesimalPrimarySymmBlocks_LRLRRL : List (Nat × Nat) :=
  [(11, 1), (11, 2), (11, 3), (11, 4)]

def vigesimalPrimarySymmBlocks_LRLRRR : List (Nat × Nat) :=
  [(11, 5), (11, 6), (11, 7)]

def vigesimalPrimarySymmBlocks_LRRLLL : List (Nat × Nat) :=
  [(11, 8), (11, 9), (11, 10)]

def vigesimalPrimarySymmBlocks_LRRLLR : List (Nat × Nat) :=
  [(11, 11), (12, 0), (12, 1)]

def vigesimalPrimarySymmBlocks_LRRLRL : List (Nat × Nat) :=
  [(12, 2), (12, 3), (12, 4)]

def vigesimalPrimarySymmBlocks_LRRLRR : List (Nat × Nat) :=
  [(12, 5), (12, 6), (12, 7)]

def vigesimalPrimarySymmBlocks_LRRRLL : List (Nat × Nat) :=
  [(12, 8), (12, 9), (12, 10)]

def vigesimalPrimarySymmBlocks_LRRRLR : List (Nat × Nat) :=
  [(12, 11), (12, 12), (13, 0)]

def vigesimalPrimarySymmBlocks_LRRRRL : List (Nat × Nat) :=
  [(13, 1), (13, 2), (13, 3)]

def vigesimalPrimarySymmBlocks_LRRRRR : List (Nat × Nat) :=
  [(13, 4), (13, 5), (13, 6)]

def vigesimalPrimarySymmBlocks_RLLLLL : List (Nat × Nat) :=
  [(13, 7), (13, 8), (13, 9)]

def vigesimalPrimarySymmBlocks_RLLLLR : List (Nat × Nat) :=
  [(13, 10), (13, 11), (13, 12)]

def vigesimalPrimarySymmBlocks_RLLLRL : List (Nat × Nat) :=
  [(13, 13), (14, 0), (14, 1)]

def vigesimalPrimarySymmBlocks_RLLLRR : List (Nat × Nat) :=
  [(14, 2), (14, 3), (14, 4)]

def vigesimalPrimarySymmBlocks_RLLRLL : List (Nat × Nat) :=
  [(14, 5), (14, 6), (14, 7)]

def vigesimalPrimarySymmBlocks_RLLRLR : List (Nat × Nat) :=
  [(14, 8), (14, 9), (14, 10)]

def vigesimalPrimarySymmBlocks_RLLRRL : List (Nat × Nat) :=
  [(14, 11), (14, 12), (14, 13)]

def vigesimalPrimarySymmBlocks_RLLRRR : List (Nat × Nat) :=
  [(14, 14), (15, 0), (15, 1)]

def vigesimalPrimarySymmBlocks_RLRLLL : List (Nat × Nat) :=
  [(15, 2), (15, 3), (15, 4), (15, 5)]

def vigesimalPrimarySymmBlocks_RLRLLR : List (Nat × Nat) :=
  [(15, 6), (15, 7), (15, 8)]

def vigesimalPrimarySymmBlocks_RLRLRL : List (Nat × Nat) :=
  [(15, 9), (15, 10), (15, 11)]

def vigesimalPrimarySymmBlocks_RLRLRR : List (Nat × Nat) :=
  [(15, 12), (15, 13), (15, 14)]

def vigesimalPrimarySymmBlocks_RLRRLL : List (Nat × Nat) :=
  [(15, 15), (16, 0), (16, 1), (16, 2)]

def vigesimalPrimarySymmBlocks_RLRRLR : List (Nat × Nat) :=
  [(16, 3), (16, 4), (16, 5)]

def vigesimalPrimarySymmBlocks_RLRRRL : List (Nat × Nat) :=
  [(16, 6), (16, 7), (16, 8), (16, 9)]

def vigesimalPrimarySymmBlocks_RLRRRR : List (Nat × Nat) :=
  [(16, 10), (16, 11), (16, 12)]

def vigesimalPrimarySymmBlocks_RRLLLL : List (Nat × Nat) :=
  [(16, 13), (16, 14), (16, 15)]

def vigesimalPrimarySymmBlocks_RRLLLR : List (Nat × Nat) :=
  [(16, 16), (17, 0), (17, 1), (17, 2)]

def vigesimalPrimarySymmBlocks_RRLLRL : List (Nat × Nat) :=
  [(17, 3), (17, 4), (17, 5)]

def vigesimalPrimarySymmBlocks_RRLLRR : List (Nat × Nat) :=
  [(17, 6), (17, 7), (17, 8)]

def vigesimalPrimarySymmBlocks_RRLRLL : List (Nat × Nat) :=
  [(17, 9), (17, 10), (17, 11)]

def vigesimalPrimarySymmBlocks_RRLRLR : List (Nat × Nat) :=
  [(17, 12), (17, 13), (17, 14)]

def vigesimalPrimarySymmBlocks_RRLRRL : List (Nat × Nat) :=
  [(17, 15), (17, 16), (17, 17)]

def vigesimalPrimarySymmBlocks_RRLRRR : List (Nat × Nat) :=
  [(18, 0), (18, 1), (18, 2)]

def vigesimalPrimarySymmBlocks_RRRLLL : List (Nat × Nat) :=
  [(18, 3), (18, 4), (18, 5)]

def vigesimalPrimarySymmBlocks_RRRLLR : List (Nat × Nat) :=
  [(18, 6), (18, 7), (18, 8)]

def vigesimalPrimarySymmBlocks_RRRLRL : List (Nat × Nat) :=
  [(18, 9), (18, 10), (18, 11)]

def vigesimalPrimarySymmBlocks_RRRLRR : List (Nat × Nat) :=
  [(18, 12), (18, 13), (18, 14)]

def vigesimalPrimarySymmBlocks_RRRRLL : List (Nat × Nat) :=
  [(18, 15), (18, 16), (18, 17)]

def vigesimalPrimarySymmBlocks_RRRRLR : List (Nat × Nat) :=
  [(18, 18)]

def vigesimalPrimarySymmNodeBlocks_LLLLR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLLLLR ++ vigesimalPrimarySymmBlocks_LLLLRL

def vigesimalPrimarySymmNodeBlocks_LLLL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLLLLL ++ vigesimalPrimarySymmNodeBlocks_LLLLR

def vigesimalPrimarySymmNodeBlocks_LLLRL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLLLRR ++ vigesimalPrimarySymmBlocks_LLLRLL

def vigesimalPrimarySymmNodeBlocks_LLLRR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLLRLR ++ vigesimalPrimarySymmBlocks_LLLRRL

def vigesimalPrimarySymmNodeBlocks_LLLR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LLLRL ++ vigesimalPrimarySymmNodeBlocks_LLLRR

def vigesimalPrimarySymmNodeBlocks_LLL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LLLL ++ vigesimalPrimarySymmNodeBlocks_LLLR

def vigesimalPrimarySymmNodeBlocks_LLRLL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLLRRR ++ vigesimalPrimarySymmBlocks_LLRLLL

def vigesimalPrimarySymmNodeBlocks_LLRLR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLRLLR ++ vigesimalPrimarySymmBlocks_LLRLRL

def vigesimalPrimarySymmNodeBlocks_LLRL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LLRLL ++ vigesimalPrimarySymmNodeBlocks_LLRLR

def vigesimalPrimarySymmNodeBlocks_LLRRL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLRLRR ++ vigesimalPrimarySymmBlocks_LLRRLL

def vigesimalPrimarySymmNodeBlocks_LLRRR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLRRLR ++ vigesimalPrimarySymmBlocks_LLRRRL

def vigesimalPrimarySymmNodeBlocks_LLRR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LLRRL ++ vigesimalPrimarySymmNodeBlocks_LLRRR

def vigesimalPrimarySymmNodeBlocks_LLR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LLRL ++ vigesimalPrimarySymmNodeBlocks_LLRR

def vigesimalPrimarySymmNodeBlocks_LL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LLL ++ vigesimalPrimarySymmNodeBlocks_LLR

def vigesimalPrimarySymmNodeBlocks_LRLLL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LLRRRR ++ vigesimalPrimarySymmBlocks_LRLLLL

def vigesimalPrimarySymmNodeBlocks_LRLLR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LRLLLR ++ vigesimalPrimarySymmBlocks_LRLLRL

def vigesimalPrimarySymmNodeBlocks_LRLL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LRLLL ++ vigesimalPrimarySymmNodeBlocks_LRLLR

def vigesimalPrimarySymmNodeBlocks_LRLRL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LRLLRR ++ vigesimalPrimarySymmBlocks_LRLRLL

def vigesimalPrimarySymmNodeBlocks_LRLRR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LRLRLR ++ vigesimalPrimarySymmBlocks_LRLRRL

def vigesimalPrimarySymmNodeBlocks_LRLR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LRLRL ++ vigesimalPrimarySymmNodeBlocks_LRLRR

def vigesimalPrimarySymmNodeBlocks_LRL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LRLL ++ vigesimalPrimarySymmNodeBlocks_LRLR

def vigesimalPrimarySymmNodeBlocks_LRRLL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LRLRRR ++ vigesimalPrimarySymmBlocks_LRRLLL

def vigesimalPrimarySymmNodeBlocks_LRRLR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LRRLLR ++ vigesimalPrimarySymmBlocks_LRRLRL

def vigesimalPrimarySymmNodeBlocks_LRRL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LRRLL ++ vigesimalPrimarySymmNodeBlocks_LRRLR

def vigesimalPrimarySymmNodeBlocks_LRRRL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LRRLRR ++ vigesimalPrimarySymmBlocks_LRRRLL

def vigesimalPrimarySymmNodeBlocks_LRRRR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LRRRLR ++ vigesimalPrimarySymmBlocks_LRRRRL

def vigesimalPrimarySymmNodeBlocks_LRRR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LRRRL ++ vigesimalPrimarySymmNodeBlocks_LRRRR

def vigesimalPrimarySymmNodeBlocks_LRR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LRRL ++ vigesimalPrimarySymmNodeBlocks_LRRR

def vigesimalPrimarySymmNodeBlocks_LR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LRL ++ vigesimalPrimarySymmNodeBlocks_LRR

def vigesimalPrimarySymmNodeBlocks_L : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_LL ++ vigesimalPrimarySymmNodeBlocks_LR

def vigesimalPrimarySymmNodeBlocks_RLLLR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RLLLLL ++ vigesimalPrimarySymmBlocks_RLLLLR

def vigesimalPrimarySymmNodeBlocks_RLLL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_LRRRRR ++ vigesimalPrimarySymmNodeBlocks_RLLLR

def vigesimalPrimarySymmNodeBlocks_RLLRL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RLLLRL ++ vigesimalPrimarySymmBlocks_RLLLRR

def vigesimalPrimarySymmNodeBlocks_RLLRR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RLLRLL ++ vigesimalPrimarySymmBlocks_RLLRLR

def vigesimalPrimarySymmNodeBlocks_RLLR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RLLRL ++ vigesimalPrimarySymmNodeBlocks_RLLRR

def vigesimalPrimarySymmNodeBlocks_RLL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RLLL ++ vigesimalPrimarySymmNodeBlocks_RLLR

def vigesimalPrimarySymmNodeBlocks_RLRLL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RLLRRL ++ vigesimalPrimarySymmBlocks_RLLRRR

def vigesimalPrimarySymmNodeBlocks_RLRLR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RLRLLL ++ vigesimalPrimarySymmBlocks_RLRLLR

def vigesimalPrimarySymmNodeBlocks_RLRL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RLRLL ++ vigesimalPrimarySymmNodeBlocks_RLRLR

def vigesimalPrimarySymmNodeBlocks_RLRRL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RLRLRL ++ vigesimalPrimarySymmBlocks_RLRLRR

def vigesimalPrimarySymmNodeBlocks_RLRRR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RLRRLL ++ vigesimalPrimarySymmBlocks_RLRRLR

def vigesimalPrimarySymmNodeBlocks_RLRR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RLRRL ++ vigesimalPrimarySymmNodeBlocks_RLRRR

def vigesimalPrimarySymmNodeBlocks_RLR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RLRL ++ vigesimalPrimarySymmNodeBlocks_RLRR

def vigesimalPrimarySymmNodeBlocks_RL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RLL ++ vigesimalPrimarySymmNodeBlocks_RLR

def vigesimalPrimarySymmNodeBlocks_RRLLL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RLRRRL ++ vigesimalPrimarySymmBlocks_RLRRRR

def vigesimalPrimarySymmNodeBlocks_RRLLR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RRLLLL ++ vigesimalPrimarySymmBlocks_RRLLLR

def vigesimalPrimarySymmNodeBlocks_RRLL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RRLLL ++ vigesimalPrimarySymmNodeBlocks_RRLLR

def vigesimalPrimarySymmNodeBlocks_RRLRL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RRLLRL ++ vigesimalPrimarySymmBlocks_RRLLRR

def vigesimalPrimarySymmNodeBlocks_RRLRR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RRLRLL ++ vigesimalPrimarySymmBlocks_RRLRLR

def vigesimalPrimarySymmNodeBlocks_RRLR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RRLRL ++ vigesimalPrimarySymmNodeBlocks_RRLRR

def vigesimalPrimarySymmNodeBlocks_RRL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RRLL ++ vigesimalPrimarySymmNodeBlocks_RRLR

def vigesimalPrimarySymmNodeBlocks_RRRLL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RRLRRL ++ vigesimalPrimarySymmBlocks_RRLRRR

def vigesimalPrimarySymmNodeBlocks_RRRLR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RRRLLL ++ vigesimalPrimarySymmBlocks_RRRLLR

def vigesimalPrimarySymmNodeBlocks_RRRL : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RRRLL ++ vigesimalPrimarySymmNodeBlocks_RRRLR

def vigesimalPrimarySymmNodeBlocks_RRRRL : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RRRLRL ++ vigesimalPrimarySymmBlocks_RRRLRR

def vigesimalPrimarySymmNodeBlocks_RRRRR : List (Nat × Nat) :=
  vigesimalPrimarySymmBlocks_RRRRLL ++ vigesimalPrimarySymmBlocks_RRRRLR

def vigesimalPrimarySymmNodeBlocks_RRRR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RRRRL ++ vigesimalPrimarySymmNodeBlocks_RRRRR

def vigesimalPrimarySymmNodeBlocks_RRR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RRRL ++ vigesimalPrimarySymmNodeBlocks_RRRR

def vigesimalPrimarySymmNodeBlocks_RR : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RRL ++ vigesimalPrimarySymmNodeBlocks_RRR

def vigesimalPrimarySymmNodeBlocks_R : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_RL ++ vigesimalPrimarySymmNodeBlocks_RR

def vigesimalPrimaryAllSymmBlocks : List (Nat × Nat) :=
  vigesimalPrimarySymmNodeBlocks_L ++ vigesimalPrimarySymmNodeBlocks_R

def vigesimalPrimaryRects_LLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32), (0, 64, 32, 32)]

def vigesimalPrimaryRects_LLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 64, 32)]

def vigesimalPrimaryRects_LLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 96, 32)]

def vigesimalPrimaryRects_LLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32)]

def vigesimalPrimaryRects_LLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 160, 32)]

def vigesimalPrimaryRects_LLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 224, 192, 32)]

def vigesimalPrimaryRects_LLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 256, 224, 32)]

def vigesimalPrimaryRects_LLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 288, 256, 32)]

def vigesimalPrimaryRects_LLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 288, 32)]

def vigesimalPrimaryRects_LLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 352, 320, 32)]

def vigesimalPrimaryRects_LLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 352, 32)]

def vigesimalPrimaryRects_LLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 416, 384, 32), (0, 448, 416, 32)]

def vigesimalPrimaryRects_LLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 480, 448, 32)]

def vigesimalPrimaryRects_LLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 480, 32)]

def vigesimalPrimaryRects_LLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 528, 512, 16)]

def vigesimalPrimaryRects_LLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 544, 528, 16)]

def vigesimalPrimaryRects_LLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 544, 32)]

def vigesimalPrimaryRects_LLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 608, 576, 32)]

def vigesimalPrimaryRects_LLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 624, 608, 16), (0, 640, 624, 16)]

def vigesimalPrimaryRects_LLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 656, 640, 16)]

def vigesimalPrimaryRects_LLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 672, 656, 16)]

def vigesimalPrimaryRects_LLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 672, 32)]

def vigesimalPrimaryRects_LLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 720, 704, 16), (0, 728, 720, 8)]

def vigesimalPrimaryRects_LLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 736, 728, 8)]

def vigesimalPrimaryRects_LLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 491, 736, 32)]

def vigesimalPrimaryRects_LLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(491, 277, 736, 32)]

def vigesimalPrimaryRects_LLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 784, 768, 16)]

def vigesimalPrimaryRects_LLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 800, 784, 16)]

def vigesimalPrimaryRects_LLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 816, 800, 16)]

def vigesimalPrimaryRects_LLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 832, 816, 16)]

def vigesimalPrimaryRects_LLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 864, 832, 32)]

def vigesimalPrimaryRects_LLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 864, 32), (0, 928, 896, 32)]

def vigesimalPrimaryRects_LLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 928, 32)]

def vigesimalPrimaryRects_LLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 992, 960, 32)]

def vigesimalPrimaryRects_LLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1024, 992, 32)]

def vigesimalPrimaryRects_LLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1024, 32)]

def vigesimalPrimaryRects_LLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1072, 1056, 16)]

def vigesimalPrimaryRects_LLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1072, 16)]

def vigesimalPrimaryRects_LLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1104, 1088, 16)]

def vigesimalPrimaryRects_LLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1120, 1104, 16)]

def vigesimalPrimaryRects_LLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1136, 1120, 16), (0, 1144, 1136, 8)]

def vigesimalPrimaryRects_LLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1152, 1144, 8)]

def vigesimalPrimaryRects_LLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1168, 1152, 16)]

def vigesimalPrimaryRects_LLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1184, 1168, 16)]

def vigesimalPrimaryRects_LLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1200, 1184, 16)]

def vigesimalPrimaryRects_LLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1216, 1200, 16)]

def vigesimalPrimaryRects_LLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1232, 1216, 16)]

def vigesimalPrimaryRects_LLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1248, 1232, 16)]

def vigesimalPrimaryRects_LLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1266, 1248, 32)]

def vigesimalPrimaryRects_LLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1266, 14, 1248, 32)]

def vigesimalPrimaryRects_LLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1286, 1280, 16)]

def vigesimalPrimaryRects_LLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1286, 10, 1280, 16), (0, 1312, 1296, 16)]

def vigesimalPrimaryRects_LLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1328, 1312, 16)]

def vigesimalPrimaryRects_LLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1336, 1328, 8), (0, 1344, 1336, 8)]

def vigesimalPrimaryRects_LLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1360, 1344, 16)]

def vigesimalPrimaryRects_LLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1376, 1360, 16)]

def vigesimalPrimaryRects_LLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1392, 1376, 16)]

def vigesimalPrimaryRects_LLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1408, 1392, 16)]

def vigesimalPrimaryRects_LLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1416, 1408, 8)]

def vigesimalPrimaryRects_LLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1424, 1416, 8)]

def vigesimalPrimaryRects_LLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1440, 1424, 16)]

def vigesimalPrimaryRects_LLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1456, 1440, 16)]

def vigesimalPrimaryRects_LLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1472, 1456, 16)]

def vigesimalPrimaryRects_LLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1487, 1472, 16)]

def vigesimalPrimaryRects_LLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1487, 1, 1472, 16), (0, 1504, 1488, 16)]

def vigesimalPrimaryRects_LLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1520, 1504, 16)]

def vigesimalPrimaryRects_LLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1536, 1520, 16)]

def vigesimalPrimaryRects_LLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1552, 1536, 16)]

def vigesimalPrimaryRects_LLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1560, 1552, 8)]

def vigesimalPrimaryRects_LLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1568, 1560, 8)]

def vigesimalPrimaryRects_LLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1576, 1568, 8)]

def vigesimalPrimaryRects_LLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1584, 1576, 8)]

def vigesimalPrimaryRects_LLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1588, 1584, 4)]

def vigesimalPrimaryRects_LLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1592, 1588, 4), (0, 1596, 1592, 4)]

def vigesimalPrimaryRects_LLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1600, 1596, 4)]

def vigesimalPrimaryRects_LLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1124, 1600, 8)]

def vigesimalPrimaryRects_LLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1124, 484, 1600, 8)]

def vigesimalPrimaryRects_LLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1616, 1608, 8)]

def vigesimalPrimaryRects_LLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1624, 1616, 8)]

def vigesimalPrimaryRects_LLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1632, 1624, 8)]

def vigesimalPrimaryRects_LLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1497, 1632, 16)]

def vigesimalPrimaryRects_LLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1497, 151, 1632, 16)]

def vigesimalPrimaryRects_LLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1664, 1648, 16)]

def vigesimalPrimaryRects_LLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1680, 1664, 16)]

def vigesimalPrimaryRects_LLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1696, 1680, 16)]

def vigesimalPrimaryRects_LLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1712, 1696, 16)]

def vigesimalPrimaryRects_LLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1728, 1712, 16)]

def vigesimalPrimaryRects_LLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1736, 1728, 8), (0, 1744, 1736, 8)]

def vigesimalPrimaryRects_LLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1752, 1744, 8)]

def vigesimalPrimaryRects_LLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1760, 1752, 8)]

def vigesimalPrimaryRects_LLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1768, 1760, 8)]

def vigesimalPrimaryRects_LLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1776, 1768, 8)]

def vigesimalPrimaryRects_LLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1784, 1776, 8)]

def vigesimalPrimaryRects_LLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1792, 1784, 8)]

def vigesimalPrimaryRects_LLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1800, 1792, 8)]

def vigesimalPrimaryRects_LLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1808, 1800, 8), (0, 1816, 1808, 8)]

def vigesimalPrimaryRects_LLRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1824, 1816, 8)]

def vigesimalPrimaryRects_LLRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1840, 1824, 16)]

def vigesimalPrimaryRects_LLRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1856, 1840, 16)]

def vigesimalPrimaryRects_LLRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1872, 1856, 16)]

def vigesimalPrimaryRects_LLRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1888, 1872, 16)]

def vigesimalPrimaryRects_LLRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1904, 1888, 16)]

def vigesimalPrimaryRects_LLRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1912, 1904, 8)]

def vigesimalPrimaryRects_LLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1920, 1912, 8)]

def vigesimalPrimaryRects_LLRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1936, 1920, 16)]

def vigesimalPrimaryRects_LLRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1952, 1936, 16)]

def vigesimalPrimaryRects_LLRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1984, 1952, 32)]

def vigesimalPrimaryRects_LLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2000, 1984, 16), (0, 2008, 2000, 8)]

def vigesimalPrimaryRects_LLRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2016, 2008, 8)]

def vigesimalPrimaryRects_LLRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2032, 2016, 16)]

def vigesimalPrimaryRects_LLRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2040, 2032, 8)]

def vigesimalPrimaryRects_LLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2042, 2040, 8)]

def vigesimalPrimaryRects_LLRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(2042, 6, 2040, 8)]

def vigesimalPrimaryRects_LLRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2064, 2048, 16)]

def vigesimalPrimaryRects_LLRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2072, 2064, 8)]

def vigesimalPrimaryRects_LLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2080, 2072, 8)]

def vigesimalPrimaryRects_LLRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2088, 2080, 8)]

def vigesimalPrimaryRects_LLRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1882, 2088, 8)]

def vigesimalPrimaryRects_LLRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1882, 214, 2088, 8)]

def vigesimalPrimaryRects_LLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2104, 2096, 8)]

def vigesimalPrimaryRects_LLRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2108, 2104, 4)]

def vigesimalPrimaryRects_LLRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2112, 2108, 4)]

def vigesimalPrimaryRects_LLRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2128, 2112, 16)]

def vigesimalPrimaryRects_LLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2144, 2128, 16)]

def vigesimalPrimaryRects_LLRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2160, 2144, 16)]

def vigesimalPrimaryRects_LLRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2176, 2160, 16)]

def vigesimalPrimaryRects_LLRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2203, 2176, 32)]

def vigesimalPrimaryRects_LLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(2203, 5, 2176, 32)]

def vigesimalPrimaryRects_LRLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2224, 2208, 16)]

def vigesimalPrimaryRects_LRLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2240, 2224, 16)]

def vigesimalPrimaryRects_LRLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2256, 2240, 16)]

def vigesimalPrimaryRects_LRLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2272, 2256, 16)]

def vigesimalPrimaryRects_LRLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2288, 2272, 16)]

def vigesimalPrimaryRects_LRLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2304, 2288, 16)]

def vigesimalPrimaryRects_LRLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2327, 2304, 32)]

def vigesimalPrimaryRects_LRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(2327, 9, 2304, 32), (0, 2344, 2336, 8)]

def vigesimalPrimaryRects_LRLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2352, 2344, 8)]

def vigesimalPrimaryRects_LRLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2368, 2352, 16)]

def vigesimalPrimaryRects_LRLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2376, 2368, 8)]

def vigesimalPrimaryRects_LRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2384, 2376, 8)]

def vigesimalPrimaryRects_LRLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2400, 2384, 16)]

def vigesimalPrimaryRects_LRLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2416, 2400, 16)]

def vigesimalPrimaryRects_LRLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2432, 2416, 16)]

def vigesimalPrimaryRects_LRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2448, 2432, 16)]

def vigesimalPrimaryRects_LRLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2464, 2448, 16)]

def vigesimalPrimaryRects_LRLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2472, 2464, 8)]

def vigesimalPrimaryRects_LRLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2480, 2472, 8), (0, 2488, 2480, 8)]

def vigesimalPrimaryRects_LRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2496, 2488, 8), (0, 2512, 2496, 16)]

def vigesimalPrimaryRects_LRLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2528, 2512, 16)]

def vigesimalPrimaryRects_LRLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2544, 2528, 16)]

def vigesimalPrimaryRects_LRLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2560, 2544, 16)]

def vigesimalPrimaryRects_LRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2592, 2560, 32)]

def vigesimalPrimaryRects_LRLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2608, 2592, 16)]

def vigesimalPrimaryRects_LRLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2624, 2608, 16)]

def vigesimalPrimaryRects_LRLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2656, 2624, 32)]

def vigesimalPrimaryRects_LRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2688, 2656, 32)]

def vigesimalPrimaryRects_LRLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2704, 2688, 16)]

def vigesimalPrimaryRects_LRLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2720, 2704, 16)]

def vigesimalPrimaryRects_LRLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2736, 2720, 16)]

def vigesimalPrimaryRects_LRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2752, 2736, 16)]

def vigesimalPrimaryRects_LRLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2768, 2752, 16)]

def vigesimalPrimaryRects_LRLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2784, 2768, 16)]

def vigesimalPrimaryRects_LRLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2800, 2784, 16)]

def vigesimalPrimaryRects_LRLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2816, 2800, 16)]

def vigesimalPrimaryRects_LRLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2832, 2816, 16)]

def vigesimalPrimaryRects_LRLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2848, 2832, 16)]

def vigesimalPrimaryRects_LRLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2864, 2848, 16), (0, 2880, 2864, 16)]

def vigesimalPrimaryRects_LRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2888, 2880, 8), (0, 2896, 2888, 8)]

def vigesimalPrimaryRects_LRLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2848, 2896, 16)]

def vigesimalPrimaryRects_LRLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(2848, 64, 2896, 16), (0, 2920, 2912, 8)]

def vigesimalPrimaryRects_LRLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2928, 2920, 8), (0, 2936, 2928, 8)]

def vigesimalPrimaryRects_LRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2944, 2936, 8)]

def vigesimalPrimaryRects_LRLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2960, 2944, 16)]

def vigesimalPrimaryRects_LRLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2976, 2960, 16)]

def vigesimalPrimaryRects_LRLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2984, 2976, 8), (0, 2992, 2984, 8)]

def vigesimalPrimaryRects_LRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3000, 2992, 8)]

def vigesimalPrimaryRects_LRLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3008, 3000, 8)]

def vigesimalPrimaryRects_LRLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3024, 3008, 16)]

def vigesimalPrimaryRects_LRLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3040, 3024, 16)]

def vigesimalPrimaryRects_LRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3048, 3040, 8), (0, 3056, 3048, 8)]

def vigesimalPrimaryRects_LRLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3072, 3056, 16)]

def vigesimalPrimaryRects_LRLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3080, 3072, 8)]

def vigesimalPrimaryRects_LRLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3088, 3080, 8)]

def vigesimalPrimaryRects_LRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3051, 3088, 16)]

def vigesimalPrimaryRects_LRLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(3051, 53, 3088, 16)]

def vigesimalPrimaryRects_LRLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3120, 3104, 16)]

def vigesimalPrimaryRects_LRLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3128, 3120, 8)]

def vigesimalPrimaryRects_LRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3136, 3128, 8)]

def vigesimalPrimaryRects_LRLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3144, 3136, 8)]

def vigesimalPrimaryRects_LRLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3152, 3144, 8)]

def vigesimalPrimaryRects_LRLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3164, 3152, 16)]

def vigesimalPrimaryRects_LRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(3164, 4, 3152, 16), (0, 3184, 3168, 16)]

def vigesimalPrimaryRects_LRRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3200, 3184, 16)]

def vigesimalPrimaryRects_LRRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3208, 3200, 8)]

def vigesimalPrimaryRects_LRRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3216, 3208, 8)]

def vigesimalPrimaryRects_LRRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3220, 3216, 4)]

def vigesimalPrimaryRects_LRRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3224, 3220, 4)]

def vigesimalPrimaryRects_LRRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3228, 3224, 4)]

def vigesimalPrimaryRects_LRRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3232, 3228, 4), (0, 3248, 3232, 16)]

def vigesimalPrimaryRects_LRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3264, 3248, 16)]

def vigesimalPrimaryRects_LRRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3280, 3264, 16)]

def vigesimalPrimaryRects_LRRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3284, 3280, 4), (0, 3288, 3284, 4)]

def vigesimalPrimaryRects_LRRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3296, 3288, 8)]

def vigesimalPrimaryRects_LRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2929, 3296, 16)]

def vigesimalPrimaryRects_LRRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(2929, 309, 3296, 16)]

def vigesimalPrimaryRects_LRRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(3238, 74, 3296, 16)]

def vigesimalPrimaryRects_LRRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3320, 3312, 8)]

def vigesimalPrimaryRects_LRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3328, 3320, 8)]

def vigesimalPrimaryRects_LRRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3197, 3328, 32)]

def vigesimalPrimaryRects_LRRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(3197, 163, 3328, 32)]

def vigesimalPrimaryRects_LRRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3376, 3360, 16)]

def vigesimalPrimaryRects_LRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3392, 3376, 16)]

def vigesimalPrimaryRects_LRRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3408, 3392, 16)]

def vigesimalPrimaryRects_LRRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3416, 3408, 8)]

def vigesimalPrimaryRects_LRRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3424, 3416, 8)]

def vigesimalPrimaryRects_LRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3432, 3424, 8)]

def vigesimalPrimaryRects_LRRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3440, 3432, 8), (0, 3444, 3440, 4)]

def vigesimalPrimaryRects_LRRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3448, 3444, 4)]

def vigesimalPrimaryRects_LRRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3456, 3448, 8)]

def vigesimalPrimaryRects_LRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3472, 3456, 16)]

def vigesimalPrimaryRects_LRRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3480, 3472, 8)]

def vigesimalPrimaryRects_LRRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3484, 3480, 4)]

def vigesimalPrimaryRects_LRRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3488, 3484, 4)]

def vigesimalPrimaryRects_LRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3504, 3488, 16)]

def vigesimalPrimaryRects_LRRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3512, 3504, 8)]

def vigesimalPrimaryRects_LRRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3520, 3512, 8)]

def vigesimalPrimaryRects_LRRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3536, 3520, 16)]

def vigesimalPrimaryRects_LRRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3552, 3536, 16)]

def vigesimalPrimaryRects_LRRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3568, 3552, 16)]

def vigesimalPrimaryRects_LRRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3584, 3568, 16)]

def vigesimalPrimaryRects_LRRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3592, 3584, 8), (0, 3596, 3592, 4)]

def vigesimalPrimaryRects_LRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3600, 3596, 4)]

def vigesimalPrimaryRects_LRRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3616, 3600, 16)]

def vigesimalPrimaryRects_LRRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3624, 3616, 8), (0, 3632, 3624, 8)]

def vigesimalPrimaryRects_LRRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3640, 3632, 8)]

def vigesimalPrimaryRects_LRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3648, 3640, 8)]

def vigesimalPrimaryRects_LRRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3656, 3648, 8)]

def vigesimalPrimaryRects_LRRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3664, 3656, 8)]

def vigesimalPrimaryRects_LRRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3680, 3664, 16)]

def vigesimalPrimaryRects_LRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3688, 3680, 8)]

def vigesimalPrimaryRects_LRRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3696, 3688, 8)]

def vigesimalPrimaryRects_LRRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3712, 3696, 16)]

def vigesimalPrimaryRects_LRRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3720, 3712, 8)]

def vigesimalPrimaryRects_LRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3728, 3720, 8)]

def vigesimalPrimaryRects_LRRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3744, 3728, 16)]

def vigesimalPrimaryRects_LRRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3760, 3744, 16)]

def vigesimalPrimaryRects_LRRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3776, 3760, 16)]

def vigesimalPrimaryRects_LRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2777, 3776, 16)]

def vigesimalPrimaryRects_LRRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(2777, 1015, 3776, 16)]

def vigesimalPrimaryRects_LRRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3808, 3792, 16)]

def vigesimalPrimaryRects_LRRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3824, 3808, 16)]

def vigesimalPrimaryRects_LRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3840, 3824, 16)]

def vigesimalPrimaryRects_LRRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3848, 3840, 8), (0, 3856, 3848, 8)]

def vigesimalPrimaryRects_LRRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3872, 3856, 16)]

def vigesimalPrimaryRects_LRRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3880, 3872, 8)]

def vigesimalPrimaryRects_LRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3888, 3880, 8), (0, 3896, 3888, 8)]

def vigesimalPrimaryRects_RLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3904, 3896, 8)]

def vigesimalPrimaryRects_RLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3912, 3904, 8)]

def vigesimalPrimaryRects_RLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3920, 3912, 8)]

def vigesimalPrimaryRects_RLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3936, 3920, 16)]

def vigesimalPrimaryRects_RLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3968, 3936, 32)]

def vigesimalPrimaryRects_RLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2954, 3968, 32)]

def vigesimalPrimaryRects_RLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(2954, 1046, 3968, 32)]

def vigesimalPrimaryRects_RLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4016, 4000, 16)]

def vigesimalPrimaryRects_RLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4032, 4016, 16)]

def vigesimalPrimaryRects_RLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4048, 4032, 16)]

def vigesimalPrimaryRects_RLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4056, 4048, 8)]

def vigesimalPrimaryRects_RLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4064, 4056, 8)]

def vigesimalPrimaryRects_RLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4080, 4064, 16)]

def vigesimalPrimaryRects_RLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4056, 4080, 16)]

def vigesimalPrimaryRects_RLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(4056, 40, 4080, 16)]

def vigesimalPrimaryRects_RLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4112, 4096, 16)]

def vigesimalPrimaryRects_RLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4127, 4112, 16)]

def vigesimalPrimaryRects_RLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(4127, 1, 4112, 16), (0, 4136, 4128, 8)]

def vigesimalPrimaryRects_RLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4144, 4136, 8)]

def vigesimalPrimaryRects_RLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4127, 4144, 16)]

def vigesimalPrimaryRects_RLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(4127, 33, 4144, 16)]

def vigesimalPrimaryRects_RLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4125, 4160, 16)]

def vigesimalPrimaryRects_RLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(4125, 51, 4160, 16)]

def vigesimalPrimaryRects_RLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4184, 4176, 8)]

def vigesimalPrimaryRects_RLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4191, 4184, 8)]

def vigesimalPrimaryRects_RLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(4191, 1, 4184, 8), (0, 4200, 4192, 8)]

def vigesimalPrimaryRects_RLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4208, 4200, 8)]

def vigesimalPrimaryRects_RLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4216, 4208, 8)]

def vigesimalPrimaryRects_RLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4216, 4216, 8)]

def vigesimalPrimaryRects_RLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(4216, 8, 4216, 8), (0, 4232, 4224, 8)]

def vigesimalPrimaryRects_RLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4240, 4232, 8)]

def vigesimalPrimaryRects_RLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4248, 4240, 8)]

def vigesimalPrimaryRects_RLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4256, 4248, 8)]

def vigesimalPrimaryRects_RLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4272, 4256, 16)]

def vigesimalPrimaryRects_RLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4280, 4272, 8), (0, 4288, 4280, 8)]

def vigesimalPrimaryRects_RLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4304, 4288, 16)]

def vigesimalPrimaryRects_RLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4320, 4304, 16)]

def vigesimalPrimaryRects_RLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4328, 4320, 8)]

def vigesimalPrimaryRects_RLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4333, 4328, 8)]

def vigesimalPrimaryRects_RLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(4333, 3, 4328, 8), (0, 4344, 4336, 8)]

def vigesimalPrimaryRects_RLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4348, 4344, 4)]

def vigesimalPrimaryRects_RLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4352, 4348, 4)]

def vigesimalPrimaryRects_RLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4130, 4352, 8)]

def vigesimalPrimaryRects_RLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(4130, 230, 4352, 8)]

def vigesimalPrimaryRects_RLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4364, 4360, 4)]

def vigesimalPrimaryRects_RLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4368, 4364, 4)]

def vigesimalPrimaryRects_RLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4372, 4368, 8)]

def vigesimalPrimaryRects_RLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(4372, 4, 4368, 8), (0, 4384, 4376, 8)]

def vigesimalPrimaryRects_RLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4388, 4384, 4)]

def vigesimalPrimaryRects_RLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4392, 4388, 4)]

def vigesimalPrimaryRects_RLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4400, 4392, 8)]

def vigesimalPrimaryRects_RLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4404, 4400, 4)]

def vigesimalPrimaryRects_RLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4408, 4404, 4)]

def vigesimalPrimaryRects_RLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4412, 4408, 4)]

def vigesimalPrimaryRects_RLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4416, 4412, 4)]

def vigesimalPrimaryRects_RLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3786, 4416, 16)]

def vigesimalPrimaryRects_RLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(3786, 497, 4416, 16)]

def vigesimalPrimaryRects_RLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(4283, 149, 4416, 16)]

def vigesimalPrimaryRects_RLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4440, 4432, 8)]

def vigesimalPrimaryRects_RLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4448, 4440, 8)]

def vigesimalPrimaryRects_RLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4456, 4448, 8)]

def vigesimalPrimaryRects_RLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4464, 4456, 8)]

def vigesimalPrimaryRects_RLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4089, 4464, 16)]

def vigesimalPrimaryRects_RLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(4089, 391, 4464, 16)]

def vigesimalPrimaryRects_RLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4488, 4480, 8)]

def vigesimalPrimaryRects_RLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4496, 4488, 8)]

def vigesimalPrimaryRects_RLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4095, 4496, 16)]

def vigesimalPrimaryRects_RLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(4095, 417, 4496, 16)]

def vigesimalPrimaryRects_RLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4520, 4512, 8)]

def vigesimalPrimaryRects_RLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4528, 4520, 8)]

def vigesimalPrimaryRects_RLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4047, 4528, 8)]

def vigesimalPrimaryRects_RLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(4047, 489, 4528, 8)]

def vigesimalPrimaryRects_RLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4544, 4536, 8)]

def vigesimalPrimaryRects_RLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4552, 4544, 8)]

def vigesimalPrimaryRects_RLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4560, 4552, 8)]

def vigesimalPrimaryRects_RLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4576, 4560, 16)]

def vigesimalPrimaryRects_RLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4584, 4576, 8), (0, 4592, 4584, 8)]

def vigesimalPrimaryRects_RLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3761, 4592, 16)]

def vigesimalPrimaryRects_RLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(3761, 847, 4592, 16)]

def vigesimalPrimaryRects_RLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4616, 4608, 8)]

def vigesimalPrimaryRects_RLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4620, 4616, 4)]

def vigesimalPrimaryRects_RLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4624, 4620, 4)]

def vigesimalPrimaryRects_RLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4632, 4624, 8)]

def vigesimalPrimaryRects_RLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4488, 4632, 8)]

def vigesimalPrimaryRects_RLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(4488, 152, 4632, 8)]

def vigesimalPrimaryRects_RLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3015, 4640, 16)]

def vigesimalPrimaryRects_RLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(3015, 1417, 4640, 16)]

def vigesimalPrimaryRects_RLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(4432, 224, 4640, 16)]

def vigesimalPrimaryRects_RLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4664, 4656, 8)]

def vigesimalPrimaryRects_RLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4672, 4664, 8)]

def vigesimalPrimaryRects_RLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4688, 4672, 16)]

def vigesimalPrimaryRects_RLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4696, 4688, 8)]

def vigesimalPrimaryRects_RLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4704, 4696, 8)]

def vigesimalPrimaryRects_RLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4712, 4704, 8), (0, 4720, 4712, 8)]

def vigesimalPrimaryRects_RLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4728, 4720, 8)]

def vigesimalPrimaryRectNode_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLLLLL ++ vigesimalPrimaryRects_LLLLLLLLR

def vigesimalPrimaryRectNode_LLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLLLRR ++ vigesimalPrimaryRects_LLLLLLRLL

def vigesimalPrimaryRectNode_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLLLRL ++ vigesimalPrimaryRectNode_LLLLLLRR

def vigesimalPrimaryRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLLLL ++ vigesimalPrimaryRectNode_LLLLLLR

def vigesimalPrimaryRectNode_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLLRLR ++ vigesimalPrimaryRects_LLLLLLRRL

def vigesimalPrimaryRectNode_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLRLLL ++ vigesimalPrimaryRects_LLLLLRLLR

def vigesimalPrimaryRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLLRRR ++ vigesimalPrimaryRectNode_LLLLLRRR

def vigesimalPrimaryRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLLRL ++ vigesimalPrimaryRectNode_LLLLLRR

def vigesimalPrimaryRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLLL ++ vigesimalPrimaryRectNode_LLLLLR

def vigesimalPrimaryRectNode_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLRLRL ++ vigesimalPrimaryRects_LLLLLRLRR

def vigesimalPrimaryRectNode_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLRRLR ++ vigesimalPrimaryRects_LLLLLRRRL

def vigesimalPrimaryRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLRRLL ++ vigesimalPrimaryRectNode_LLLLRLRR

def vigesimalPrimaryRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLRLL ++ vigesimalPrimaryRectNode_LLLLRLR

def vigesimalPrimaryRectNode_LLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRLLLL ++ vigesimalPrimaryRects_LLLLRLLLR

def vigesimalPrimaryRectNode_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLRRRR ++ vigesimalPrimaryRectNode_LLLLRRLR

def vigesimalPrimaryRectNode_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRLLRR ++ vigesimalPrimaryRects_LLLLRLRLL

def vigesimalPrimaryRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRLLRL ++ vigesimalPrimaryRectNode_LLLLRRRR

def vigesimalPrimaryRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLRRL ++ vigesimalPrimaryRectNode_LLLLRRR

def vigesimalPrimaryRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLRL ++ vigesimalPrimaryRectNode_LLLLRR

def vigesimalPrimaryRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLL ++ vigesimalPrimaryRectNode_LLLLR

def vigesimalPrimaryRectNode_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRLRLR ++ vigesimalPrimaryRects_LLLLRLRRL

def vigesimalPrimaryRectNode_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRRLLL ++ vigesimalPrimaryRects_LLLLRRLLR

def vigesimalPrimaryRectNode_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRLRRR ++ vigesimalPrimaryRectNode_LLLRLLRR

def vigesimalPrimaryRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRLLL ++ vigesimalPrimaryRectNode_LLLRLLR

def vigesimalPrimaryRectNode_LLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRRLRR ++ vigesimalPrimaryRects_LLLLRRRLL

def vigesimalPrimaryRectNode_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRRLRL ++ vigesimalPrimaryRectNode_LLLRLRLR

def vigesimalPrimaryRectNode_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRRRRL ++ vigesimalPrimaryRects_LLLLRRRRR

def vigesimalPrimaryRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRRRLR ++ vigesimalPrimaryRectNode_LLLRLRRR

def vigesimalPrimaryRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRLRL ++ vigesimalPrimaryRectNode_LLLRLRR

def vigesimalPrimaryRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRLL ++ vigesimalPrimaryRectNode_LLLRLR

def vigesimalPrimaryRectNode_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLLLLL ++ vigesimalPrimaryRects_LLLRLLLLR

def vigesimalPrimaryRectNode_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLLLRR ++ vigesimalPrimaryRects_LLLRLLRLL

def vigesimalPrimaryRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLLLRL ++ vigesimalPrimaryRectNode_LLLRRLRR

def vigesimalPrimaryRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRRLL ++ vigesimalPrimaryRectNode_LLLRRLR

def vigesimalPrimaryRectNode_LLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLLRRL ++ vigesimalPrimaryRects_LLLRLLRRR

def vigesimalPrimaryRectNode_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLLRLR ++ vigesimalPrimaryRectNode_LLLRRRLR

def vigesimalPrimaryRectNode_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLRLLR ++ vigesimalPrimaryRects_LLLRLRLRL

def vigesimalPrimaryRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLRLLL ++ vigesimalPrimaryRectNode_LLLRRRRR

def vigesimalPrimaryRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRRRL ++ vigesimalPrimaryRectNode_LLLRRRR

def vigesimalPrimaryRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRRL ++ vigesimalPrimaryRectNode_LLLRRR

def vigesimalPrimaryRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRL ++ vigesimalPrimaryRectNode_LLLRR

def vigesimalPrimaryRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLL ++ vigesimalPrimaryRectNode_LLLR

def vigesimalPrimaryRectNode_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLRLRR ++ vigesimalPrimaryRects_LLLRLRRLL

def vigesimalPrimaryRectNode_LLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLRRRL ++ vigesimalPrimaryRects_LLLRLRRRR

def vigesimalPrimaryRectNode_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLRRLR ++ vigesimalPrimaryRectNode_LLRLLLRR

def vigesimalPrimaryRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLLLL ++ vigesimalPrimaryRectNode_LLRLLLR

def vigesimalPrimaryRectNode_LLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRLLLR ++ vigesimalPrimaryRects_LLLRRLLRL

def vigesimalPrimaryRectNode_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRLLLL ++ vigesimalPrimaryRectNode_LLRLLRLR

def vigesimalPrimaryRectNode_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRLRLL ++ vigesimalPrimaryRects_LLLRRLRLR

def vigesimalPrimaryRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRLLRR ++ vigesimalPrimaryRectNode_LLRLLRRR

def vigesimalPrimaryRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLLRL ++ vigesimalPrimaryRectNode_LLRLLRR

def vigesimalPrimaryRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLLL ++ vigesimalPrimaryRectNode_LLRLLR

def vigesimalPrimaryRectNode_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRLRRL ++ vigesimalPrimaryRects_LLLRRLRRR

def vigesimalPrimaryRectNode_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRLLR ++ vigesimalPrimaryRects_LLLRRRLRL

def vigesimalPrimaryRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRLLL ++ vigesimalPrimaryRectNode_LLRLRLRR

def vigesimalPrimaryRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLRLL ++ vigesimalPrimaryRectNode_LLRLRLR

def vigesimalPrimaryRectNode_LLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRRLL ++ vigesimalPrimaryRects_LLLRRRRLR

def vigesimalPrimaryRectNode_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRLRR ++ vigesimalPrimaryRectNode_LLRLRRLR

def vigesimalPrimaryRectNode_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRRRR ++ vigesimalPrimaryRects_LLRLLLLLL

def vigesimalPrimaryRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRRRL ++ vigesimalPrimaryRectNode_LLRLRRRR

def vigesimalPrimaryRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLRRL ++ vigesimalPrimaryRectNode_LLRLRRR

def vigesimalPrimaryRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLRL ++ vigesimalPrimaryRectNode_LLRLRR

def vigesimalPrimaryRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLL ++ vigesimalPrimaryRectNode_LLRLR

def vigesimalPrimaryRectNode_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLLLLR ++ vigesimalPrimaryRects_LLRLLLLRL

def vigesimalPrimaryRectNode_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLLRLL ++ vigesimalPrimaryRects_LLRLLLRLR

def vigesimalPrimaryRectNode_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLLLRR ++ vigesimalPrimaryRectNode_LLRRLLRR

def vigesimalPrimaryRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRRLLL ++ vigesimalPrimaryRectNode_LLRRLLR

def vigesimalPrimaryRectNode_LLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLLRRR ++ vigesimalPrimaryRects_LLRLLRLLL

def vigesimalPrimaryRectNode_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLLRRL ++ vigesimalPrimaryRectNode_LLRRLRLR

def vigesimalPrimaryRectNode_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLRLRL ++ vigesimalPrimaryRects_LLRLLRLRR

def vigesimalPrimaryRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLRLLR ++ vigesimalPrimaryRectNode_LLRRLRRR

def vigesimalPrimaryRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRRLRL ++ vigesimalPrimaryRectNode_LLRRLRR

def vigesimalPrimaryRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRRLL ++ vigesimalPrimaryRectNode_LLRRLR

def vigesimalPrimaryRectNode_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLRRLL ++ vigesimalPrimaryRects_LLRLLRRLR

def vigesimalPrimaryRectNode_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLRRRR ++ vigesimalPrimaryRects_LLRLRLLLL

def vigesimalPrimaryRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLRRRL ++ vigesimalPrimaryRectNode_LLRRRLRR

def vigesimalPrimaryRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRRRLL ++ vigesimalPrimaryRectNode_LLRRRLR

def vigesimalPrimaryRectNode_LLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRLLRL ++ vigesimalPrimaryRects_LLRLRLLRR

def vigesimalPrimaryRectNode_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRLLLR ++ vigesimalPrimaryRectNode_LLRRRRLR

def vigesimalPrimaryRectNode_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRLRLR ++ vigesimalPrimaryRects_LLRLRLRRL

def vigesimalPrimaryRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRLRLL ++ vigesimalPrimaryRectNode_LLRRRRRR

def vigesimalPrimaryRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRRRRL ++ vigesimalPrimaryRectNode_LLRRRRR

def vigesimalPrimaryRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRRRL ++ vigesimalPrimaryRectNode_LLRRRR

def vigesimalPrimaryRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRRL ++ vigesimalPrimaryRectNode_LLRRR

def vigesimalPrimaryRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRL ++ vigesimalPrimaryRectNode_LLRR

def vigesimalPrimaryRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLL ++ vigesimalPrimaryRectNode_LLR

def vigesimalPrimaryRectNode_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRLRRR ++ vigesimalPrimaryRects_LLRLRRLLL

def vigesimalPrimaryRectNode_LRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRRLRL ++ vigesimalPrimaryRects_LLRLRRLRR

def vigesimalPrimaryRectNode_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRRLLR ++ vigesimalPrimaryRectNode_LRLLLLRR

def vigesimalPrimaryRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLLLL ++ vigesimalPrimaryRectNode_LRLLLLR

def vigesimalPrimaryRectNode_LRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRRRLR ++ vigesimalPrimaryRects_LLRLRRRRL

def vigesimalPrimaryRectNode_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRRRLL ++ vigesimalPrimaryRectNode_LRLLLRLR

def vigesimalPrimaryRectNode_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLLLLL ++ vigesimalPrimaryRects_LLRRLLLLR

def vigesimalPrimaryRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRRRRR ++ vigesimalPrimaryRectNode_LRLLLRRR

def vigesimalPrimaryRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLLRL ++ vigesimalPrimaryRectNode_LRLLLRR

def vigesimalPrimaryRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLLL ++ vigesimalPrimaryRectNode_LRLLLR

def vigesimalPrimaryRectNode_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLLLRL ++ vigesimalPrimaryRects_LLRRLLLRR

def vigesimalPrimaryRectNode_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLLRLR ++ vigesimalPrimaryRects_LLRRLLRRL

def vigesimalPrimaryRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLLRLL ++ vigesimalPrimaryRectNode_LRLLRLRR

def vigesimalPrimaryRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLRLL ++ vigesimalPrimaryRectNode_LRLLRLR

def vigesimalPrimaryRectNode_LRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLRLLL ++ vigesimalPrimaryRects_LLRRLRLLR

def vigesimalPrimaryRectNode_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLLRRR ++ vigesimalPrimaryRectNode_LRLLRRLR

def vigesimalPrimaryRectNode_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLRLRR ++ vigesimalPrimaryRects_LLRRLRRLL

def vigesimalPrimaryRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLRLRL ++ vigesimalPrimaryRectNode_LRLLRRRR

def vigesimalPrimaryRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLRRL ++ vigesimalPrimaryRectNode_LRLLRRR

def vigesimalPrimaryRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLRL ++ vigesimalPrimaryRectNode_LRLLRR

def vigesimalPrimaryRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLL ++ vigesimalPrimaryRectNode_LRLLR

def vigesimalPrimaryRectNode_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLRRLR ++ vigesimalPrimaryRects_LLRRLRRRL

def vigesimalPrimaryRectNode_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRLLLL ++ vigesimalPrimaryRects_LLRRRLLLR

def vigesimalPrimaryRectNode_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLRRRR ++ vigesimalPrimaryRectNode_LRLRLLRR

def vigesimalPrimaryRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRLLL ++ vigesimalPrimaryRectNode_LRLRLLR

def vigesimalPrimaryRectNode_LRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRLLRR ++ vigesimalPrimaryRects_LLRRRLRLL

def vigesimalPrimaryRectNode_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRLLRL ++ vigesimalPrimaryRectNode_LRLRLRLR

def vigesimalPrimaryRectNode_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRLRRL ++ vigesimalPrimaryRects_LLRRRLRRR

def vigesimalPrimaryRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRLRLR ++ vigesimalPrimaryRectNode_LRLRLRRR

def vigesimalPrimaryRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRLRL ++ vigesimalPrimaryRectNode_LRLRLRR

def vigesimalPrimaryRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRLL ++ vigesimalPrimaryRectNode_LRLRLR

def vigesimalPrimaryRectNode_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRRLLL ++ vigesimalPrimaryRects_LLRRRRLLR

def vigesimalPrimaryRectNode_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRRLRR ++ vigesimalPrimaryRects_LLRRRRRLL

def vigesimalPrimaryRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRRLRL ++ vigesimalPrimaryRectNode_LRLRRLRR

def vigesimalPrimaryRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRRLL ++ vigesimalPrimaryRectNode_LRLRRLR

def vigesimalPrimaryRectNode_LRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRRRRL ++ vigesimalPrimaryRects_LLRRRRRRR

def vigesimalPrimaryRectNode_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRRRLR ++ vigesimalPrimaryRectNode_LRLRRRLR

def vigesimalPrimaryRectNode_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLLLLR ++ vigesimalPrimaryRects_LRLLLLLRL

def vigesimalPrimaryRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLLLLL ++ vigesimalPrimaryRectNode_LRLRRRRR

def vigesimalPrimaryRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRRRL ++ vigesimalPrimaryRectNode_LRLRRRR

def vigesimalPrimaryRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRRL ++ vigesimalPrimaryRectNode_LRLRRR

def vigesimalPrimaryRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRL ++ vigesimalPrimaryRectNode_LRLRR

def vigesimalPrimaryRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLL ++ vigesimalPrimaryRectNode_LRLR

def vigesimalPrimaryRectNode_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLLLRR ++ vigesimalPrimaryRects_LRLLLLRLL

def vigesimalPrimaryRectNode_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLLRRL ++ vigesimalPrimaryRects_LRLLLLRRR

def vigesimalPrimaryRectNode_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLLRLR ++ vigesimalPrimaryRectNode_LRRLLLRR

def vigesimalPrimaryRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLLLL ++ vigesimalPrimaryRectNode_LRRLLLR

def vigesimalPrimaryRectNode_LRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLRLLR ++ vigesimalPrimaryRects_LRLLLRLRL

def vigesimalPrimaryRectNode_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLRLLL ++ vigesimalPrimaryRectNode_LRRLLRLR

def vigesimalPrimaryRectNode_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLRRLL ++ vigesimalPrimaryRects_LRLLLRRLR

def vigesimalPrimaryRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLRLRR ++ vigesimalPrimaryRectNode_LRRLLRRR

def vigesimalPrimaryRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLLRL ++ vigesimalPrimaryRectNode_LRRLLRR

def vigesimalPrimaryRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLLL ++ vigesimalPrimaryRectNode_LRRLLR

def vigesimalPrimaryRectNode_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLRRRL ++ vigesimalPrimaryRects_LRLLLRRRR

def vigesimalPrimaryRectNode_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLLLR ++ vigesimalPrimaryRects_LRLLRLLRL

def vigesimalPrimaryRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLLLL ++ vigesimalPrimaryRectNode_LRRLRLRR

def vigesimalPrimaryRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLRLL ++ vigesimalPrimaryRectNode_LRRLRLR

def vigesimalPrimaryRectNode_LRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLRLL ++ vigesimalPrimaryRects_LRLLRLRLR

def vigesimalPrimaryRectNode_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLLRR ++ vigesimalPrimaryRectNode_LRRLRRLR

def vigesimalPrimaryRectNode_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLRRR ++ vigesimalPrimaryRects_LRLLRRLLL

def vigesimalPrimaryRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLRRL ++ vigesimalPrimaryRectNode_LRRLRRRR

def vigesimalPrimaryRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLRRL ++ vigesimalPrimaryRectNode_LRRLRRR

def vigesimalPrimaryRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLRL ++ vigesimalPrimaryRectNode_LRRLRR

def vigesimalPrimaryRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLL ++ vigesimalPrimaryRectNode_LRRLR

def vigesimalPrimaryRectNode_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRRLLR ++ vigesimalPrimaryRects_LRLLRRLRL

def vigesimalPrimaryRectNode_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRRRLL ++ vigesimalPrimaryRects_LRLLRRRLR

def vigesimalPrimaryRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRRLRR ++ vigesimalPrimaryRectNode_LRRRLLRR

def vigesimalPrimaryRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRRLLL ++ vigesimalPrimaryRectNode_LRRRLLR

def vigesimalPrimaryRectNode_LRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRRRRR ++ vigesimalPrimaryRects_LRLRLLLLL

def vigesimalPrimaryRectNode_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRRRRL ++ vigesimalPrimaryRectNode_LRRRLRLR

def vigesimalPrimaryRectNode_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLLLRL ++ vigesimalPrimaryRects_LRLRLLLRR

def vigesimalPrimaryRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLLLLR ++ vigesimalPrimaryRectNode_LRRRLRRR

def vigesimalPrimaryRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRRLRL ++ vigesimalPrimaryRectNode_LRRRLRR

def vigesimalPrimaryRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRRLL ++ vigesimalPrimaryRectNode_LRRRLR

def vigesimalPrimaryRectNode_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLLRLL ++ vigesimalPrimaryRects_LRLRLLRLR

def vigesimalPrimaryRectNode_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLLRRR ++ vigesimalPrimaryRects_LRLRLRLLL

def vigesimalPrimaryRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLLRRL ++ vigesimalPrimaryRectNode_LRRRRLRR

def vigesimalPrimaryRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRRRLL ++ vigesimalPrimaryRectNode_LRRRRLR

def vigesimalPrimaryRectNode_LRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLRLRL ++ vigesimalPrimaryRects_LRLRLRLRR

def vigesimalPrimaryRectNode_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLRLLR ++ vigesimalPrimaryRectNode_LRRRRRLR

def vigesimalPrimaryRectNode_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLRRLR ++ vigesimalPrimaryRects_LRLRLRRRL

def vigesimalPrimaryRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLRRLL ++ vigesimalPrimaryRectNode_LRRRRRRR

def vigesimalPrimaryRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRRRRL ++ vigesimalPrimaryRectNode_LRRRRRR

def vigesimalPrimaryRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRRRL ++ vigesimalPrimaryRectNode_LRRRRR

def vigesimalPrimaryRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRRL ++ vigesimalPrimaryRectNode_LRRRR

def vigesimalPrimaryRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRL ++ vigesimalPrimaryRectNode_LRRR

def vigesimalPrimaryRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRL ++ vigesimalPrimaryRectNode_LRR

def vigesimalPrimaryRectNode_L : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LL ++ vigesimalPrimaryRectNode_LR

def vigesimalPrimaryRectNode_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLRRRR ++ vigesimalPrimaryRects_LRLRRLLLL

def vigesimalPrimaryRectNode_RLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRLLRL ++ vigesimalPrimaryRects_LRLRRLLRR

def vigesimalPrimaryRectNode_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRLLLR ++ vigesimalPrimaryRectNode_RLLLLLRR

def vigesimalPrimaryRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLLLL ++ vigesimalPrimaryRectNode_RLLLLLR

def vigesimalPrimaryRectNode_RLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRLRLR ++ vigesimalPrimaryRects_LRLRRLRRL

def vigesimalPrimaryRectNode_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRLRLL ++ vigesimalPrimaryRectNode_RLLLLRLR

def vigesimalPrimaryRectNode_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRRLLL ++ vigesimalPrimaryRects_LRLRRRLLR

def vigesimalPrimaryRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRLRRR ++ vigesimalPrimaryRectNode_RLLLLRRR

def vigesimalPrimaryRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLLRL ++ vigesimalPrimaryRectNode_RLLLLRR

def vigesimalPrimaryRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLLL ++ vigesimalPrimaryRectNode_RLLLLR

def vigesimalPrimaryRectNode_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRRLRL ++ vigesimalPrimaryRects_LRLRRRLRR

def vigesimalPrimaryRectNode_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRRRLR ++ vigesimalPrimaryRects_LRLRRRRRL

def vigesimalPrimaryRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRRRLL ++ vigesimalPrimaryRectNode_RLLLRLRR

def vigesimalPrimaryRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLRLL ++ vigesimalPrimaryRectNode_RLLLRLR

def vigesimalPrimaryRectNode_RLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLLLLL ++ vigesimalPrimaryRects_LRRLLLLLR

def vigesimalPrimaryRectNode_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRRRRR ++ vigesimalPrimaryRectNode_RLLLRRLR

def vigesimalPrimaryRectNode_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLLLRR ++ vigesimalPrimaryRects_LRRLLLRLL

def vigesimalPrimaryRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLLLRL ++ vigesimalPrimaryRectNode_RLLLRRRR

def vigesimalPrimaryRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLRRL ++ vigesimalPrimaryRectNode_RLLLRRR

def vigesimalPrimaryRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLRL ++ vigesimalPrimaryRectNode_RLLLRR

def vigesimalPrimaryRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLL ++ vigesimalPrimaryRectNode_RLLLR

def vigesimalPrimaryRectNode_RLLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLLRLR ++ vigesimalPrimaryRects_LRRLLLRRL

def vigesimalPrimaryRectNode_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLRLLL ++ vigesimalPrimaryRects_LRRLLRLLR

def vigesimalPrimaryRectNode_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLLRRR ++ vigesimalPrimaryRectNode_RLLRLLRR

def vigesimalPrimaryRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRLLL ++ vigesimalPrimaryRectNode_RLLRLLR

def vigesimalPrimaryRectNode_RLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLRLRR ++ vigesimalPrimaryRects_LRRLLRRLL

def vigesimalPrimaryRectNode_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLRLRL ++ vigesimalPrimaryRectNode_RLLRLRLR

def vigesimalPrimaryRectNode_RLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLRRRL ++ vigesimalPrimaryRects_LRRLLRRRR

def vigesimalPrimaryRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLRRLR ++ vigesimalPrimaryRectNode_RLLRLRRR

def vigesimalPrimaryRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRLRL ++ vigesimalPrimaryRectNode_RLLRLRR

def vigesimalPrimaryRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRLL ++ vigesimalPrimaryRectNode_RLLRLR

def vigesimalPrimaryRectNode_RLLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRLLLL ++ vigesimalPrimaryRects_LRRLRLLLR

def vigesimalPrimaryRectNode_RLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRLLRR ++ vigesimalPrimaryRects_LRRLRLRLL

def vigesimalPrimaryRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRLLRL ++ vigesimalPrimaryRectNode_RLLRRLRR

def vigesimalPrimaryRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRRLL ++ vigesimalPrimaryRectNode_RLLRRLR

def vigesimalPrimaryRectNode_RLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRLRRL ++ vigesimalPrimaryRects_LRRLRLRRR

def vigesimalPrimaryRectNode_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRLRLR ++ vigesimalPrimaryRectNode_RLLRRRLR

def vigesimalPrimaryRectNode_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRRLLR ++ vigesimalPrimaryRects_LRRLRRLRL

def vigesimalPrimaryRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRRLLL ++ vigesimalPrimaryRectNode_RLLRRRRR

def vigesimalPrimaryRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRRRL ++ vigesimalPrimaryRectNode_RLLRRRR

def vigesimalPrimaryRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRRL ++ vigesimalPrimaryRectNode_RLLRRR

def vigesimalPrimaryRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRL ++ vigesimalPrimaryRectNode_RLLRR

def vigesimalPrimaryRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLL ++ vigesimalPrimaryRectNode_RLLR

def vigesimalPrimaryRectNode_RLRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRRLRR ++ vigesimalPrimaryRects_LRRLRRRLL

def vigesimalPrimaryRectNode_RLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRRRRL ++ vigesimalPrimaryRects_LRRLRRRRR

def vigesimalPrimaryRectNode_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRRRLR ++ vigesimalPrimaryRectNode_RLRLLLRR

def vigesimalPrimaryRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLLLL ++ vigesimalPrimaryRectNode_RLRLLLR

def vigesimalPrimaryRectNode_RLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLLLLR ++ vigesimalPrimaryRects_LRRRLLLRL

def vigesimalPrimaryRectNode_RLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLLLLL ++ vigesimalPrimaryRectNode_RLRLLRLR

def vigesimalPrimaryRectNode_RLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLLRLL ++ vigesimalPrimaryRects_LRRRLLRLR

def vigesimalPrimaryRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLLLRR ++ vigesimalPrimaryRectNode_RLRLLRRR

def vigesimalPrimaryRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLLRL ++ vigesimalPrimaryRectNode_RLRLLRR

def vigesimalPrimaryRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLLL ++ vigesimalPrimaryRectNode_RLRLLR

def vigesimalPrimaryRectNode_RLRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLLRRL ++ vigesimalPrimaryRects_LRRRLLRRR

def vigesimalPrimaryRectNode_RLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLRLLR ++ vigesimalPrimaryRects_LRRRLRLRL

def vigesimalPrimaryRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLRLLL ++ vigesimalPrimaryRectNode_RLRLRLRR

def vigesimalPrimaryRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLRLL ++ vigesimalPrimaryRectNode_RLRLRLR

def vigesimalPrimaryRectNode_RLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLRRLL ++ vigesimalPrimaryRects_LRRRLRRLR

def vigesimalPrimaryRectNode_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLRLRR ++ vigesimalPrimaryRectNode_RLRLRRLR

def vigesimalPrimaryRectNode_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLRRRR ++ vigesimalPrimaryRects_LRRRRLLLL

def vigesimalPrimaryRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLRRRL ++ vigesimalPrimaryRectNode_RLRLRRRR

def vigesimalPrimaryRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLRRL ++ vigesimalPrimaryRectNode_RLRLRRR

def vigesimalPrimaryRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLRL ++ vigesimalPrimaryRectNode_RLRLRR

def vigesimalPrimaryRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLL ++ vigesimalPrimaryRectNode_RLRLR

def vigesimalPrimaryRectNode_RLRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRLLLR ++ vigesimalPrimaryRects_LRRRRLLRL

def vigesimalPrimaryRectNode_RLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRLRLL ++ vigesimalPrimaryRects_LRRRRLRLR

def vigesimalPrimaryRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRLLRR ++ vigesimalPrimaryRectNode_RLRRLLRR

def vigesimalPrimaryRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRRLLL ++ vigesimalPrimaryRectNode_RLRRLLR

def vigesimalPrimaryRectNode_RLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRLRRR ++ vigesimalPrimaryRects_LRRRRRLLL

def vigesimalPrimaryRectNode_RLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRLRRL ++ vigesimalPrimaryRectNode_RLRRLRLR

def vigesimalPrimaryRectNode_RLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRRLRL ++ vigesimalPrimaryRects_LRRRRRLRR

def vigesimalPrimaryRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRRLLR ++ vigesimalPrimaryRectNode_RLRRLRRR

def vigesimalPrimaryRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRRLRL ++ vigesimalPrimaryRectNode_RLRRLRR

def vigesimalPrimaryRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRRLL ++ vigesimalPrimaryRectNode_RLRRLR

def vigesimalPrimaryRectNode_RLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRRRLL ++ vigesimalPrimaryRects_LRRRRRRLR

def vigesimalPrimaryRectNode_RLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRRRRR ++ vigesimalPrimaryRects_RLLLLLLLL

def vigesimalPrimaryRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRRRRL ++ vigesimalPrimaryRectNode_RLRRRLRR

def vigesimalPrimaryRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRRRLL ++ vigesimalPrimaryRectNode_RLRRRLR

def vigesimalPrimaryRectNode_RLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLLLRL ++ vigesimalPrimaryRects_RLLLLLLRR

def vigesimalPrimaryRectNode_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLLLLR ++ vigesimalPrimaryRectNode_RLRRRRLR

def vigesimalPrimaryRectNode_RLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLLRLR ++ vigesimalPrimaryRects_RLLLLLRRL

def vigesimalPrimaryRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLLRLL ++ vigesimalPrimaryRectNode_RLRRRRRR

def vigesimalPrimaryRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRRRRL ++ vigesimalPrimaryRectNode_RLRRRRR

def vigesimalPrimaryRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRRRL ++ vigesimalPrimaryRectNode_RLRRRR

def vigesimalPrimaryRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRRL ++ vigesimalPrimaryRectNode_RLRRR

def vigesimalPrimaryRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRL ++ vigesimalPrimaryRectNode_RLRR

def vigesimalPrimaryRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLL ++ vigesimalPrimaryRectNode_RLR

def vigesimalPrimaryRectNode_RRLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLLRRR ++ vigesimalPrimaryRects_RLLLLRLLL

def vigesimalPrimaryRectNode_RRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLRLRL ++ vigesimalPrimaryRects_RLLLLRLRR

def vigesimalPrimaryRectNode_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLRLLR ++ vigesimalPrimaryRectNode_RRLLLLRR

def vigesimalPrimaryRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLLLL ++ vigesimalPrimaryRectNode_RRLLLLR

def vigesimalPrimaryRectNode_RRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLRRLR ++ vigesimalPrimaryRects_RLLLLRRRL

def vigesimalPrimaryRectNode_RRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLRRLL ++ vigesimalPrimaryRectNode_RRLLLRLR

def vigesimalPrimaryRectNode_RRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRLLLL ++ vigesimalPrimaryRects_RLLLRLLLR

def vigesimalPrimaryRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLRRRR ++ vigesimalPrimaryRectNode_RRLLLRRR

def vigesimalPrimaryRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLLRL ++ vigesimalPrimaryRectNode_RRLLLRR

def vigesimalPrimaryRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLLL ++ vigesimalPrimaryRectNode_RRLLLR

def vigesimalPrimaryRectNode_RRLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRLLRL ++ vigesimalPrimaryRects_RLLLRLLRR

def vigesimalPrimaryRectNode_RRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRLRLR ++ vigesimalPrimaryRects_RLLLRLRRL

def vigesimalPrimaryRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRLRLL ++ vigesimalPrimaryRectNode_RRLLRLRR

def vigesimalPrimaryRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLRLL ++ vigesimalPrimaryRectNode_RRLLRLR

def vigesimalPrimaryRectNode_RRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRRLLL ++ vigesimalPrimaryRects_RLLLRRLLR

def vigesimalPrimaryRectNode_RRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRLRRR ++ vigesimalPrimaryRectNode_RRLLRRLR

def vigesimalPrimaryRectNode_RRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRRLRR ++ vigesimalPrimaryRects_RLLLRRRLL

def vigesimalPrimaryRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRRLRL ++ vigesimalPrimaryRectNode_RRLLRRRR

def vigesimalPrimaryRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLRRL ++ vigesimalPrimaryRectNode_RRLLRRR

def vigesimalPrimaryRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLRL ++ vigesimalPrimaryRectNode_RRLLRR

def vigesimalPrimaryRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLL ++ vigesimalPrimaryRectNode_RRLLR

def vigesimalPrimaryRectNode_RRLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRRRLR ++ vigesimalPrimaryRects_RLLLRRRRL

def vigesimalPrimaryRectNode_RRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLLLLL ++ vigesimalPrimaryRects_RLLRLLLLR

def vigesimalPrimaryRectNode_RRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRRRRR ++ vigesimalPrimaryRectNode_RRLRLLRR

def vigesimalPrimaryRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRLLL ++ vigesimalPrimaryRectNode_RRLRLLR

def vigesimalPrimaryRectNode_RRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLLLRR ++ vigesimalPrimaryRects_RLLRLLRLL

def vigesimalPrimaryRectNode_RRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLLLRL ++ vigesimalPrimaryRectNode_RRLRLRLR

def vigesimalPrimaryRectNode_RRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLLRRL ++ vigesimalPrimaryRects_RLLRLLRRR

def vigesimalPrimaryRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLLRLR ++ vigesimalPrimaryRectNode_RRLRLRRR

def vigesimalPrimaryRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRLRL ++ vigesimalPrimaryRectNode_RRLRLRR

def vigesimalPrimaryRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRLL ++ vigesimalPrimaryRectNode_RRLRLR

def vigesimalPrimaryRectNode_RRLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLRLLL ++ vigesimalPrimaryRects_RLLRLRLLR

def vigesimalPrimaryRectNode_RRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLRLRR ++ vigesimalPrimaryRects_RLLRLRRLL

def vigesimalPrimaryRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLRLRL ++ vigesimalPrimaryRectNode_RRLRRLRR

def vigesimalPrimaryRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRRLL ++ vigesimalPrimaryRectNode_RRLRRLR

def vigesimalPrimaryRectNode_RRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLRRRL ++ vigesimalPrimaryRects_RLLRLRRRR

def vigesimalPrimaryRectNode_RRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLRRLR ++ vigesimalPrimaryRectNode_RRLRRRLR

def vigesimalPrimaryRectNode_RRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRLLLR ++ vigesimalPrimaryRects_RLLRRLLRL

def vigesimalPrimaryRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRLLLL ++ vigesimalPrimaryRectNode_RRLRRRRR

def vigesimalPrimaryRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRRRL ++ vigesimalPrimaryRectNode_RRLRRRR

def vigesimalPrimaryRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRRL ++ vigesimalPrimaryRectNode_RRLRRR

def vigesimalPrimaryRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRL ++ vigesimalPrimaryRectNode_RRLRR

def vigesimalPrimaryRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLL ++ vigesimalPrimaryRectNode_RRLR

def vigesimalPrimaryRectNode_RRRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRLLRR ++ vigesimalPrimaryRects_RLLRRLRLL

def vigesimalPrimaryRectNode_RRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRLRRL ++ vigesimalPrimaryRects_RLLRRLRRR

def vigesimalPrimaryRectNode_RRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRLRLR ++ vigesimalPrimaryRectNode_RRRLLLRR

def vigesimalPrimaryRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLLLL ++ vigesimalPrimaryRectNode_RRRLLLR

def vigesimalPrimaryRectNode_RRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRRLLR ++ vigesimalPrimaryRects_RLLRRRLRL

def vigesimalPrimaryRectNode_RRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRRLLL ++ vigesimalPrimaryRectNode_RRRLLRLR

def vigesimalPrimaryRectNode_RRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRRRLL ++ vigesimalPrimaryRects_RLLRRRRLR

def vigesimalPrimaryRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRRLRR ++ vigesimalPrimaryRectNode_RRRLLRRR

def vigesimalPrimaryRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLLRL ++ vigesimalPrimaryRectNode_RRRLLRR

def vigesimalPrimaryRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLLL ++ vigesimalPrimaryRectNode_RRRLLR

def vigesimalPrimaryRectNode_RRRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRRRRL ++ vigesimalPrimaryRects_RLLRRRRRR

def vigesimalPrimaryRectNode_RRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLLLLR ++ vigesimalPrimaryRects_RLRLLLLRL

def vigesimalPrimaryRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLLLLL ++ vigesimalPrimaryRectNode_RRRLRLRR

def vigesimalPrimaryRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLRLL ++ vigesimalPrimaryRectNode_RRRLRLR

def vigesimalPrimaryRectNode_RRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLLRLL ++ vigesimalPrimaryRects_RLRLLLRLR

def vigesimalPrimaryRectNode_RRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLLLRR ++ vigesimalPrimaryRectNode_RRRLRRLR

def vigesimalPrimaryRectNode_RRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLLRRR ++ vigesimalPrimaryRects_RLRLLRLLL

def vigesimalPrimaryRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLLRRL ++ vigesimalPrimaryRectNode_RRRLRRRR

def vigesimalPrimaryRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLRRL ++ vigesimalPrimaryRectNode_RRRLRRR

def vigesimalPrimaryRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLRL ++ vigesimalPrimaryRectNode_RRRLRR

def vigesimalPrimaryRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLL ++ vigesimalPrimaryRectNode_RRRLR

def vigesimalPrimaryRectNode_RRRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLRLLR ++ vigesimalPrimaryRects_RLRLLRLRL

def vigesimalPrimaryRectNode_RRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLRRLL ++ vigesimalPrimaryRects_RLRLLRRLR

def vigesimalPrimaryRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLRLRR ++ vigesimalPrimaryRectNode_RRRRLLRR

def vigesimalPrimaryRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRRLLL ++ vigesimalPrimaryRectNode_RRRRLLR

def vigesimalPrimaryRectNode_RRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLRRRR ++ vigesimalPrimaryRects_RLRLRLLLL

def vigesimalPrimaryRectNode_RRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLRRRL ++ vigesimalPrimaryRectNode_RRRRLRLR

def vigesimalPrimaryRectNode_RRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRLLRL ++ vigesimalPrimaryRects_RLRLRLLRR

def vigesimalPrimaryRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRLLLR ++ vigesimalPrimaryRectNode_RRRRLRRR

def vigesimalPrimaryRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRRLRL ++ vigesimalPrimaryRectNode_RRRRLRR

def vigesimalPrimaryRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRRLL ++ vigesimalPrimaryRectNode_RRRRLR

def vigesimalPrimaryRectNode_RRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRLRLL ++ vigesimalPrimaryRects_RLRLRLRLR

def vigesimalPrimaryRectNode_RRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRLRRR ++ vigesimalPrimaryRects_RLRLRRLLL

def vigesimalPrimaryRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRLRRL ++ vigesimalPrimaryRectNode_RRRRRLRR

def vigesimalPrimaryRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRRRLL ++ vigesimalPrimaryRectNode_RRRRRLR

def vigesimalPrimaryRectNode_RRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRRLRL ++ vigesimalPrimaryRects_RLRLRRLRR

def vigesimalPrimaryRectNode_RRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRRLLR ++ vigesimalPrimaryRectNode_RRRRRRLR

def vigesimalPrimaryRectNode_RRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRRRLR ++ vigesimalPrimaryRects_RLRLRRRRL

def vigesimalPrimaryRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRRRLL ++ vigesimalPrimaryRectNode_RRRRRRRR

def vigesimalPrimaryRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRRRRL ++ vigesimalPrimaryRectNode_RRRRRRR

def vigesimalPrimaryRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRRRL ++ vigesimalPrimaryRectNode_RRRRRR

def vigesimalPrimaryRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRRL ++ vigesimalPrimaryRectNode_RRRRR

def vigesimalPrimaryRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRL ++ vigesimalPrimaryRectNode_RRRR

def vigesimalPrimaryRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRL ++ vigesimalPrimaryRectNode_RRR

def vigesimalPrimaryRectNode_R : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RL ++ vigesimalPrimaryRectNode_RR

def vigesimalPrimaryAllTileRects : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_L ++ vigesimalPrimaryRectNode_R

theorem vigesimalPrimary_sz_cov_ok :
    checkRangeCovers 4728 0 vigesimalPrimarySizeChunks = true := by
  decide +kernel

theorem vigesimalPrimary_sz_batch_ok :
    checkProductSizesBatch 4892 107 4728 pentadecicTowerSizes quinticPowerSizes
      vigesimalPrimarySizes vigesimalPrimaryRowsPacked vigesimalPrimarySizeChunks = true := by
  decide +kernel

theorem vigesimalPrimary_symm_cov_ok :
    checkSymmBlocksCover 4728 vigesimalPrimaryAllSymmBlocks = true := by
  decide +kernel

theorem vigesimalPrimary_cov_ok :
    checkTileListCovers 4728 vigesimalPrimaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
