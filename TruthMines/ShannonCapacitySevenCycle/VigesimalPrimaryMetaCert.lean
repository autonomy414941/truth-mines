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

def vigesimalPrimaryRects_LLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 0, 64)]

def vigesimalPrimaryRects_LLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 64, 64)]

def vigesimalPrimaryRects_LLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 128, 64)]

def vigesimalPrimaryRects_LLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 256, 192, 64)]

def vigesimalPrimaryRects_LLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 256, 64)]

def vigesimalPrimaryRects_LLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 320, 64)]

def vigesimalPrimaryRects_LLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 384, 64)]

def vigesimalPrimaryRects_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 448, 64)]

def vigesimalPrimaryRects_LLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 512, 64)]

def vigesimalPrimaryRects_LLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 608, 576, 32)]

def vigesimalPrimaryRects_LLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 640, 608, 32)]

def vigesimalPrimaryRects_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 672, 640, 32)]

def vigesimalPrimaryRects_LLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 672, 32)]

def vigesimalPrimaryRects_LLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 491, 704, 64)]

def vigesimalPrimaryRects_LLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(491, 277, 704, 64)]

def vigesimalPrimaryRects_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 800, 768, 32)]

def vigesimalPrimaryRects_LLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 832, 800, 32)]

def vigesimalPrimaryRects_LLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 832, 64)]

def vigesimalPrimaryRects_LLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 896, 64)]

def vigesimalPrimaryRects_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1024, 960, 64)]

def vigesimalPrimaryRects_LLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1024, 32)]

def vigesimalPrimaryRects_LLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1056, 32)]

def vigesimalPrimaryRects_LLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1120, 1088, 32)]

def vigesimalPrimaryRects_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1136, 1120, 16)]

def vigesimalPrimaryRects_LLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1152, 1136, 16)]

def vigesimalPrimaryRects_LLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1184, 1152, 32)]

def vigesimalPrimaryRects_LLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1216, 1184, 32)]

def vigesimalPrimaryRects_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1248, 1216, 32)]

def vigesimalPrimaryRects_LLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1280, 1248, 32)]

def vigesimalPrimaryRects_LLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1312, 1280, 32)]

def vigesimalPrimaryRects_LLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1328, 1312, 16)]

def vigesimalPrimaryRects_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1344, 1328, 16)]

def vigesimalPrimaryRects_LLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1376, 1344, 32)]

def vigesimalPrimaryRects_LLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1408, 1376, 32)]

def vigesimalPrimaryRects_LLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1424, 1408, 16)]

def vigesimalPrimaryRects_LLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1440, 1424, 16)]

def vigesimalPrimaryRects_LLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1472, 1440, 32)]

def vigesimalPrimaryRects_LLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1488, 1472, 16)]

def vigesimalPrimaryRects_LLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1504, 1488, 16), (0, 1520, 1504, 16)]

def vigesimalPrimaryRects_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1536, 1520, 16)]

def vigesimalPrimaryRects_LLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1565, 1536, 32)]

def vigesimalPrimaryRects_LLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1565, 3, 1536, 32), (0, 1584, 1568, 16)]

def vigesimalPrimaryRects_LLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1226, 1584, 16)]

def vigesimalPrimaryRects_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1226, 374, 1584, 16)]

def vigesimalPrimaryRects_LLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1608, 1600, 8)]

def vigesimalPrimaryRects_LLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1616, 1608, 8)]

def vigesimalPrimaryRects_LLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1632, 1616, 16)]

def vigesimalPrimaryRects_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1648, 1632, 16)]

def vigesimalPrimaryRects_LLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1664, 1648, 16), (0, 1680, 1664, 16)]

def vigesimalPrimaryRects_LLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1696, 1680, 16)]

def vigesimalPrimaryRects_LLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1728, 1696, 32)]

def vigesimalPrimaryRects_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1720, 1728, 32)]

def vigesimalPrimaryRects_LLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1720, 40, 1728, 32), (0, 1776, 1760, 16)]

def vigesimalPrimaryRects_LLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1792, 1776, 16)]

def vigesimalPrimaryRects_LLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1808, 1792, 16)]

def vigesimalPrimaryRects_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1824, 1808, 16)]

def vigesimalPrimaryRects_LLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1856, 1824, 32)]

def vigesimalPrimaryRects_LLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1888, 1856, 32)]

def vigesimalPrimaryRects_LLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1903, 1888, 32)]

def vigesimalPrimaryRects_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1903, 17, 1888, 32), (0, 1952, 1920, 32)]

def vigesimalPrimaryRects_LLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1984, 1952, 32)]

def vigesimalPrimaryRects_LLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2016, 1984, 32)]

def vigesimalPrimaryRects_LLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2032, 2016, 16)]

def vigesimalPrimaryRects_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2048, 2032, 16)]

def vigesimalPrimaryRects_LRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2064, 2048, 16)]

def vigesimalPrimaryRects_LRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2080, 2064, 16)]

def vigesimalPrimaryRects_LRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2088, 2080, 8)]

def vigesimalPrimaryRects_LRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2096, 2088, 8)]

def vigesimalPrimaryRects_LRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2104, 2096, 8)]

def vigesimalPrimaryRects_LRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2112, 2104, 8)]

def vigesimalPrimaryRects_LRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2144, 2112, 32)]

def vigesimalPrimaryRects_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2176, 2144, 32)]

def vigesimalPrimaryRects_LRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2208, 2176, 32)]

def vigesimalPrimaryRects_LRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2240, 2208, 32)]

def vigesimalPrimaryRects_LRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2277, 2240, 64)]

def vigesimalPrimaryRects_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(2277, 27, 2240, 64), (0, 2336, 2304, 32)]

def vigesimalPrimaryRects_LRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2368, 2336, 32)]

def vigesimalPrimaryRects_LRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2384, 2368, 16), (0, 2400, 2384, 16)]

def vigesimalPrimaryRects_LRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2432, 2400, 32)]

def vigesimalPrimaryRects_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2464, 2432, 32)]

def vigesimalPrimaryRects_LRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2480, 2464, 16)]

def vigesimalPrimaryRects_LRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2496, 2480, 16)]

def vigesimalPrimaryRects_LRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2528, 2496, 32)]

def vigesimalPrimaryRects_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2560, 2528, 32)]

def vigesimalPrimaryRects_LRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2592, 2560, 32)]

def vigesimalPrimaryRects_LRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2624, 2592, 32)]

def vigesimalPrimaryRects_LRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2688, 2624, 64)]

def vigesimalPrimaryRects_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2720, 2688, 32)]

def vigesimalPrimaryRects_LRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2752, 2720, 32)]

def vigesimalPrimaryRects_LRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2784, 2752, 32)]

def vigesimalPrimaryRects_LRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2816, 2784, 32)]

def vigesimalPrimaryRects_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2832, 2816, 16), (0, 2848, 2832, 16)]

def vigesimalPrimaryRects_LRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2880, 2848, 32)]

def vigesimalPrimaryRects_LRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2896, 2880, 16)]

def vigesimalPrimaryRects_LRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2912, 2896, 16)]

def vigesimalPrimaryRects_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2928, 2912, 16)]

def vigesimalPrimaryRects_LRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2944, 2928, 16)]

def vigesimalPrimaryRects_LRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2976, 2944, 32)]

def vigesimalPrimaryRects_LRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2992, 2976, 16)]

def vigesimalPrimaryRects_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3008, 2992, 16)]

def vigesimalPrimaryRects_LRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3040, 3008, 32)]

def vigesimalPrimaryRects_LRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3056, 3040, 16)]

def vigesimalPrimaryRects_LRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3072, 3056, 16)]

def vigesimalPrimaryRects_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3088, 3072, 16)]

def vigesimalPrimaryRects_LRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3104, 3088, 16)]

def vigesimalPrimaryRects_LRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3120, 3104, 16)]

def vigesimalPrimaryRects_LRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3136, 3120, 16)]

def vigesimalPrimaryRects_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3152, 3136, 16)]

def vigesimalPrimaryRects_LRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3168, 3152, 16), (0, 3184, 3168, 16)]

def vigesimalPrimaryRects_LRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3200, 3184, 16), (0, 3208, 3200, 8)]

def vigesimalPrimaryRects_LRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3216, 3208, 8)]

def vigesimalPrimaryRects_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3051, 3216, 16)]

def vigesimalPrimaryRects_LRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(3051, 181, 3216, 16)]

def vigesimalPrimaryRects_LRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3264, 3232, 32)]

def vigesimalPrimaryRects_LRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3280, 3264, 16)]

def vigesimalPrimaryRects_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3296, 3280, 16)]

def vigesimalPrimaryRects_LRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3301, 3296, 16)]

def vigesimalPrimaryRects_LRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(3301, 11, 3296, 16), (0, 3328, 3312, 16)]

def vigesimalPrimaryRects_LRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3360, 3328, 32)]

def vigesimalPrimaryRects_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3376, 3360, 16)]

def vigesimalPrimaryRects_LRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3392, 3376, 16), (0, 3408, 3392, 16)]

def vigesimalPrimaryRects_LRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3424, 3408, 16)]

def vigesimalPrimaryRects_LRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3440, 3424, 16)]

def vigesimalPrimaryRects_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3456, 3440, 16)]

def vigesimalPrimaryRects_LRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3472, 3456, 16)]

def vigesimalPrimaryRects_LRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3488, 3472, 16)]

def vigesimalPrimaryRects_LRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3504, 3488, 16)]

def vigesimalPrimaryRects_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3520, 3504, 16)]

def vigesimalPrimaryRects_RLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3552, 3520, 32)]

def vigesimalPrimaryRects_RLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3584, 3552, 32)]

def vigesimalPrimaryRects_RLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3592, 3584, 8), (0, 3600, 3592, 8)]

def vigesimalPrimaryRects_RLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3616, 3600, 16)]

def vigesimalPrimaryRects_RLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3208, 3616, 32)]

def vigesimalPrimaryRects_RLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(3208, 440, 3616, 32)]

def vigesimalPrimaryRects_RLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3664, 3648, 16)]

def vigesimalPrimaryRects_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3680, 3664, 16)]

def vigesimalPrimaryRects_RLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3696, 3680, 16)]

def vigesimalPrimaryRects_RLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3712, 3696, 16)]

def vigesimalPrimaryRects_RLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3728, 3712, 16)]

def vigesimalPrimaryRects_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3744, 3728, 16)]

def vigesimalPrimaryRects_RLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3776, 3744, 32)]

def vigesimalPrimaryRects_RLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3620, 3776, 32)]

def vigesimalPrimaryRects_RLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(3620, 188, 3776, 32)]

def vigesimalPrimaryRects_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3840, 3808, 32)]

def vigesimalPrimaryRects_RLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3856, 3840, 16)]

def vigesimalPrimaryRects_RLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3872, 3856, 16)]

def vigesimalPrimaryRects_RLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3830, 3872, 32)]

def vigesimalPrimaryRects_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(3830, 74, 3872, 32), (0, 3920, 3904, 16)]

def vigesimalPrimaryRects_RLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3936, 3920, 16)]

def vigesimalPrimaryRects_RLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3968, 3936, 32)]

def vigesimalPrimaryRects_RLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4000, 3968, 32)]

def vigesimalPrimaryRects_RLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4032, 4000, 32)]

def vigesimalPrimaryRects_RLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4048, 4032, 16)]

def vigesimalPrimaryRects_RLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4064, 4048, 16), (0, 4080, 4064, 16)]

def vigesimalPrimaryRects_RLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4096, 4080, 16)]

def vigesimalPrimaryRects_RLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4112, 4096, 16)]

def vigesimalPrimaryRects_RLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4128, 4112, 16)]

def vigesimalPrimaryRects_RLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4144, 4128, 16)]

def vigesimalPrimaryRects_RLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4160, 4144, 16)]

def vigesimalPrimaryRects_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4176, 4160, 16)]

def vigesimalPrimaryRects_RLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4184, 4176, 8)]

def vigesimalPrimaryRects_RLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4192, 4184, 8)]

def vigesimalPrimaryRects_RLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4208, 4192, 16)]

def vigesimalPrimaryRects_RLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4224, 4208, 16)]

def vigesimalPrimaryRects_RLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4240, 4224, 16)]

def vigesimalPrimaryRects_RLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4256, 4240, 16)]

def vigesimalPrimaryRects_RLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4272, 4256, 16)]

def vigesimalPrimaryRects_RLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4288, 4272, 16)]

def vigesimalPrimaryRects_RLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4304, 4288, 16)]

def vigesimalPrimaryRects_RLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4320, 4304, 16)]

def vigesimalPrimaryRects_RLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4336, 4320, 16)]

def vigesimalPrimaryRects_RLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4352, 4336, 16)]

def vigesimalPrimaryRects_RLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4360, 4352, 8)]

def vigesimalPrimaryRects_RLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4368, 4360, 8)]

def vigesimalPrimaryRects_RLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4384, 4368, 16)]

def vigesimalPrimaryRects_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4391, 4384, 16)]

def vigesimalPrimaryRects_RLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(4391, 9, 4384, 16), (0, 4408, 4400, 8)]

def vigesimalPrimaryRects_RLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4416, 4408, 8)]

def vigesimalPrimaryRects_RLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4351, 4416, 16)]

def vigesimalPrimaryRects_RLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(4351, 81, 4416, 16)]

def vigesimalPrimaryRects_RLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4448, 4432, 16)]

def vigesimalPrimaryRects_RLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4192, 4448, 32)]

def vigesimalPrimaryRects_RLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(4192, 288, 4448, 32)]

def vigesimalPrimaryRects_RLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4118, 4480, 32)]

def vigesimalPrimaryRects_RLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(4118, 394, 4480, 32)]

def vigesimalPrimaryRects_RLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4528, 4512, 16)]

def vigesimalPrimaryRects_RLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4445, 4528, 16)]

def vigesimalPrimaryRects_RLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(4445, 99, 4528, 16)]

def vigesimalPrimaryRects_RLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4567, 4544, 32)]

def vigesimalPrimaryRects_RLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(4567, 9, 4544, 32), (0, 4592, 4576, 16)]

def vigesimalPrimaryRects_RLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4608, 4592, 16)]

def vigesimalPrimaryRects_RLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4624, 4608, 16)]

def vigesimalPrimaryRects_RRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4632, 4624, 8)]

def vigesimalPrimaryRects_RRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4640, 4632, 8)]

def vigesimalPrimaryRects_RRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4467, 4640, 16)]

def vigesimalPrimaryRects_RRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(4467, 189, 4640, 16), (0, 4672, 4656, 16)]

def vigesimalPrimaryRects_RRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4688, 4672, 16)]

def vigesimalPrimaryRects_RRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4704, 4688, 16)]

def vigesimalPrimaryRects_RRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4728, 4704, 24)]

def vigesimalPrimaryRectNode_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLLLR ++ vigesimalPrimaryRects_LLLLLLRL

def vigesimalPrimaryRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLLLL ++ vigesimalPrimaryRectNode_LLLLLLR

def vigesimalPrimaryRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLRLL ++ vigesimalPrimaryRects_LLLLLRLR

def vigesimalPrimaryRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLLRR ++ vigesimalPrimaryRectNode_LLLLLRR

def vigesimalPrimaryRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLLL ++ vigesimalPrimaryRectNode_LLLLLR

def vigesimalPrimaryRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLRRR ++ vigesimalPrimaryRects_LLLLRLLL

def vigesimalPrimaryRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLLRRL ++ vigesimalPrimaryRectNode_LLLLRLR

def vigesimalPrimaryRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRLRL ++ vigesimalPrimaryRects_LLLLRLRR

def vigesimalPrimaryRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRLLR ++ vigesimalPrimaryRectNode_LLLLRRR

def vigesimalPrimaryRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLRL ++ vigesimalPrimaryRectNode_LLLLRR

def vigesimalPrimaryRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLLL ++ vigesimalPrimaryRectNode_LLLLR

def vigesimalPrimaryRectNode_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRRLR ++ vigesimalPrimaryRects_LLLLRRRL

def vigesimalPrimaryRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRRLL ++ vigesimalPrimaryRectNode_LLLRLLR

def vigesimalPrimaryRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLLLL ++ vigesimalPrimaryRects_LLLRLLLR

def vigesimalPrimaryRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLLRRRR ++ vigesimalPrimaryRectNode_LLLRLRR

def vigesimalPrimaryRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRLL ++ vigesimalPrimaryRectNode_LLLRLR

def vigesimalPrimaryRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLLRR ++ vigesimalPrimaryRects_LLLRLRLL

def vigesimalPrimaryRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLLRL ++ vigesimalPrimaryRectNode_LLLRRLR

def vigesimalPrimaryRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLRRL ++ vigesimalPrimaryRects_LLLRLRRR

def vigesimalPrimaryRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRLRLR ++ vigesimalPrimaryRectNode_LLLRRRR

def vigesimalPrimaryRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRRL ++ vigesimalPrimaryRectNode_LLLRRR

def vigesimalPrimaryRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLRL ++ vigesimalPrimaryRectNode_LLLRR

def vigesimalPrimaryRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLLL ++ vigesimalPrimaryRectNode_LLLR

def vigesimalPrimaryRectNode_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRLLR ++ vigesimalPrimaryRects_LLLRRLRL

def vigesimalPrimaryRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRLLL ++ vigesimalPrimaryRectNode_LLRLLLR

def vigesimalPrimaryRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRLL ++ vigesimalPrimaryRects_LLLRRRLR

def vigesimalPrimaryRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRLRR ++ vigesimalPrimaryRectNode_LLRLLRR

def vigesimalPrimaryRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLLL ++ vigesimalPrimaryRectNode_LLRLLR

def vigesimalPrimaryRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRRR ++ vigesimalPrimaryRects_LLRLLLLL

def vigesimalPrimaryRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLLRRRRL ++ vigesimalPrimaryRectNode_LLRLRLR

def vigesimalPrimaryRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLLRL ++ vigesimalPrimaryRects_LLRLLLRR

def vigesimalPrimaryRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLLLR ++ vigesimalPrimaryRectNode_LLRLRRR

def vigesimalPrimaryRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLRL ++ vigesimalPrimaryRectNode_LLRLRR

def vigesimalPrimaryRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRLL ++ vigesimalPrimaryRectNode_LLRLR

def vigesimalPrimaryRectNode_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLRLR ++ vigesimalPrimaryRects_LLRLLRRL

def vigesimalPrimaryRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLRLL ++ vigesimalPrimaryRectNode_LLRRLLR

def vigesimalPrimaryRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRLLL ++ vigesimalPrimaryRects_LLRLRLLR

def vigesimalPrimaryRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLLRRR ++ vigesimalPrimaryRectNode_LLRRLRR

def vigesimalPrimaryRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LLRRLL ++ vigesimalPrimaryRectNode_LLRRLR

def vigesimalPrimaryRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRLRR ++ vigesimalPrimaryRects_LLRLRRLL

def vigesimalPrimaryRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRLRL ++ vigesimalPrimaryRectNode_LLRRRLR

def vigesimalPrimaryRectNode_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRRLR ++ vigesimalPrimaryRects_LLRLRRRL

def vigesimalPrimaryRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRLRRRR ++ vigesimalPrimaryRects_LLRRLLLL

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

def vigesimalPrimaryRectNode_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLLRL ++ vigesimalPrimaryRects_LLRRLLRR

def vigesimalPrimaryRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLLLR ++ vigesimalPrimaryRectNode_LRLLLLR

def vigesimalPrimaryRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLRLR ++ vigesimalPrimaryRects_LLRRLRRL

def vigesimalPrimaryRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLRLL ++ vigesimalPrimaryRectNode_LRLLLRR

def vigesimalPrimaryRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLLL ++ vigesimalPrimaryRectNode_LRLLLR

def vigesimalPrimaryRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRLLL ++ vigesimalPrimaryRects_LLRRRLLR

def vigesimalPrimaryRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRLRRR ++ vigesimalPrimaryRectNode_LRLLRLR

def vigesimalPrimaryRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRLRR ++ vigesimalPrimaryRects_LLRRRRLL

def vigesimalPrimaryRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRLRL ++ vigesimalPrimaryRectNode_LRLLRRR

def vigesimalPrimaryRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLRL ++ vigesimalPrimaryRectNode_LRLLRR

def vigesimalPrimaryRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLLL ++ vigesimalPrimaryRectNode_LRLLR

def vigesimalPrimaryRectNode_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRRRL ++ vigesimalPrimaryRects_LLRRRRRR

def vigesimalPrimaryRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LLRRRRLR ++ vigesimalPrimaryRectNode_LRLRLLR

def vigesimalPrimaryRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLLLR ++ vigesimalPrimaryRects_LRLLLLRL

def vigesimalPrimaryRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLLLL ++ vigesimalPrimaryRectNode_LRLRLRR

def vigesimalPrimaryRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRLL ++ vigesimalPrimaryRectNode_LRLRLR

def vigesimalPrimaryRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLRLL ++ vigesimalPrimaryRects_LRLLLRLR

def vigesimalPrimaryRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLLRR ++ vigesimalPrimaryRectNode_LRLRRLR

def vigesimalPrimaryRectNode_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLLRRL ++ vigesimalPrimaryRects_LRLLLRRR

def vigesimalPrimaryRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLLL ++ vigesimalPrimaryRects_LRLLRLLR

def vigesimalPrimaryRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRRRL ++ vigesimalPrimaryRectNode_LRLRRRR

def vigesimalPrimaryRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRRL ++ vigesimalPrimaryRectNode_LRLRRR

def vigesimalPrimaryRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLRL ++ vigesimalPrimaryRectNode_LRLRR

def vigesimalPrimaryRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRLL ++ vigesimalPrimaryRectNode_LRLR

def vigesimalPrimaryRectNode_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLRR ++ vigesimalPrimaryRects_LRLLRRLL

def vigesimalPrimaryRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRLRL ++ vigesimalPrimaryRectNode_LRRLLLR

def vigesimalPrimaryRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRRRL ++ vigesimalPrimaryRects_LRLLRRRR

def vigesimalPrimaryRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLLRRLR ++ vigesimalPrimaryRectNode_LRRLLRR

def vigesimalPrimaryRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLLL ++ vigesimalPrimaryRectNode_LRRLLR

def vigesimalPrimaryRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLLLR ++ vigesimalPrimaryRects_LRLRLLRL

def vigesimalPrimaryRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLLLL ++ vigesimalPrimaryRectNode_LRRLRLR

def vigesimalPrimaryRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLRLL ++ vigesimalPrimaryRects_LRLRLRLR

def vigesimalPrimaryRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLLRR ++ vigesimalPrimaryRectNode_LRRLRRR

def vigesimalPrimaryRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLRL ++ vigesimalPrimaryRectNode_LRRLRR

def vigesimalPrimaryRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRLL ++ vigesimalPrimaryRectNode_LRRLR

def vigesimalPrimaryRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLRRR ++ vigesimalPrimaryRects_LRLRRLLL

def vigesimalPrimaryRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRLRRL ++ vigesimalPrimaryRectNode_LRRRLLR

def vigesimalPrimaryRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRLRL ++ vigesimalPrimaryRects_LRLRRLRR

def vigesimalPrimaryRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRLLR ++ vigesimalPrimaryRectNode_LRRRLRR

def vigesimalPrimaryRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_LRRRLL ++ vigesimalPrimaryRectNode_LRRRLR

def vigesimalPrimaryRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRRLR ++ vigesimalPrimaryRects_LRLRRRRL

def vigesimalPrimaryRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRRLL ++ vigesimalPrimaryRectNode_LRRRRLR

def vigesimalPrimaryRectNode_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRLRRRRR ++ vigesimalPrimaryRects_LRRLLLLL

def vigesimalPrimaryRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLLLR ++ vigesimalPrimaryRects_LRRLLLRL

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

def vigesimalPrimaryRectNode_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLRLL ++ vigesimalPrimaryRects_LRRLLRLR

def vigesimalPrimaryRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLLRR ++ vigesimalPrimaryRectNode_RLLLLLR

def vigesimalPrimaryRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLRRR ++ vigesimalPrimaryRects_LRRLRLLL

def vigesimalPrimaryRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLLRRL ++ vigesimalPrimaryRectNode_RLLLLRR

def vigesimalPrimaryRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLLL ++ vigesimalPrimaryRectNode_RLLLLR

def vigesimalPrimaryRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRLRL ++ vigesimalPrimaryRects_LRRLRLRR

def vigesimalPrimaryRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRLLR ++ vigesimalPrimaryRectNode_RLLLRLR

def vigesimalPrimaryRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRRLR ++ vigesimalPrimaryRects_LRRLRRRL

def vigesimalPrimaryRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRRLL ++ vigesimalPrimaryRectNode_RLLLRRR

def vigesimalPrimaryRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLRL ++ vigesimalPrimaryRectNode_RLLLRR

def vigesimalPrimaryRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLLL ++ vigesimalPrimaryRectNode_RLLLR

def vigesimalPrimaryRectNode_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLLLL ++ vigesimalPrimaryRects_LRRRLLLR

def vigesimalPrimaryRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRLRRRR ++ vigesimalPrimaryRectNode_RLLRLLR

def vigesimalPrimaryRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLLRR ++ vigesimalPrimaryRects_LRRRLRLL

def vigesimalPrimaryRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLLRL ++ vigesimalPrimaryRectNode_RLLRLRR

def vigesimalPrimaryRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRLL ++ vigesimalPrimaryRectNode_RLLRLR

def vigesimalPrimaryRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLRRL ++ vigesimalPrimaryRects_LRRRLRRR

def vigesimalPrimaryRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRLRLR ++ vigesimalPrimaryRectNode_RLLRRLR

def vigesimalPrimaryRectNode_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRLLL ++ vigesimalPrimaryRects_LRRRRLLR

def vigesimalPrimaryRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRLRL ++ vigesimalPrimaryRects_LRRRRLRR

def vigesimalPrimaryRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRRRL ++ vigesimalPrimaryRectNode_RLLRRRR

def vigesimalPrimaryRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRRL ++ vigesimalPrimaryRectNode_RLLRRR

def vigesimalPrimaryRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLRL ++ vigesimalPrimaryRectNode_RLLRR

def vigesimalPrimaryRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLLL ++ vigesimalPrimaryRectNode_RLLR

def vigesimalPrimaryRectNode_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRRLR ++ vigesimalPrimaryRects_LRRRRRRL

def vigesimalPrimaryRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRRLL ++ vigesimalPrimaryRectNode_RLRLLLR

def vigesimalPrimaryRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLLLL ++ vigesimalPrimaryRects_RLLLLLLR

def vigesimalPrimaryRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_LRRRRRRR ++ vigesimalPrimaryRectNode_RLRLLRR

def vigesimalPrimaryRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLLL ++ vigesimalPrimaryRectNode_RLRLLR

def vigesimalPrimaryRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLLRR ++ vigesimalPrimaryRects_RLLLLRLL

def vigesimalPrimaryRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLLRL ++ vigesimalPrimaryRectNode_RLRLRLR

def vigesimalPrimaryRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLRRL ++ vigesimalPrimaryRects_RLLLLRRR

def vigesimalPrimaryRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLLRLR ++ vigesimalPrimaryRectNode_RLRLRRR

def vigesimalPrimaryRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLRL ++ vigesimalPrimaryRectNode_RLRLRR

def vigesimalPrimaryRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRLL ++ vigesimalPrimaryRectNode_RLRLR

def vigesimalPrimaryRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRLLR ++ vigesimalPrimaryRects_RLLLRLRL

def vigesimalPrimaryRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRLLL ++ vigesimalPrimaryRectNode_RLRRLLR

def vigesimalPrimaryRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRRLL ++ vigesimalPrimaryRects_RLLLRRLR

def vigesimalPrimaryRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRLRR ++ vigesimalPrimaryRectNode_RLRRLRR

def vigesimalPrimaryRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RLRRLL ++ vigesimalPrimaryRectNode_RLRRLR

def vigesimalPrimaryRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRRRR ++ vigesimalPrimaryRects_RLLRLLLL

def vigesimalPrimaryRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLLRRRL ++ vigesimalPrimaryRectNode_RLRRRLR

def vigesimalPrimaryRectNode_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLLLR ++ vigesimalPrimaryRects_RLLRLLRL

def vigesimalPrimaryRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLLRR ++ vigesimalPrimaryRects_RLLRLRLL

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

def vigesimalPrimaryRectNode_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLRRL ++ vigesimalPrimaryRects_RLLRLRRR

def vigesimalPrimaryRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRLRLR ++ vigesimalPrimaryRectNode_RRLLLLR

def vigesimalPrimaryRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRLLR ++ vigesimalPrimaryRects_RLLRRLRL

def vigesimalPrimaryRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRLLL ++ vigesimalPrimaryRectNode_RRLLLRR

def vigesimalPrimaryRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLLL ++ vigesimalPrimaryRectNode_RRLLLR

def vigesimalPrimaryRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRRLL ++ vigesimalPrimaryRects_RLLRRRLR

def vigesimalPrimaryRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRLRR ++ vigesimalPrimaryRectNode_RRLLRLR

def vigesimalPrimaryRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRRRR ++ vigesimalPrimaryRects_RLRLLLLL

def vigesimalPrimaryRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLLRRRRL ++ vigesimalPrimaryRectNode_RRLLRRR

def vigesimalPrimaryRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLRL ++ vigesimalPrimaryRectNode_RRLLRR

def vigesimalPrimaryRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLLL ++ vigesimalPrimaryRectNode_RRLLR

def vigesimalPrimaryRectNode_RRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLLRL ++ vigesimalPrimaryRects_RLRLLLRR

def vigesimalPrimaryRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLLLR ++ vigesimalPrimaryRectNode_RRLRLLR

def vigesimalPrimaryRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLRLR ++ vigesimalPrimaryRects_RLRLLRRL

def vigesimalPrimaryRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLRLL ++ vigesimalPrimaryRectNode_RRLRLRR

def vigesimalPrimaryRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRLL ++ vigesimalPrimaryRectNode_RRLRLR

def vigesimalPrimaryRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRLLL ++ vigesimalPrimaryRects_RLRLRLLR

def vigesimalPrimaryRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLLRRR ++ vigesimalPrimaryRectNode_RRLRRLR

def vigesimalPrimaryRectNode_RRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRLRL ++ vigesimalPrimaryRects_RLRLRLRR

def vigesimalPrimaryRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRRLL ++ vigesimalPrimaryRects_RLRLRRLR

def vigesimalPrimaryRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRRRL ++ vigesimalPrimaryRectNode_RRLRRRR

def vigesimalPrimaryRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRRL ++ vigesimalPrimaryRectNode_RRLRRR

def vigesimalPrimaryRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLRL ++ vigesimalPrimaryRectNode_RRLRR

def vigesimalPrimaryRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRLL ++ vigesimalPrimaryRectNode_RRLR

def vigesimalPrimaryRectNode_RRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRRRR ++ vigesimalPrimaryRects_RLRRLLLL

def vigesimalPrimaryRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRLRRRL ++ vigesimalPrimaryRectNode_RRRLLLR

def vigesimalPrimaryRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRLLRL ++ vigesimalPrimaryRects_RLRRLLRR

def vigesimalPrimaryRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRLLLR ++ vigesimalPrimaryRectNode_RRRLLRR

def vigesimalPrimaryRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLLL ++ vigesimalPrimaryRectNode_RRRLLR

def vigesimalPrimaryRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRLRLR ++ vigesimalPrimaryRects_RLRRLRRL

def vigesimalPrimaryRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRLRLL ++ vigesimalPrimaryRectNode_RRRLRLR

def vigesimalPrimaryRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRRLLL ++ vigesimalPrimaryRects_RLRRRLLR

def vigesimalPrimaryRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRLRRR ++ vigesimalPrimaryRectNode_RRRLRRR

def vigesimalPrimaryRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLRL ++ vigesimalPrimaryRectNode_RRRLRR

def vigesimalPrimaryRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRLL ++ vigesimalPrimaryRectNode_RRRLR

def vigesimalPrimaryRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRRLRR ++ vigesimalPrimaryRects_RLRRRRLL

def vigesimalPrimaryRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRRLRL ++ vigesimalPrimaryRectNode_RRRRLLR

def vigesimalPrimaryRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRRRRL ++ vigesimalPrimaryRects_RLRRRRRR

def vigesimalPrimaryRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RLRRRRLR ++ vigesimalPrimaryRectNode_RRRRLRR

def vigesimalPrimaryRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRectNode_RRRRLL ++ vigesimalPrimaryRectNode_RRRRLR

def vigesimalPrimaryRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RRLLLLLR ++ vigesimalPrimaryRects_RRLLLLRL

def vigesimalPrimaryRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RRLLLLLL ++ vigesimalPrimaryRectNode_RRRRRLR

def vigesimalPrimaryRectNode_RRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RRLLLLRR ++ vigesimalPrimaryRects_RRLLLRLL

def vigesimalPrimaryRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalPrimaryRects_RRLLLRLR ++ vigesimalPrimaryRects_RRLLLRRL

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

theorem vigesimalPrimary_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem vigesimalPrimary_symm_cov_ok :
    checkSymmBlocksCover 4728 vigesimalPrimaryAllSymmBlocks = true := by
  decide +kernel

theorem vigesimalPrimary_cov_ok :
    checkTileListCovers 4728 vigesimalPrimaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
