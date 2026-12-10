import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData
import TruthMines.ShannonCapacitySevenCycle.DecicSecondaryData
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def vigesimalCrossSizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 512), (1536, 512), (2048, 512), (2560, 512), (3072, 512), (3584, 512), (4096, 512), (4608, 512), (5120, 512), (5632, 4)]

def vigesimalCrossSymmBlocks_LLLLLL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def vigesimalCrossSymmBlocks_LLLLLR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def vigesimalCrossSymmBlocks_LLLLRL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def vigesimalCrossSymmBlocks_LLLLRR : List (Nat × Nat) :=
  [(3, 3), (4, 0), (4, 1)]

def vigesimalCrossSymmBlocks_LLLRLL : List (Nat × Nat) :=
  [(4, 2), (4, 3), (4, 4)]

def vigesimalCrossSymmBlocks_LLLRLR : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2)]

def vigesimalCrossSymmBlocks_LLLRRL : List (Nat × Nat) :=
  [(5, 3), (5, 4), (5, 5)]

def vigesimalCrossSymmBlocks_LLLRRR : List (Nat × Nat) :=
  [(6, 0), (6, 1), (6, 2)]

def vigesimalCrossSymmBlocks_LLRLLL : List (Nat × Nat) :=
  [(6, 3), (6, 4), (6, 5)]

def vigesimalCrossSymmBlocks_LLRLLR : List (Nat × Nat) :=
  [(6, 6), (7, 0), (7, 1)]

def vigesimalCrossSymmBlocks_LLRLRL : List (Nat × Nat) :=
  [(7, 2), (7, 3), (7, 4)]

def vigesimalCrossSymmBlocks_LLRLRR : List (Nat × Nat) :=
  [(7, 5), (7, 6), (7, 7)]

def vigesimalCrossSymmBlocks_LLRRLL : List (Nat × Nat) :=
  [(8, 0), (8, 1), (8, 2)]

def vigesimalCrossSymmBlocks_LLRRLR : List (Nat × Nat) :=
  [(8, 3), (8, 4), (8, 5)]

def vigesimalCrossSymmBlocks_LLRRRL : List (Nat × Nat) :=
  [(8, 6), (8, 7), (8, 8)]

def vigesimalCrossSymmBlocks_LLRRRR : List (Nat × Nat) :=
  [(9, 0), (9, 1), (9, 2)]

def vigesimalCrossSymmBlocks_LRLLLL : List (Nat × Nat) :=
  [(9, 3), (9, 4), (9, 5)]

def vigesimalCrossSymmBlocks_LRLLLR : List (Nat × Nat) :=
  [(9, 6), (9, 7), (9, 8)]

def vigesimalCrossSymmBlocks_LRLLRL : List (Nat × Nat) :=
  [(9, 9), (10, 0), (10, 1)]

def vigesimalCrossSymmBlocks_LRLLRR : List (Nat × Nat) :=
  [(10, 2), (10, 3), (10, 4)]

def vigesimalCrossSymmBlocks_LRLRLL : List (Nat × Nat) :=
  [(10, 5), (10, 6), (10, 7)]

def vigesimalCrossSymmBlocks_LRLRLR : List (Nat × Nat) :=
  [(10, 8), (10, 9), (10, 10)]

def vigesimalCrossSymmBlocks_LRLRRL : List (Nat × Nat) :=
  [(11, 0), (11, 1), (11, 2)]

def vigesimalCrossSymmBlocks_LRLRRR : List (Nat × Nat) :=
  [(11, 3), (11, 4), (11, 5)]

def vigesimalCrossSymmBlocks_LRRLLL : List (Nat × Nat) :=
  [(11, 6), (11, 7), (11, 8)]

def vigesimalCrossSymmBlocks_LRRLLR : List (Nat × Nat) :=
  [(11, 9), (11, 10), (11, 11), (12, 0), (12, 1), (12, 2), (12, 3), (12, 4), (12, 5), (12, 6), (12, 7), (12, 8), (12, 9), (12, 10)]

def vigesimalCrossSymmBlocks_LRRLRL : List (Nat × Nat) :=
  [(12, 11), (12, 12), (13, 0), (13, 1), (13, 2), (13, 3), (13, 4), (13, 5), (13, 6), (13, 7), (13, 8), (13, 9), (13, 10), (13, 11)]

def vigesimalCrossSymmBlocks_LRRLRR : List (Nat × Nat) :=
  [(13, 12), (13, 13), (14, 0), (14, 1), (14, 2), (14, 3), (14, 4), (14, 5), (14, 6), (14, 7), (14, 8), (14, 9), (14, 10), (14, 11)]

def vigesimalCrossSymmBlocks_LRRRLL : List (Nat × Nat) :=
  [(14, 12), (14, 13), (14, 14), (15, 0), (15, 1), (15, 2), (15, 3), (15, 4), (15, 5), (15, 6), (15, 7), (15, 8), (15, 9), (15, 10)]

def vigesimalCrossSymmBlocks_LRRRLR : List (Nat × Nat) :=
  [(15, 11), (15, 12), (15, 13)]

def vigesimalCrossSymmBlocks_LRRRRL : List (Nat × Nat) :=
  [(15, 14), (15, 15), (16, 0), (16, 1), (16, 2), (16, 3), (16, 4), (16, 5), (16, 6), (16, 7), (16, 8), (16, 9), (16, 10), (16, 11)]

def vigesimalCrossSymmBlocks_LRRRRR : List (Nat × Nat) :=
  [(16, 12), (16, 13), (16, 14)]

def vigesimalCrossSymmBlocks_RLLLLL : List (Nat × Nat) :=
  [(16, 15), (16, 16), (17, 0), (17, 1), (17, 2), (17, 3), (17, 4), (17, 5), (17, 6), (17, 7), (17, 8), (17, 9), (17, 10), (17, 11)]

def vigesimalCrossSymmBlocks_RLLLLR : List (Nat × Nat) :=
  [(17, 12), (17, 13), (17, 14)]

def vigesimalCrossSymmBlocks_RLLLRL : List (Nat × Nat) :=
  [(17, 15), (17, 16), (17, 17), (18, 0), (18, 1), (18, 2), (18, 3), (18, 4), (18, 5), (18, 6), (18, 7), (18, 8), (18, 9), (18, 10)]

def vigesimalCrossSymmBlocks_RLLLRR : List (Nat × Nat) :=
  [(18, 11), (18, 12), (18, 13)]

def vigesimalCrossSymmBlocks_RLLRLL : List (Nat × Nat) :=
  [(18, 14), (18, 15), (18, 16)]

def vigesimalCrossSymmBlocks_RLLRLR : List (Nat × Nat) :=
  [(18, 17), (18, 18), (19, 0), (19, 1), (19, 2), (19, 3), (19, 4), (19, 5), (19, 6), (19, 7), (19, 8), (19, 9), (19, 10), (19, 11)]

def vigesimalCrossSymmBlocks_RLLRRL : List (Nat × Nat) :=
  [(19, 12), (19, 13), (19, 14)]

def vigesimalCrossSymmBlocks_RLLRRR : List (Nat × Nat) :=
  [(19, 15), (19, 16), (19, 17)]

def vigesimalCrossSymmBlocks_RLRLLL : List (Nat × Nat) :=
  [(19, 18), (19, 19), (20, 0), (20, 1), (20, 2), (20, 3), (20, 4), (20, 5), (20, 6), (20, 7), (20, 8), (20, 9), (20, 10), (20, 11)]

def vigesimalCrossSymmBlocks_RLRLLR : List (Nat × Nat) :=
  [(20, 12), (20, 13), (20, 14)]

def vigesimalCrossSymmBlocks_RLRLRL : List (Nat × Nat) :=
  [(20, 15), (20, 16), (20, 17)]

def vigesimalCrossSymmBlocks_RLRLRR : List (Nat × Nat) :=
  [(20, 18), (20, 19), (20, 20), (21, 0), (21, 1), (21, 2), (21, 3), (21, 4), (21, 5), (21, 6), (21, 7), (21, 8), (21, 9), (21, 10)]

def vigesimalCrossSymmBlocks_RLRRLL : List (Nat × Nat) :=
  [(21, 11), (21, 12), (21, 13)]

def vigesimalCrossSymmBlocks_RLRRLR : List (Nat × Nat) :=
  [(21, 14), (21, 15), (21, 16)]

def vigesimalCrossSymmBlocks_RLRRRL : List (Nat × Nat) :=
  [(21, 17), (21, 18), (21, 19)]

def vigesimalCrossSymmBlocks_RLRRRR : List (Nat × Nat) :=
  [(21, 20), (21, 21), (22, 0), (22, 1), (22, 2), (22, 3), (22, 4), (22, 5), (22, 6), (22, 7), (22, 8), (22, 9), (22, 10), (22, 11)]

def vigesimalCrossSymmBlocks_RRLLLL : List (Nat × Nat) :=
  [(22, 12), (22, 13), (22, 14)]

def vigesimalCrossSymmBlocks_RRLLLR : List (Nat × Nat) :=
  [(22, 15), (22, 16), (22, 17)]

def vigesimalCrossSymmBlocks_RRLLRL : List (Nat × Nat) :=
  [(22, 18), (22, 19), (22, 20)]

def vigesimalCrossSymmBlocks_RRLLRR : List (Nat × Nat) :=
  [(22, 21), (22, 22)]

def vigesimalCrossSymmNodeBlocks_LLLLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLLLLR ++ vigesimalCrossSymmBlocks_LLLLRL

def vigesimalCrossSymmNodeBlocks_LLLL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLLLLL ++ vigesimalCrossSymmNodeBlocks_LLLLR

def vigesimalCrossSymmNodeBlocks_LLLRR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLLRLL ++ vigesimalCrossSymmBlocks_LLLRLR

def vigesimalCrossSymmNodeBlocks_LLLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLLLRR ++ vigesimalCrossSymmNodeBlocks_LLLRR

def vigesimalCrossSymmNodeBlocks_LLL : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LLLL ++ vigesimalCrossSymmNodeBlocks_LLLR

def vigesimalCrossSymmNodeBlocks_LLRLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLLRRR ++ vigesimalCrossSymmBlocks_LLRLLL

def vigesimalCrossSymmNodeBlocks_LLRL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLLRRL ++ vigesimalCrossSymmNodeBlocks_LLRLR

def vigesimalCrossSymmNodeBlocks_LLRRL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLRLLR ++ vigesimalCrossSymmBlocks_LLRLRL

def vigesimalCrossSymmNodeBlocks_LLRRR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLRLRR ++ vigesimalCrossSymmBlocks_LLRRLL

def vigesimalCrossSymmNodeBlocks_LLRR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LLRRL ++ vigesimalCrossSymmNodeBlocks_LLRRR

def vigesimalCrossSymmNodeBlocks_LLR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LLRL ++ vigesimalCrossSymmNodeBlocks_LLRR

def vigesimalCrossSymmNodeBlocks_LL : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LLL ++ vigesimalCrossSymmNodeBlocks_LLR

def vigesimalCrossSymmNodeBlocks_LRLLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLRRRL ++ vigesimalCrossSymmBlocks_LLRRRR

def vigesimalCrossSymmNodeBlocks_LRLL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LLRRLR ++ vigesimalCrossSymmNodeBlocks_LRLLR

def vigesimalCrossSymmNodeBlocks_LRLRR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRLLLR ++ vigesimalCrossSymmBlocks_LRLLRL

def vigesimalCrossSymmNodeBlocks_LRLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRLLLL ++ vigesimalCrossSymmNodeBlocks_LRLRR

def vigesimalCrossSymmNodeBlocks_LRL : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LRLL ++ vigesimalCrossSymmNodeBlocks_LRLR

def vigesimalCrossSymmNodeBlocks_LRRLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRLRLL ++ vigesimalCrossSymmBlocks_LRLRLR

def vigesimalCrossSymmNodeBlocks_LRRL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRLLRR ++ vigesimalCrossSymmNodeBlocks_LRRLR

def vigesimalCrossSymmNodeBlocks_LRRRL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRLRRL ++ vigesimalCrossSymmBlocks_LRLRRR

def vigesimalCrossSymmNodeBlocks_LRRRR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRRLLL ++ vigesimalCrossSymmBlocks_LRRLLR

def vigesimalCrossSymmNodeBlocks_LRRR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LRRRL ++ vigesimalCrossSymmNodeBlocks_LRRRR

def vigesimalCrossSymmNodeBlocks_LRR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LRRL ++ vigesimalCrossSymmNodeBlocks_LRRR

def vigesimalCrossSymmNodeBlocks_LR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LRL ++ vigesimalCrossSymmNodeBlocks_LRR

def vigesimalCrossSymmNodeBlocks_L : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_LL ++ vigesimalCrossSymmNodeBlocks_LR

def vigesimalCrossSymmNodeBlocks_RLLLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRRLRR ++ vigesimalCrossSymmBlocks_LRRRLL

def vigesimalCrossSymmNodeBlocks_RLLL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRRLRL ++ vigesimalCrossSymmNodeBlocks_RLLLR

def vigesimalCrossSymmNodeBlocks_RLLRR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRRRRL ++ vigesimalCrossSymmBlocks_LRRRRR

def vigesimalCrossSymmNodeBlocks_RLLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_LRRRLR ++ vigesimalCrossSymmNodeBlocks_RLLRR

def vigesimalCrossSymmNodeBlocks_RLL : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RLLL ++ vigesimalCrossSymmNodeBlocks_RLLR

def vigesimalCrossSymmNodeBlocks_RLRLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLLLLR ++ vigesimalCrossSymmBlocks_RLLLRL

def vigesimalCrossSymmNodeBlocks_RLRL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLLLLL ++ vigesimalCrossSymmNodeBlocks_RLRLR

def vigesimalCrossSymmNodeBlocks_RLRRL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLLLRR ++ vigesimalCrossSymmBlocks_RLLRLL

def vigesimalCrossSymmNodeBlocks_RLRRR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLLRLR ++ vigesimalCrossSymmBlocks_RLLRRL

def vigesimalCrossSymmNodeBlocks_RLRR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RLRRL ++ vigesimalCrossSymmNodeBlocks_RLRRR

def vigesimalCrossSymmNodeBlocks_RLR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RLRL ++ vigesimalCrossSymmNodeBlocks_RLRR

def vigesimalCrossSymmNodeBlocks_RL : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RLL ++ vigesimalCrossSymmNodeBlocks_RLR

def vigesimalCrossSymmNodeBlocks_RRLLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLRLLL ++ vigesimalCrossSymmBlocks_RLRLLR

def vigesimalCrossSymmNodeBlocks_RRLL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLLRRR ++ vigesimalCrossSymmNodeBlocks_RRLLR

def vigesimalCrossSymmNodeBlocks_RRLRR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLRLRR ++ vigesimalCrossSymmBlocks_RLRRLL

def vigesimalCrossSymmNodeBlocks_RRLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLRLRL ++ vigesimalCrossSymmNodeBlocks_RRLRR

def vigesimalCrossSymmNodeBlocks_RRL : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RRLL ++ vigesimalCrossSymmNodeBlocks_RRLR

def vigesimalCrossSymmNodeBlocks_RRRLR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLRRRL ++ vigesimalCrossSymmBlocks_RLRRRR

def vigesimalCrossSymmNodeBlocks_RRRL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RLRRLR ++ vigesimalCrossSymmNodeBlocks_RRRLR

def vigesimalCrossSymmNodeBlocks_RRRRL : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RRLLLL ++ vigesimalCrossSymmBlocks_RRLLLR

def vigesimalCrossSymmNodeBlocks_RRRRR : List (Nat × Nat) :=
  vigesimalCrossSymmBlocks_RRLLRL ++ vigesimalCrossSymmBlocks_RRLLRR

def vigesimalCrossSymmNodeBlocks_RRRR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RRRRL ++ vigesimalCrossSymmNodeBlocks_RRRRR

def vigesimalCrossSymmNodeBlocks_RRR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RRRL ++ vigesimalCrossSymmNodeBlocks_RRRR

def vigesimalCrossSymmNodeBlocks_RR : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RRL ++ vigesimalCrossSymmNodeBlocks_RRR

def vigesimalCrossSymmNodeBlocks_R : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_RL ++ vigesimalCrossSymmNodeBlocks_RR

def vigesimalCrossAllSymmBlocks : List (Nat × Nat) :=
  vigesimalCrossSymmNodeBlocks_L ++ vigesimalCrossSymmNodeBlocks_R

def vigesimalCrossRects_LLLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32)]

def vigesimalCrossRects_LLLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 32, 32)]

def vigesimalCrossRects_LLLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 80, 64, 16)]

def vigesimalCrossRects_LLLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 80, 16)]

def vigesimalCrossRects_LLLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 112, 96, 16)]

def vigesimalCrossRects_LLLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 120, 112, 8)]

def vigesimalCrossRects_LLLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 120, 8)]

def vigesimalCrossRects_LLLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32)]

def vigesimalCrossRects_LLLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 160, 32)]

def vigesimalCrossRects_LLLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 224, 192, 32), (0, 256, 224, 32)]

def vigesimalCrossRects_LLLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 288, 256, 32), (0, 320, 288, 32)]

def vigesimalCrossRects_LLLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 352, 320, 32), (0, 384, 352, 32)]

def vigesimalCrossRects_LLLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 416, 384, 32), (0, 448, 416, 32)]

def vigesimalCrossRects_LLLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 480, 448, 32)]

def vigesimalCrossRects_LLLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 480, 32), (0, 544, 512, 32)]

def vigesimalCrossRects_LLLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 544, 32), (0, 608, 576, 32)]

def vigesimalCrossRects_LLLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 640, 608, 32)]

def vigesimalCrossRects_LLLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 672, 640, 32)]

def vigesimalCrossRects_LLLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 688, 672, 16)]

def vigesimalCrossRects_LLLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 688, 16)]

def vigesimalCrossRects_LLLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 720, 704, 16)]

def vigesimalCrossRects_LLLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 736, 720, 16)]

def vigesimalCrossRects_LLLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 752, 736, 16)]

def vigesimalCrossRects_LLLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 752, 16)]

def vigesimalCrossRects_LLLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 784, 768, 16)]

def vigesimalCrossRects_LLLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 800, 784, 16)]

def vigesimalCrossRects_LLLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 816, 800, 16)]

def vigesimalCrossRects_LLLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 832, 816, 16)]

def vigesimalCrossRects_LLLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 848, 832, 16)]

def vigesimalCrossRects_LLLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 864, 848, 16), (0, 872, 864, 8)]

def vigesimalCrossRects_LLLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 880, 872, 8)]

def vigesimalCrossRects_LLLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 880, 16)]

def vigesimalCrossRects_LLLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 912, 896, 16)]

def vigesimalCrossRects_LLLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 920, 912, 8)]

def vigesimalCrossRects_LLLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 928, 920, 8)]

def vigesimalCrossRects_LLLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 933, 928, 32)]

def vigesimalCrossRects_LLLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(933, 27, 928, 32), (0, 976, 960, 16)]

def vigesimalCrossRects_LLLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 984, 976, 8)]

def vigesimalCrossRects_LLLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 992, 984, 8)]

def vigesimalCrossRects_LLLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 725, 992, 32)]

def vigesimalCrossRects_LLLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(725, 257, 992, 32)]

def vigesimalCrossRects_LLLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(982, 42, 992, 32), (0, 1032, 1024, 8)]

def vigesimalCrossRects_LLLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1040, 1032, 8)]

def vigesimalCrossRects_LLLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1040, 16)]

def vigesimalCrossRects_LLLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 717, 1056, 32)]

def vigesimalCrossRects_LLLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(717, 300, 1056, 32)]

def vigesimalCrossRects_LLLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1017, 71, 1056, 32)]

def vigesimalCrossRects_LLLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 673, 1088, 32)]

def vigesimalCrossRects_LLLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(673, 256, 1088, 32)]

def vigesimalCrossRects_LLLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(929, 189, 1088, 32)]

def vigesimalCrossRects_LLLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1118, 2, 1088, 32)]

def vigesimalCrossRects_LLLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 914, 1120, 16)]

def vigesimalCrossRects_LLLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(914, 222, 1120, 16), (0, 1140, 1136, 4)]

def vigesimalCrossRects_LLLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1144, 1140, 4)]

def vigesimalCrossRects_LLLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1152, 1144, 8)]

def vigesimalCrossRects_LLLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 857, 1152, 32)]

def vigesimalCrossRects_LLLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(857, 327, 1152, 32)]

def vigesimalCrossRects_LLLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 978, 1184, 32)]

def vigesimalCrossRects_LLLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(978, 238, 1184, 32)]

def vigesimalCrossRects_LLLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1224, 1216, 8)]

def vigesimalCrossRects_LLLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1232, 1224, 8)]

def vigesimalCrossRects_LLLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1240, 1232, 8)]

def vigesimalCrossRects_LLLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1248, 1240, 8)]

def vigesimalCrossRects_LLLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1256, 1248, 8)]

def vigesimalCrossRects_LLLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1264, 1256, 8)]

def vigesimalCrossRects_LLLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1280, 1264, 16)]

def vigesimalCrossRects_LLLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1296, 1280, 16)]

def vigesimalCrossRects_LLLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1306, 1296, 16)]

def vigesimalCrossRects_LLLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1306, 6, 1296, 16)]

def vigesimalCrossRects_LLLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1144, 1312, 16)]

def vigesimalCrossRects_LLLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1144, 184, 1312, 16)]

def vigesimalCrossRects_LLLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1331, 1328, 16)]

def vigesimalCrossRects_LLLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1331, 13, 1328, 16), (0, 1376, 1344, 32)]

def vigesimalCrossRects_LLLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1384, 1376, 8)]

def vigesimalCrossRects_LLLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1392, 1384, 8)]

def vigesimalCrossRects_LLLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1400, 1392, 8)]

def vigesimalCrossRects_LLLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1408, 1400, 8)]

def vigesimalCrossRects_LLLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1424, 1408, 16)]

def vigesimalCrossRects_LLLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1260, 1424, 16)]

def vigesimalCrossRects_LLLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1260, 180, 1424, 16)]

def vigesimalCrossRects_LLLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 734, 1440, 32)]

def vigesimalCrossRects_LLLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(734, 355, 1440, 32)]

def vigesimalCrossRects_LLLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1089, 276, 1440, 32)]

def vigesimalCrossRects_LLLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1365, 107, 1440, 32)]

def vigesimalCrossRects_LLLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1480, 1472, 8)]

def vigesimalCrossRects_LLLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1488, 1480, 8)]

def vigesimalCrossRects_LLLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1492, 1488, 4)]

def vigesimalCrossRects_LLLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1496, 1492, 4)]

def vigesimalCrossRects_LLLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1504, 1496, 8)]

def vigesimalCrossRects_LLLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1520, 1504, 16)]

def vigesimalCrossRects_LLLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1136, 1520, 16)]

def vigesimalCrossRects_LLLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1136, 400, 1520, 16)]

def vigesimalCrossRects_LLLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1212, 1536, 16)]

def vigesimalCrossRects_LLLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1212, 340, 1536, 16)]

def vigesimalCrossRects_LLLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1264, 1552, 16)]

def vigesimalCrossRects_LLLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1264, 304, 1552, 16)]

def vigesimalCrossRects_LLLRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1057, 1568, 32)]

def vigesimalCrossRects_LLLRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1057, 543, 1568, 32)]

def vigesimalCrossRects_LLLRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 921, 1600, 32)]

def vigesimalCrossRects_LLLRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(921, 364, 1600, 32)]

def vigesimalCrossRects_LLLRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1285, 180, 1600, 32)]

def vigesimalCrossRects_LLLRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1465, 167, 1600, 32)]

def vigesimalCrossRects_LLLRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1640, 1632, 8)]

def vigesimalCrossRects_LLLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1648, 1640, 8)]

def vigesimalCrossRects_LLLRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1492, 1648, 16)]

def vigesimalCrossRects_LLLRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1492, 172, 1648, 16)]

def vigesimalCrossRects_LLLRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1340, 1664, 32)]

def vigesimalCrossRects_LLLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1340, 356, 1664, 32)]

def vigesimalCrossRects_LLLRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1708, 1696, 16)]

def vigesimalCrossRects_LLLRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1708, 4, 1696, 16), (0, 1720, 1712, 8)]

def vigesimalCrossRects_LLLRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1728, 1720, 8)]

def vigesimalCrossRects_LLLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1744, 1728, 16)]

def vigesimalCrossRects_LLLRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1760, 1744, 16)]

def vigesimalCrossRects_LLLRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1240, 1760, 32)]

def vigesimalCrossRects_LLLRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1240, 413, 1760, 32)]

def vigesimalCrossRects_LLLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1653, 139, 1760, 32)]

def vigesimalCrossRects_LLLRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1808, 1792, 16)]

def vigesimalCrossRects_LLLRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1816, 1808, 8)]

def vigesimalCrossRects_LLLRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1824, 1816, 8)]

def vigesimalCrossRects_LLLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1840, 1824, 16)]

def vigesimalCrossRects_LLLRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1856, 1840, 16)]

def vigesimalCrossRects_LLLRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1208, 1856, 16)]

def vigesimalCrossRects_LLLRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1208, 664, 1856, 16)]

def vigesimalCrossRects_LLLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1880, 1872, 8)]

def vigesimalCrossRects_LLLRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1510, 1880, 8)]

def vigesimalCrossRects_LLLRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1510, 378, 1880, 8)]

def vigesimalCrossRects_LLLRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1240, 1888, 32)]

def vigesimalCrossRects_LLLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1240, 472, 1888, 32)]

def vigesimalCrossRects_LLRLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1712, 208, 1888, 32)]

def vigesimalCrossRects_LLRLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1920, 32)]

def vigesimalCrossRects_LLRLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1088, 395, 1920, 32)]

def vigesimalCrossRects_LLRLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1483, 469, 1920, 32)]

def vigesimalCrossRects_LLRLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1226, 1952, 32)]

def vigesimalCrossRects_LLRLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1226, 449, 1952, 32)]

def vigesimalCrossRects_LLRLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1675, 309, 1952, 32)]

def vigesimalCrossRects_LLRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1988, 1984, 4)]

def vigesimalCrossRects_LLRLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1992, 1988, 4)]

def vigesimalCrossRects_LLRLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1996, 1992, 4)]

def vigesimalCrossRects_LLRLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2000, 1996, 4), (0, 2008, 2000, 8)]

def vigesimalCrossRects_LLRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1900, 2008, 8)]

def vigesimalCrossRects_LLRLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1900, 116, 2008, 8)]

def vigesimalCrossRects_LLRLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2024, 2016, 8)]

def vigesimalCrossRects_LLRLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2028, 2024, 4)]

def vigesimalCrossRects_LLRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2032, 2028, 4)]

def vigesimalCrossRects_LLRLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2040, 2032, 8)]

def vigesimalCrossRects_LLRLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2048, 2040, 8)]

def vigesimalCrossRects_LLRLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2056, 2048, 8)]

def vigesimalCrossRects_LLRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2064, 2056, 8)]

def vigesimalCrossRects_LLRLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2072, 2064, 8)]

def vigesimalCrossRects_LLRLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2080, 2072, 8)]

def vigesimalCrossRects_LLRLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2084, 2080, 4)]

def vigesimalCrossRects_LLRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2088, 2084, 4)]

def vigesimalCrossRects_LLRLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2092, 2088, 4)]

def vigesimalCrossRects_LLRLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2096, 2092, 4)]

def vigesimalCrossRects_LLRLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2104, 2096, 8)]

def vigesimalCrossRects_LLRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2112, 2104, 8)]

def vigesimalCrossRects_LLRLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2070, 2112, 8)]

def vigesimalCrossRects_LLRLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(2070, 50, 2112, 8)]

def vigesimalCrossRects_LLRLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2070, 2120, 8)]

def vigesimalCrossRects_LLRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(2070, 58, 2120, 8)]

def vigesimalCrossRects_LLRLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2136, 2128, 8)]

def vigesimalCrossRects_LLRLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2140, 2136, 4)]

def vigesimalCrossRects_LLRLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2144, 2140, 4)]

def vigesimalCrossRects_LLRLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1573, 2144, 16)]

def vigesimalCrossRects_LLRLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1573, 587, 2144, 16)]

def vigesimalCrossRects_LLRLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1294, 2160, 16)]

def vigesimalCrossRects_LLRLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1294, 870, 2160, 16)]

def vigesimalCrossRects_LLRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(2164, 12, 2160, 16)]

def vigesimalCrossRects_LLRLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 802, 2176, 32)]

def vigesimalCrossRects_LLRLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(802, 342, 2176, 32)]

def vigesimalCrossRects_LLRLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1144, 235, 2176, 32)]

def vigesimalCrossRects_LLRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1379, 342, 2176, 32)]

def vigesimalCrossRects_LLRLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1721, 373, 2176, 32)]

def vigesimalCrossRects_LLRLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(2094, 114, 2176, 32)]

def vigesimalCrossRects_LLRLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2212, 2208, 4)]

def vigesimalCrossRects_LLRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2216, 2212, 4)]

def vigesimalCrossRects_LLRLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2224, 2216, 8)]

def vigesimalCrossRects_LLRLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1401, 2224, 16)]

def vigesimalCrossRects_LLRLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1401, 839, 2224, 16)]

def vigesimalCrossRects_LLRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2244, 2240, 4)]

def vigesimalCrossRects_LLRLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2247, 2244, 4)]

def vigesimalCrossRects_LLRLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(2247, 1, 2244, 4), (0, 2252, 2248, 4)]

def vigesimalCrossRects_LLRLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2256, 2252, 4)]

def vigesimalCrossRects_LLRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2264, 2256, 8)]

def vigesimalCrossRects_LLRLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2272, 2264, 8)]

def vigesimalCrossRects_LLRLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 748, 2272, 32)]

def vigesimalCrossRects_LLRLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(748, 404, 2272, 32)]

def vigesimalCrossRects_LLRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1152, 320, 2272, 32)]

def vigesimalCrossRects_LLRLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1472, 492, 2272, 32)]

def vigesimalCrossRects_LLRLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1964, 313, 2272, 32)]

def vigesimalCrossRects_LLRLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(2277, 27, 2272, 32)]

def vigesimalCrossRects_LLRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 838, 2304, 32)]

def vigesimalCrossRects_LLRRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(838, 451, 2304, 32)]

def vigesimalCrossRects_LLRRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1289, 348, 2304, 32)]

def vigesimalCrossRects_LLRRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1637, 475, 2304, 32)]

def vigesimalCrossRects_LLRRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(2112, 224, 2304, 32)]

def vigesimalCrossRects_LLRRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1348, 2336, 16)]

def vigesimalCrossRects_LLRRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1348, 1004, 2336, 16)]

def vigesimalCrossRects_LLRRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2356, 2352, 4)]

def vigesimalCrossRects_LLRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2360, 2356, 4), (0, 2362, 2360, 2)]

def vigesimalCrossRects_LLRRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2364, 2362, 2)]

def vigesimalCrossRects_LLRRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2368, 2364, 4)]

def vigesimalCrossRects_LLRRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2207, 2368, 16)]

def vigesimalCrossRects_LLRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(2207, 177, 2368, 16)]

def vigesimalCrossRects_LLRRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2392, 2384, 8)]

def vigesimalCrossRects_LLRRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2400, 2392, 8)]

def vigesimalCrossRects_LLRRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1774, 2400, 16)]

def vigesimalCrossRects_LLRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1774, 642, 2400, 16)]

def vigesimalCrossRects_LLRRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1399, 2416, 16)]

def vigesimalCrossRects_LLRRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1399, 1033, 2416, 16)]

def vigesimalCrossRects_LLRRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1848, 2432, 8)]

def vigesimalCrossRects_LLRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1848, 592, 2432, 8)]

def vigesimalCrossRects_LLRRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2444, 2440, 4)]

def vigesimalCrossRects_LLRRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2446, 2444, 2), (0, 2448, 2446, 2)]

def vigesimalCrossRects_LLRRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2445, 2448, 4)]

def vigesimalCrossRects_LLRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(2445, 7, 2448, 4), (0, 2456, 2452, 4)]

def vigesimalCrossRects_LLRRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2464, 2456, 8)]

def vigesimalCrossRects_LLRRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2472, 2464, 8)]

def vigesimalCrossRects_LLRRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1871, 2472, 8)]

def vigesimalCrossRects_LLRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1871, 609, 2472, 8)]

def vigesimalCrossRects_LLRRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2150, 2480, 8)]

def vigesimalCrossRects_LLRRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(2150, 338, 2480, 8)]

def vigesimalCrossRects_LLRRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1788, 2488, 8)]

def vigesimalCrossRects_LLRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1788, 708, 2488, 8)]

def vigesimalCrossRects_LLRRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1379, 2496, 8)]

def vigesimalCrossRects_LLRRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1379, 847, 2496, 8)]

def vigesimalCrossRects_LLRRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(2226, 278, 2496, 8)]

def vigesimalCrossRects_LLRRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2512, 2504, 8)]

def vigesimalCrossRects_LLRRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1647, 2512, 16)]

def vigesimalCrossRects_LLRRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1647, 881, 2512, 16)]

def vigesimalCrossRects_LLRRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1122, 2528, 32)]

def vigesimalCrossRects_LLRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1122, 498, 2528, 32)]

def vigesimalCrossRects_LLRRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1620, 524, 2528, 32)]

def vigesimalCrossRects_LLRRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(2144, 416, 2528, 32)]

def vigesimalCrossRects_LLRRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1293, 2560, 16)]

def vigesimalCrossRects_LLRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1293, 955, 2560, 16)]

def vigesimalCrossRects_LLRRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(2248, 328, 2560, 16)]

def vigesimalCrossRects_LLRRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1113, 2576, 16)]

def vigesimalCrossRects_LLRRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1113, 490, 2576, 16)]

def vigesimalCrossRects_LLRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1603, 724, 2576, 16)]

def vigesimalCrossRects_LLRRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(2327, 265, 2576, 16)]

def vigesimalCrossRects_LLRRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2250, 2592, 16)]

def vigesimalCrossRects_LLRRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(2250, 358, 2592, 16)]

def vigesimalCrossRects_LLRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2612, 2608, 4)]

def vigesimalCrossRects_LLRRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2616, 2612, 4)]

def vigesimalCrossRects_LLRRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2620, 2616, 4)]

def vigesimalCrossRects_LLRRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2624, 2620, 4)]

def vigesimalCrossRects_LLRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2632, 2624, 8)]

def vigesimalCrossRects_LLRRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2636, 2632, 4)]

def vigesimalCrossRects_LLRRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2640, 2636, 4)]

def vigesimalCrossRects_LLRRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1166, 2640, 16)]

def vigesimalCrossRects_LLRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1166, 739, 2640, 16)]

def vigesimalCrossRects_LLRRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1905, 692, 2640, 16)]

def vigesimalCrossRects_LLRRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(2597, 59, 2640, 16)]

def vigesimalCrossRects_LLRRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 916, 2656, 32)]

def vigesimalCrossRects_LLRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(916, 746, 2656, 32)]

def vigesimalCrossRects_LRLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1662, 681, 2656, 32)]

def vigesimalCrossRects_LRLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(2343, 345, 2656, 32)]

def vigesimalCrossRects_LRLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1116, 2688, 32)]

def vigesimalCrossRects_LRLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1116, 820, 2688, 32)]

def vigesimalCrossRects_LRLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1936, 659, 2688, 32)]

def vigesimalCrossRects_LRLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(2595, 125, 2688, 32)]

def vigesimalCrossRects_LRLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 987, 2720, 32)]

def vigesimalCrossRects_LRLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(987, 652, 2720, 32)]

def vigesimalCrossRects_LRLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1639, 688, 2720, 32)]

def vigesimalCrossRects_LRLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(2327, 425, 2720, 32)]

def vigesimalCrossRects_LRLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1609, 2752, 16)]

def vigesimalCrossRects_LRLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1609, 1057, 2752, 16)]

def vigesimalCrossRects_LRLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(2666, 102, 2752, 16)]

def vigesimalCrossRects_LRLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1896, 2768, 16)]

def vigesimalCrossRects_LRLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1896, 888, 2768, 16)]

def vigesimalCrossRects_LRLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1087, 2784, 32)]

def vigesimalCrossRects_LRLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1087, 710, 2784, 32)]

def vigesimalCrossRects_LRLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1797, 803, 2784, 32)]

def vigesimalCrossRects_LRLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(2600, 216, 2784, 32)]

def vigesimalCrossRects_LRLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2832, 2816, 16)]

def vigesimalCrossRects_LRLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2848, 2832, 16)]

def vigesimalCrossRects_LRLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2880, 2848, 32)]

def vigesimalCrossRects_LRLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2896, 2880, 16)]

def vigesimalCrossRects_LRLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2912, 2896, 16)]

def vigesimalCrossRects_LRLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2928, 2912, 16)]

def vigesimalCrossRects_LRLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2944, 2928, 16)]

def vigesimalCrossRects_LRLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2976, 2944, 32)]

def vigesimalCrossRects_LRLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2992, 2976, 16)]

def vigesimalCrossRects_LRLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3008, 2992, 16), (0, 3040, 3008, 32), (0, 3072, 3040, 32)]

def vigesimalCrossRects_LRLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3104, 3072, 32), (0, 3136, 3104, 32)]

def vigesimalCrossRects_LRLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3168, 3136, 32), (0, 3200, 3168, 32)]

def vigesimalCrossRects_LRLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3232, 3200, 32), (0, 3264, 3232, 32)]

def vigesimalCrossRects_LRLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3296, 3264, 32)]

def vigesimalCrossRects_LRLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3328, 3296, 32)]

def vigesimalCrossRects_LRLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3360, 3328, 32)]

def vigesimalCrossRects_LRLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3392, 3360, 32)]

def vigesimalCrossRects_LRLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3424, 3392, 32)]

def vigesimalCrossRects_LRLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3456, 3424, 32)]

def vigesimalCrossRects_LRLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3488, 3456, 32)]

def vigesimalCrossRects_LRLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3520, 3488, 32)]

def vigesimalCrossRects_LRLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3536, 3520, 16)]

def vigesimalCrossRects_LRLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3552, 3536, 16)]

def vigesimalCrossRects_LRLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3584, 3552, 32)]

def vigesimalCrossRects_LRLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3616, 3584, 32)]

def vigesimalCrossRects_LRLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3631, 3616, 16)]

def vigesimalCrossRects_LRLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(3631, 1, 3616, 16), (0, 3648, 3632, 16)]

def vigesimalCrossRects_LRLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3613, 3648, 16)]

def vigesimalCrossRects_LRLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(3613, 51, 3648, 16)]

def vigesimalCrossRects_LRLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3680, 3664, 16)]

def vigesimalCrossRects_LRLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3696, 3680, 16)]

def vigesimalCrossRects_LRLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3712, 3696, 16)]

def vigesimalCrossRects_LRLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3728, 3712, 16)]

def vigesimalCrossRects_LRLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3736, 3728, 8)]

def vigesimalCrossRects_LRLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3744, 3736, 8)]

def vigesimalCrossRects_LRLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3760, 3744, 16)]

def vigesimalCrossRects_LRLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3776, 3760, 16), (0, 3792, 3776, 16)]

def vigesimalCrossRects_LRLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3808, 3792, 16)]

def vigesimalCrossRects_LRLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3575, 3808, 32)]

def vigesimalCrossRects_LRLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(3575, 245, 3808, 32)]

def vigesimalCrossRects_LRLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(3820, 20, 3808, 32)]

def vigesimalCrossRects_LRLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3809, 3840, 16)]

def vigesimalCrossRects_LRLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(3809, 47, 3840, 16)]

def vigesimalCrossRects_LRLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3864, 3856, 8)]

def vigesimalCrossRects_LRLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3872, 3864, 8)]

def vigesimalCrossRects_LRLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3867, 3872, 16)]

def vigesimalCrossRects_LRLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(3867, 21, 3872, 16), (0, 3904, 3888, 16)]

def vigesimalCrossRects_LRLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3920, 3904, 16)]

def vigesimalCrossRects_LRLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3936, 3920, 16)]

def vigesimalCrossRects_LRLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3670, 3936, 32)]

def vigesimalCrossRects_LRLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(3670, 276, 3936, 32)]

def vigesimalCrossRects_LRLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(3946, 22, 3936, 32)]

def vigesimalCrossRects_LRLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3976, 3968, 8)]

def vigesimalCrossRects_LRLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3984, 3976, 8)]

def vigesimalCrossRects_LRLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3992, 3984, 8)]

def vigesimalCrossRects_LRLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4000, 3992, 8)]

def vigesimalCrossRects_LRLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4016, 4000, 16)]

def vigesimalCrossRects_LRLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4024, 4016, 8), (0, 4032, 4024, 8)]

def vigesimalCrossRects_LRLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4048, 4032, 16)]

def vigesimalCrossRects_LRLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4064, 4048, 16)]

def vigesimalCrossRects_LRLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4072, 4064, 8)]

def vigesimalCrossRects_LRLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4080, 4072, 8)]

def vigesimalCrossRects_LRLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4096, 4080, 16)]

def vigesimalCrossRects_LRLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3802, 4096, 16)]

def vigesimalCrossRects_LRLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(3802, 310, 4096, 16)]

def vigesimalCrossRects_LRLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4120, 4112, 8)]

def vigesimalCrossRects_LRLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4128, 4120, 8)]

def vigesimalCrossRects_LRLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3590, 4128, 16)]

def vigesimalCrossRects_LRLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(3590, 219, 4128, 16)]

def vigesimalCrossRects_LRLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(3809, 335, 4128, 16)]

def vigesimalCrossRects_LRLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4160, 4144, 16)]

def vigesimalCrossRects_LRLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4192, 4160, 32)]

def vigesimalCrossRects_LRLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4200, 4192, 8)]

def vigesimalCrossRects_LRLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4208, 4200, 8)]

def vigesimalCrossRects_LRLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4216, 4208, 8)]

def vigesimalCrossRects_LRLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4224, 4216, 8)]

def vigesimalCrossRects_LRLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4232, 4224, 8)]

def vigesimalCrossRects_LRLRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4240, 4232, 8)]

def vigesimalCrossRects_LRLRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4256, 4240, 16)]

def vigesimalCrossRects_LRLRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4272, 4256, 16)]

def vigesimalCrossRects_LRLRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4288, 4272, 16)]

def vigesimalCrossRects_LRLRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4304, 4288, 16)]

def vigesimalCrossRects_LRLRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4312, 4304, 8)]

def vigesimalCrossRects_LRLRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4320, 4312, 8), (0, 4328, 4320, 8)]

def vigesimalCrossRects_LRLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4336, 4328, 8)]

def vigesimalCrossRects_LRLRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4352, 4336, 16)]

def vigesimalCrossRects_LRLRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4360, 4352, 8)]

def vigesimalCrossRects_LRLRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4364, 4360, 4)]

def vigesimalCrossRects_LRLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4368, 4364, 4)]

def vigesimalCrossRects_LRLRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4384, 4368, 16)]

def vigesimalCrossRects_LRLRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4392, 4384, 8)]

def vigesimalCrossRects_LRLRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4400, 4392, 8)]

def vigesimalCrossRects_LRLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4219, 4400, 8)]

def vigesimalCrossRects_LRLRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(4219, 189, 4400, 8), (0, 4416, 4408, 8)]

def vigesimalCrossRects_LRLRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4432, 4416, 16)]

def vigesimalCrossRects_LRLRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4440, 4432, 8)]

def vigesimalCrossRects_LRLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4448, 4440, 8)]

def vigesimalCrossRects_LRLRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4137, 4448, 16)]

def vigesimalCrossRects_LRLRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(4137, 327, 4448, 16)]

def vigesimalCrossRects_LRLRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4472, 4464, 8)]

def vigesimalCrossRects_LRLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4480, 4472, 8)]

def vigesimalCrossRects_LRLRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4496, 4480, 16)]

def vigesimalCrossRects_LRLRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4500, 4496, 4), (0, 4504, 4500, 4)]

def vigesimalCrossRects_LRLRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4512, 4504, 8)]

def vigesimalCrossRects_LRLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4516, 4512, 4)]

def vigesimalCrossRects_LRLRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4520, 4516, 4)]

def vigesimalCrossRects_LRLRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4528, 4520, 8)]

def vigesimalCrossRects_LRLRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4023, 4528, 16)]

def vigesimalCrossRects_LRLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(4023, 521, 4528, 16)]

def vigesimalCrossRects_LRRLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4552, 4544, 8)]

def vigesimalCrossRects_LRRLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4560, 4552, 8)]

def vigesimalCrossRects_LRRLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3861, 4560, 16)]

def vigesimalCrossRects_LRRLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(3861, 715, 4560, 16)]

def vigesimalCrossRects_LRRLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4231, 4576, 16)]

def vigesimalCrossRects_LRRLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(4231, 361, 4576, 16)]

def vigesimalCrossRects_LRRLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4600, 4592, 8)]

def vigesimalCrossRects_LRRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4604, 4600, 4), (0, 4606, 4604, 2)]

def vigesimalCrossRects_LRRLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4608, 4606, 2)]

def vigesimalCrossRects_LRRLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3674, 4608, 32)]

def vigesimalCrossRects_LRRLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(3674, 764, 4608, 32)]

def vigesimalCrossRects_LRRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(4438, 202, 4608, 32)]

def vigesimalCrossRects_LRRLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4552, 4640, 8)]

def vigesimalCrossRects_LRRLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(4552, 96, 4640, 8), (0, 4656, 4648, 8)]

def vigesimalCrossRects_LRRLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4664, 4656, 8)]

def vigesimalCrossRects_LRRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4672, 4664, 8)]

def vigesimalCrossRects_LRRLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3994, 4672, 32)]

def vigesimalCrossRects_LRRLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(3994, 692, 4672, 32)]

def vigesimalCrossRects_LRRLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(4686, 18, 4672, 32)]

def vigesimalCrossRects_LRRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3793, 4704, 16)]

def vigesimalCrossRects_LRRLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(3793, 927, 4704, 16)]

def vigesimalCrossRects_LRRLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4728, 4720, 8)]

def vigesimalCrossRects_LRRLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4736, 4728, 8)]

def vigesimalCrossRects_LRRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4745, 4736, 32)]

def vigesimalCrossRects_LRRLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(4745, 23, 4736, 32), (0, 4776, 4768, 8)]

def vigesimalCrossRects_LRRLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4784, 4776, 8)]

def vigesimalCrossRects_LRRLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4527, 4784, 16)]

def vigesimalCrossRects_LRRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(4527, 273, 4784, 16)]

def vigesimalCrossRects_LRRLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4816, 4800, 16)]

def vigesimalCrossRects_LRRLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4824, 4816, 8)]

def vigesimalCrossRects_LRRLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4832, 4824, 8)]

def vigesimalCrossRects_LRRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4840, 4832, 8)]

def vigesimalCrossRects_LRRLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4842, 4840, 8)]

def vigesimalCrossRects_LRRLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(4842, 6, 4840, 8), (0, 4864, 4848, 16)]

def vigesimalCrossRects_LRRLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4872, 4864, 8)]

def vigesimalCrossRects_LRRLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4880, 4872, 8), (0, 4888, 4880, 8)]

def vigesimalCrossRects_LRRLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4887, 4888, 8)]

def vigesimalCrossRects_LRRLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(4887, 9, 4888, 8)]

def vigesimalCrossRects_LRRLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3676, 4896, 32)]

def vigesimalCrossRects_LRRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(3676, 561, 4896, 32)]

def vigesimalCrossRects_LRRLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(4237, 664, 4896, 32)]

def vigesimalCrossRects_LRRLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(4901, 27, 4896, 32)]

def vigesimalCrossRects_LRRLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3688, 4928, 32)]

def vigesimalCrossRects_LRRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(3688, 638, 4928, 32)]

def vigesimalCrossRects_LRRLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(4326, 634, 4928, 32)]

def vigesimalCrossRects_LRRLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4282, 4960, 8)]

def vigesimalCrossRects_LRRLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(4282, 686, 4960, 8)]

def vigesimalCrossRects_LRRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4976, 4968, 8)]

def vigesimalCrossRects_LRRLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4992, 4976, 16)]

def vigesimalCrossRects_LRRLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5008, 4992, 16)]

def vigesimalCrossRects_LRRLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5016, 5008, 8)]

def vigesimalCrossRects_LRRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5020, 5016, 4)]

def vigesimalCrossRects_LRRLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5024, 5020, 4)]

def vigesimalCrossRects_LRRLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4873, 5024, 16)]

def vigesimalCrossRects_LRRLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(4873, 167, 5024, 16), (0, 5048, 5040, 8)]

def vigesimalCrossRects_LRRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5052, 5048, 4)]

def vigesimalCrossRects_LRRLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5056, 5052, 4)]

def vigesimalCrossRects_LRRLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4974, 5056, 8)]

def vigesimalCrossRects_LRRLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(4974, 90, 5056, 8), (0, 5072, 5064, 8)]

def vigesimalCrossRects_LRRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5088, 5072, 16)]

def vigesimalCrossRects_LRRLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5096, 5088, 8)]

def vigesimalCrossRects_LRRLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5099, 5096, 8)]

def vigesimalCrossRects_LRRLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(5099, 5, 5096, 8), (0, 5108, 5104, 4)]

def vigesimalCrossRects_LRRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5112, 5108, 4)]

def vigesimalCrossRects_LRRRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5120, 5112, 8)]

def vigesimalCrossRects_LRRRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4500, 5120, 16)]

def vigesimalCrossRects_LRRRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(4500, 636, 5120, 16)]

def vigesimalCrossRects_LRRRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4791, 5136, 16)]

def vigesimalCrossRects_LRRRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(4791, 361, 5136, 16)]

def vigesimalCrossRects_LRRRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3705, 5152, 32)]

def vigesimalCrossRects_LRRRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(3705, 514, 5152, 32)]

def vigesimalCrossRects_LRRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(4219, 437, 5152, 32)]

def vigesimalCrossRects_LRRRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(4656, 387, 5152, 32)]

def vigesimalCrossRects_LRRRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(5043, 141, 5152, 32)]

def vigesimalCrossRects_LRRRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5192, 5184, 8)]

def vigesimalCrossRects_LRRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5200, 5192, 8)]

def vigesimalCrossRects_LRRRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5204, 5200, 4)]

def vigesimalCrossRects_LRRRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5208, 5204, 4)]

def vigesimalCrossRects_LRRRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5216, 5208, 8)]

def vigesimalCrossRects_LRRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4086, 5216, 32)]

def vigesimalCrossRects_LRRRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(4086, 728, 5216, 32)]

def vigesimalCrossRects_LRRRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(4814, 434, 5216, 32)]

def vigesimalCrossRects_LRRRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4503, 5248, 32)]

def vigesimalCrossRects_LRRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(4503, 777, 5248, 32)]

def vigesimalCrossRects_LRRRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5288, 5280, 8)]

def vigesimalCrossRects_LRRRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5296, 5288, 8)]

def vigesimalCrossRects_LRRRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5025, 5296, 16)]

def vigesimalCrossRects_LRRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(5025, 287, 5296, 16)]

def vigesimalCrossRects_LRRRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5317, 5312, 8)]

def vigesimalCrossRects_LRRRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(5317, 3, 5312, 8), (0, 5324, 5320, 4)]

def vigesimalCrossRects_LRRRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5147, 5324, 4)]

def vigesimalCrossRects_LRRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(5147, 181, 5324, 4)]

def vigesimalCrossRects_LRRRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5330, 5328, 8)]

def vigesimalCrossRects_LRRRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(5330, 6, 5328, 8), (0, 5340, 5336, 4)]

def vigesimalCrossRects_LRRRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5344, 5340, 4)]

def vigesimalCrossRects_LRRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4384, 5344, 32)]

def vigesimalCrossRects_LRRRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(4384, 599, 5344, 32)]

def vigesimalCrossRects_LRRRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(4983, 393, 5344, 32)]

def vigesimalCrossRects_LRRRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4840, 5376, 32)]

def vigesimalCrossRects_LRRRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(4840, 568, 5376, 32)]

def vigesimalCrossRects_LRRRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5220, 5408, 16)]

def vigesimalCrossRects_LRRRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(5220, 204, 5408, 16)]

def vigesimalCrossRects_LRRRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5432, 5424, 8)]

def vigesimalCrossRects_LRRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5440, 5432, 8)]

def vigesimalCrossRects_LRRRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3947, 5440, 32)]

def vigesimalCrossRects_LRRRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(3947, 533, 5440, 32)]

def vigesimalCrossRects_LRRRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(4480, 613, 5440, 32)]

def vigesimalCrossRects_LRRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(5093, 379, 5440, 32)]

def vigesimalCrossRects_LRRRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5480, 5472, 8)]

def vigesimalCrossRects_LRRRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5488, 5480, 8)]

def vigesimalCrossRects_LRRRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5496, 5488, 8)]

def vigesimalCrossRects_LRRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5504, 5496, 8)]

def vigesimalCrossRects_LRRRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3850, 5504, 16)]

def vigesimalCrossRects_LRRRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(3850, 1104, 5504, 16)]

def vigesimalCrossRects_LRRRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(4954, 566, 5504, 16)]

def vigesimalCrossRects_LRRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3997, 5520, 16)]

def vigesimalCrossRects_LRRRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(3997, 1096, 5520, 16)]

def vigesimalCrossRects_LRRRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(5093, 443, 5520, 16)]

def vigesimalCrossRects_LRRRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3690, 5536, 32)]

def vigesimalCrossRects_LRRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(3690, 643, 5536, 32)]

def vigesimalCrossRects_LRRRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(4333, 736, 5536, 32)]

def vigesimalCrossRects_LRRRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(5069, 499, 5536, 32)]

def vigesimalCrossRects_LRRRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5284, 5568, 8)]

def vigesimalCrossRects_LRRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(5284, 292, 5568, 8)]

def vigesimalCrossRects_LRRRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5584, 5576, 8)]

def vigesimalCrossRects_LRRRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5600, 5584, 16)]

def vigesimalCrossRects_LRRRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5608, 5600, 8)]

def vigesimalCrossRects_LRRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5446, 5608, 8)]

def vigesimalCrossRects_RLLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(5446, 170, 5608, 8)]

def vigesimalCrossRects_RLLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5480, 5616, 8)]

def vigesimalCrossRects_RLLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(5480, 144, 5616, 8), (0, 5632, 5624, 8)]

def vigesimalCrossRects_RLLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5636, 5632, 4)]

def vigesimalCrossRectNode_LLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLLLLL ++ vigesimalCrossRects_LLLLLLLLLR

def vigesimalCrossRectNode_LLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLLLRL ++ vigesimalCrossRects_LLLLLLLLRR

def vigesimalCrossRectNode_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLLLL ++ vigesimalCrossRectNode_LLLLLLLR

def vigesimalCrossRectNode_LLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLLRLL ++ vigesimalCrossRects_LLLLLLLRLR

def vigesimalCrossRectNode_LLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLLRRL ++ vigesimalCrossRects_LLLLLLLRRR

def vigesimalCrossRectNode_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLLRL ++ vigesimalCrossRectNode_LLLLLLRR

def vigesimalCrossRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLLL ++ vigesimalCrossRectNode_LLLLLLR

def vigesimalCrossRectNode_LLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLRLLL ++ vigesimalCrossRects_LLLLLLRLLR

def vigesimalCrossRectNode_LLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLRLRL ++ vigesimalCrossRects_LLLLLLRLRR

def vigesimalCrossRectNode_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLRLL ++ vigesimalCrossRectNode_LLLLLRLR

def vigesimalCrossRectNode_LLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLRRLL ++ vigesimalCrossRects_LLLLLLRRLR

def vigesimalCrossRectNode_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLRRRL ++ vigesimalCrossRects_LLLLLLRRRR

def vigesimalCrossRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLRRL ++ vigesimalCrossRectNode_LLLLLRRR

def vigesimalCrossRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLRL ++ vigesimalCrossRectNode_LLLLLRR

def vigesimalCrossRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLL ++ vigesimalCrossRectNode_LLLLLR

def vigesimalCrossRectNode_LLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRLLLL ++ vigesimalCrossRects_LLLLLRLLLR

def vigesimalCrossRectNode_LLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRLLRL ++ vigesimalCrossRects_LLLLLRLLRR

def vigesimalCrossRectNode_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRLLL ++ vigesimalCrossRectNode_LLLLRLLR

def vigesimalCrossRectNode_LLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRLRLL ++ vigesimalCrossRects_LLLLLRLRLR

def vigesimalCrossRectNode_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRLRRL ++ vigesimalCrossRects_LLLLLRLRRR

def vigesimalCrossRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRLRL ++ vigesimalCrossRectNode_LLLLRLRR

def vigesimalCrossRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRLL ++ vigesimalCrossRectNode_LLLLRLR

def vigesimalCrossRectNode_LLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRRLLL ++ vigesimalCrossRects_LLLLLRRLLR

def vigesimalCrossRectNode_LLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRRLRL ++ vigesimalCrossRects_LLLLLRRLRR

def vigesimalCrossRectNode_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRRLL ++ vigesimalCrossRectNode_LLLLRRLR

def vigesimalCrossRectNode_LLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRRRLL ++ vigesimalCrossRects_LLLLLRRRLR

def vigesimalCrossRectNode_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRRRRL ++ vigesimalCrossRects_LLLLLRRRRR

def vigesimalCrossRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRRRL ++ vigesimalCrossRectNode_LLLLRRRR

def vigesimalCrossRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRRL ++ vigesimalCrossRectNode_LLLLRRR

def vigesimalCrossRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRL ++ vigesimalCrossRectNode_LLLLRR

def vigesimalCrossRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLL ++ vigesimalCrossRectNode_LLLLR

def vigesimalCrossRectNode_LLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLLLLL ++ vigesimalCrossRects_LLLLRLLLLR

def vigesimalCrossRectNode_LLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLLLRL ++ vigesimalCrossRects_LLLLRLLLRR

def vigesimalCrossRectNode_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLLLL ++ vigesimalCrossRectNode_LLLRLLLR

def vigesimalCrossRectNode_LLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLLRLL ++ vigesimalCrossRects_LLLLRLLRLR

def vigesimalCrossRectNode_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLLRRL ++ vigesimalCrossRects_LLLLRLLRRR

def vigesimalCrossRectNode_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLLRL ++ vigesimalCrossRectNode_LLLRLLRR

def vigesimalCrossRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLLL ++ vigesimalCrossRectNode_LLLRLLR

def vigesimalCrossRectNode_LLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLRLLL ++ vigesimalCrossRects_LLLLRLRLLR

def vigesimalCrossRectNode_LLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLRLRL ++ vigesimalCrossRects_LLLLRLRLRR

def vigesimalCrossRectNode_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLRLL ++ vigesimalCrossRectNode_LLLRLRLR

def vigesimalCrossRectNode_LLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLRRLL ++ vigesimalCrossRects_LLLLRLRRLR

def vigesimalCrossRectNode_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLRRRL ++ vigesimalCrossRects_LLLLRLRRRR

def vigesimalCrossRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLRRL ++ vigesimalCrossRectNode_LLLRLRRR

def vigesimalCrossRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLRL ++ vigesimalCrossRectNode_LLLRLRR

def vigesimalCrossRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLL ++ vigesimalCrossRectNode_LLLRLR

def vigesimalCrossRectNode_LLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRLLLL ++ vigesimalCrossRects_LLLLRRLLLR

def vigesimalCrossRectNode_LLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRLLRL ++ vigesimalCrossRects_LLLLRRLLRR

def vigesimalCrossRectNode_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRLLL ++ vigesimalCrossRectNode_LLLRRLLR

def vigesimalCrossRectNode_LLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRLRLL ++ vigesimalCrossRects_LLLLRRLRLR

def vigesimalCrossRectNode_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRLRRL ++ vigesimalCrossRects_LLLLRRLRRR

def vigesimalCrossRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRLRL ++ vigesimalCrossRectNode_LLLRRLRR

def vigesimalCrossRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRLL ++ vigesimalCrossRectNode_LLLRRLR

def vigesimalCrossRectNode_LLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRRLLL ++ vigesimalCrossRects_LLLLRRRLLR

def vigesimalCrossRectNode_LLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRRLRL ++ vigesimalCrossRects_LLLLRRRLRR

def vigesimalCrossRectNode_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRRLL ++ vigesimalCrossRectNode_LLLRRRLR

def vigesimalCrossRectNode_LLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRRRLL ++ vigesimalCrossRects_LLLLRRRRLR

def vigesimalCrossRectNode_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRRRRL ++ vigesimalCrossRects_LLLLRRRRRR

def vigesimalCrossRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRRRL ++ vigesimalCrossRectNode_LLLRRRRR

def vigesimalCrossRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRRL ++ vigesimalCrossRectNode_LLLRRRR

def vigesimalCrossRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRL ++ vigesimalCrossRectNode_LLLRRR

def vigesimalCrossRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRL ++ vigesimalCrossRectNode_LLLRR

def vigesimalCrossRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLL ++ vigesimalCrossRectNode_LLLR

def vigesimalCrossRectNode_LLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLLLLL ++ vigesimalCrossRects_LLLRLLLLLR

def vigesimalCrossRectNode_LLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLLLRL ++ vigesimalCrossRects_LLLRLLLLRR

def vigesimalCrossRectNode_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLLLL ++ vigesimalCrossRectNode_LLRLLLLR

def vigesimalCrossRectNode_LLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLLRLL ++ vigesimalCrossRects_LLLRLLLRLR

def vigesimalCrossRectNode_LLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLLRRL ++ vigesimalCrossRects_LLLRLLLRRR

def vigesimalCrossRectNode_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLLRL ++ vigesimalCrossRectNode_LLRLLLRR

def vigesimalCrossRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLLL ++ vigesimalCrossRectNode_LLRLLLR

def vigesimalCrossRectNode_LLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLRLLL ++ vigesimalCrossRects_LLLRLLRLLR

def vigesimalCrossRectNode_LLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLRLRL ++ vigesimalCrossRects_LLLRLLRLRR

def vigesimalCrossRectNode_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLRLL ++ vigesimalCrossRectNode_LLRLLRLR

def vigesimalCrossRectNode_LLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLRRLL ++ vigesimalCrossRects_LLLRLLRRLR

def vigesimalCrossRectNode_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLRRRL ++ vigesimalCrossRects_LLLRLLRRRR

def vigesimalCrossRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLRRL ++ vigesimalCrossRectNode_LLRLLRRR

def vigesimalCrossRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLRL ++ vigesimalCrossRectNode_LLRLLRR

def vigesimalCrossRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLL ++ vigesimalCrossRectNode_LLRLLR

def vigesimalCrossRectNode_LLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRLLLL ++ vigesimalCrossRects_LLLRLRLLLR

def vigesimalCrossRectNode_LLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRLLRL ++ vigesimalCrossRects_LLLRLRLLRR

def vigesimalCrossRectNode_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRLLL ++ vigesimalCrossRectNode_LLRLRLLR

def vigesimalCrossRectNode_LLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRLRLL ++ vigesimalCrossRects_LLLRLRLRLR

def vigesimalCrossRectNode_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRLRRL ++ vigesimalCrossRects_LLLRLRLRRR

def vigesimalCrossRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRLRL ++ vigesimalCrossRectNode_LLRLRLRR

def vigesimalCrossRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRLL ++ vigesimalCrossRectNode_LLRLRLR

def vigesimalCrossRectNode_LLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRRLLL ++ vigesimalCrossRects_LLLRLRRLLR

def vigesimalCrossRectNode_LLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRRLRL ++ vigesimalCrossRects_LLLRLRRLRR

def vigesimalCrossRectNode_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRRLL ++ vigesimalCrossRectNode_LLRLRRLR

def vigesimalCrossRectNode_LLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRRRLL ++ vigesimalCrossRects_LLLRLRRRLR

def vigesimalCrossRectNode_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRRRRL ++ vigesimalCrossRects_LLLRLRRRRR

def vigesimalCrossRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRRRL ++ vigesimalCrossRectNode_LLRLRRRR

def vigesimalCrossRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRRL ++ vigesimalCrossRectNode_LLRLRRR

def vigesimalCrossRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRL ++ vigesimalCrossRectNode_LLRLRR

def vigesimalCrossRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLL ++ vigesimalCrossRectNode_LLRLR

def vigesimalCrossRectNode_LLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLLLLL ++ vigesimalCrossRects_LLLRRLLLLR

def vigesimalCrossRectNode_LLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLLLRL ++ vigesimalCrossRects_LLLRRLLLRR

def vigesimalCrossRectNode_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLLLL ++ vigesimalCrossRectNode_LLRRLLLR

def vigesimalCrossRectNode_LLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLLRLL ++ vigesimalCrossRects_LLLRRLLRLR

def vigesimalCrossRectNode_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLLRRL ++ vigesimalCrossRects_LLLRRLLRRR

def vigesimalCrossRectNode_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLLRL ++ vigesimalCrossRectNode_LLRRLLRR

def vigesimalCrossRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLLL ++ vigesimalCrossRectNode_LLRRLLR

def vigesimalCrossRectNode_LLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLRLLL ++ vigesimalCrossRects_LLLRRLRLLR

def vigesimalCrossRectNode_LLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLRLRL ++ vigesimalCrossRects_LLLRRLRLRR

def vigesimalCrossRectNode_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLRLL ++ vigesimalCrossRectNode_LLRRLRLR

def vigesimalCrossRectNode_LLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLRRLL ++ vigesimalCrossRects_LLLRRLRRLR

def vigesimalCrossRectNode_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLRRRL ++ vigesimalCrossRects_LLLRRLRRRR

def vigesimalCrossRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLRRL ++ vigesimalCrossRectNode_LLRRLRRR

def vigesimalCrossRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLRL ++ vigesimalCrossRectNode_LLRRLRR

def vigesimalCrossRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLL ++ vigesimalCrossRectNode_LLRRLR

def vigesimalCrossRectNode_LLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRLLLL ++ vigesimalCrossRects_LLLRRRLLLR

def vigesimalCrossRectNode_LLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRLLRL ++ vigesimalCrossRects_LLLRRRLLRR

def vigesimalCrossRectNode_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRRLLL ++ vigesimalCrossRectNode_LLRRRLLR

def vigesimalCrossRectNode_LLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRLRLL ++ vigesimalCrossRects_LLLRRRLRLR

def vigesimalCrossRectNode_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRLRRL ++ vigesimalCrossRects_LLLRRRLRRR

def vigesimalCrossRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRRLRL ++ vigesimalCrossRectNode_LLRRRLRR

def vigesimalCrossRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRRLL ++ vigesimalCrossRectNode_LLRRRLR

def vigesimalCrossRectNode_LLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRRLLL ++ vigesimalCrossRects_LLLRRRRLLR

def vigesimalCrossRectNode_LLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRRLRL ++ vigesimalCrossRects_LLLRRRRLRR

def vigesimalCrossRectNode_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRRRLL ++ vigesimalCrossRectNode_LLRRRRLR

def vigesimalCrossRectNode_LLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRRRLL ++ vigesimalCrossRects_LLLRRRRRLR

def vigesimalCrossRectNode_LLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRRRRR ++ vigesimalCrossRects_LLRLLLLLLL

def vigesimalCrossRectNode_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRRRRL ++ vigesimalCrossRectNode_LLRRRRRRR

def vigesimalCrossRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRRRRL ++ vigesimalCrossRectNode_LLRRRRRR

def vigesimalCrossRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRRRL ++ vigesimalCrossRectNode_LLRRRRR

def vigesimalCrossRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRRL ++ vigesimalCrossRectNode_LLRRRR

def vigesimalCrossRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRL ++ vigesimalCrossRectNode_LLRRR

def vigesimalCrossRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRL ++ vigesimalCrossRectNode_LLRR

def vigesimalCrossRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLL ++ vigesimalCrossRectNode_LLR

def vigesimalCrossRectNode_LRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLLLLR ++ vigesimalCrossRects_LLRLLLLLRL

def vigesimalCrossRectNode_LRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLLLRR ++ vigesimalCrossRects_LLRLLLLRLL

def vigesimalCrossRectNode_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLLLL ++ vigesimalCrossRectNode_LRLLLLLR

def vigesimalCrossRectNode_LRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLLRLR ++ vigesimalCrossRects_LLRLLLLRRL

def vigesimalCrossRectNode_LRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLLRRR ++ vigesimalCrossRects_LLRLLLRLLL

def vigesimalCrossRectNode_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLLRL ++ vigesimalCrossRectNode_LRLLLLRR

def vigesimalCrossRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLLL ++ vigesimalCrossRectNode_LRLLLLR

def vigesimalCrossRectNode_LRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLRLLR ++ vigesimalCrossRects_LLRLLLRLRL

def vigesimalCrossRectNode_LRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLRLRR ++ vigesimalCrossRects_LLRLLLRRLL

def vigesimalCrossRectNode_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLRLL ++ vigesimalCrossRectNode_LRLLLRLR

def vigesimalCrossRectNode_LRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLRRLR ++ vigesimalCrossRects_LLRLLLRRRL

def vigesimalCrossRectNode_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLRRRR ++ vigesimalCrossRects_LLRLLRLLLL

def vigesimalCrossRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLRRL ++ vigesimalCrossRectNode_LRLLLRRR

def vigesimalCrossRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLRL ++ vigesimalCrossRectNode_LRLLLRR

def vigesimalCrossRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLL ++ vigesimalCrossRectNode_LRLLLR

def vigesimalCrossRectNode_LRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRLLLR ++ vigesimalCrossRects_LLRLLRLLRL

def vigesimalCrossRectNode_LRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRLLRR ++ vigesimalCrossRects_LLRLLRLRLL

def vigesimalCrossRectNode_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRLLL ++ vigesimalCrossRectNode_LRLLRLLR

def vigesimalCrossRectNode_LRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRLRLR ++ vigesimalCrossRects_LLRLLRLRRL

def vigesimalCrossRectNode_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRLRRR ++ vigesimalCrossRects_LLRLLRRLLL

def vigesimalCrossRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRLRL ++ vigesimalCrossRectNode_LRLLRLRR

def vigesimalCrossRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRLL ++ vigesimalCrossRectNode_LRLLRLR

def vigesimalCrossRectNode_LRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRRLLR ++ vigesimalCrossRects_LLRLLRRLRL

def vigesimalCrossRectNode_LRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRRLRR ++ vigesimalCrossRects_LLRLLRRRLL

def vigesimalCrossRectNode_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRRLL ++ vigesimalCrossRectNode_LRLLRRLR

def vigesimalCrossRectNode_LRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRRRLR ++ vigesimalCrossRects_LLRLLRRRRL

def vigesimalCrossRectNode_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRRRRR ++ vigesimalCrossRects_LLRLRLLLLL

def vigesimalCrossRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRRRL ++ vigesimalCrossRectNode_LRLLRRRR

def vigesimalCrossRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRRL ++ vigesimalCrossRectNode_LRLLRRR

def vigesimalCrossRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRL ++ vigesimalCrossRectNode_LRLLRR

def vigesimalCrossRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLL ++ vigesimalCrossRectNode_LRLLR

def vigesimalCrossRectNode_LRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLLLLR ++ vigesimalCrossRects_LLRLRLLLRL

def vigesimalCrossRectNode_LRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLLLRR ++ vigesimalCrossRects_LLRLRLLRLL

def vigesimalCrossRectNode_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLLLL ++ vigesimalCrossRectNode_LRLRLLLR

def vigesimalCrossRectNode_LRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLLRLR ++ vigesimalCrossRects_LLRLRLLRRL

def vigesimalCrossRectNode_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLLRRR ++ vigesimalCrossRects_LLRLRLRLLL

def vigesimalCrossRectNode_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLLRL ++ vigesimalCrossRectNode_LRLRLLRR

def vigesimalCrossRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLLL ++ vigesimalCrossRectNode_LRLRLLR

def vigesimalCrossRectNode_LRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLRLLR ++ vigesimalCrossRects_LLRLRLRLRL

def vigesimalCrossRectNode_LRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLRLRR ++ vigesimalCrossRects_LLRLRLRRLL

def vigesimalCrossRectNode_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLRLL ++ vigesimalCrossRectNode_LRLRLRLR

def vigesimalCrossRectNode_LRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLRRLR ++ vigesimalCrossRects_LLRLRLRRRL

def vigesimalCrossRectNode_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLRRRR ++ vigesimalCrossRects_LLRLRRLLLL

def vigesimalCrossRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLRRL ++ vigesimalCrossRectNode_LRLRLRRR

def vigesimalCrossRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLRL ++ vigesimalCrossRectNode_LRLRLRR

def vigesimalCrossRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLL ++ vigesimalCrossRectNode_LRLRLR

def vigesimalCrossRectNode_LRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRLLLR ++ vigesimalCrossRects_LLRLRRLLRL

def vigesimalCrossRectNode_LRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRLLRR ++ vigesimalCrossRects_LLRLRRLRLL

def vigesimalCrossRectNode_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRLLL ++ vigesimalCrossRectNode_LRLRRLLR

def vigesimalCrossRectNode_LRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRLRLR ++ vigesimalCrossRects_LLRLRRLRRL

def vigesimalCrossRectNode_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRLRRR ++ vigesimalCrossRects_LLRLRRRLLL

def vigesimalCrossRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRLRL ++ vigesimalCrossRectNode_LRLRRLRR

def vigesimalCrossRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRLL ++ vigesimalCrossRectNode_LRLRRLR

def vigesimalCrossRectNode_LRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRRLLR ++ vigesimalCrossRects_LLRLRRRLRL

def vigesimalCrossRectNode_LRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRRLRR ++ vigesimalCrossRects_LLRLRRRRLL

def vigesimalCrossRectNode_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRRLL ++ vigesimalCrossRectNode_LRLRRRLR

def vigesimalCrossRectNode_LRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRRRLR ++ vigesimalCrossRects_LLRLRRRRRL

def vigesimalCrossRectNode_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRRRRR ++ vigesimalCrossRects_LLRRLLLLLL

def vigesimalCrossRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRRRL ++ vigesimalCrossRectNode_LRLRRRRR

def vigesimalCrossRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRRL ++ vigesimalCrossRectNode_LRLRRRR

def vigesimalCrossRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRL ++ vigesimalCrossRectNode_LRLRRR

def vigesimalCrossRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRL ++ vigesimalCrossRectNode_LRLRR

def vigesimalCrossRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLL ++ vigesimalCrossRectNode_LRLR

def vigesimalCrossRectNode_LRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLLLLR ++ vigesimalCrossRects_LLRRLLLLRL

def vigesimalCrossRectNode_LRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLLLRR ++ vigesimalCrossRects_LLRRLLLRLL

def vigesimalCrossRectNode_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLLLL ++ vigesimalCrossRectNode_LRRLLLLR

def vigesimalCrossRectNode_LRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLLRLR ++ vigesimalCrossRects_LLRRLLLRRL

def vigesimalCrossRectNode_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLLRRR ++ vigesimalCrossRects_LLRRLLRLLL

def vigesimalCrossRectNode_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLLRL ++ vigesimalCrossRectNode_LRRLLLRR

def vigesimalCrossRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLLL ++ vigesimalCrossRectNode_LRRLLLR

def vigesimalCrossRectNode_LRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLRLLR ++ vigesimalCrossRects_LLRRLLRLRL

def vigesimalCrossRectNode_LRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLRLRR ++ vigesimalCrossRects_LLRRLLRRLL

def vigesimalCrossRectNode_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLRLL ++ vigesimalCrossRectNode_LRRLLRLR

def vigesimalCrossRectNode_LRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLRRLR ++ vigesimalCrossRects_LLRRLLRRRL

def vigesimalCrossRectNode_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLRRRR ++ vigesimalCrossRects_LLRRLRLLLL

def vigesimalCrossRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLRRL ++ vigesimalCrossRectNode_LRRLLRRR

def vigesimalCrossRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLRL ++ vigesimalCrossRectNode_LRRLLRR

def vigesimalCrossRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLL ++ vigesimalCrossRectNode_LRRLLR

def vigesimalCrossRectNode_LRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRLLLR ++ vigesimalCrossRects_LLRRLRLLRL

def vigesimalCrossRectNode_LRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRLLRR ++ vigesimalCrossRects_LLRRLRLRLL

def vigesimalCrossRectNode_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRLLL ++ vigesimalCrossRectNode_LRRLRLLR

def vigesimalCrossRectNode_LRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRLRLR ++ vigesimalCrossRects_LLRRLRLRRL

def vigesimalCrossRectNode_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRLRRR ++ vigesimalCrossRects_LLRRLRRLLL

def vigesimalCrossRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRLRL ++ vigesimalCrossRectNode_LRRLRLRR

def vigesimalCrossRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRLL ++ vigesimalCrossRectNode_LRRLRLR

def vigesimalCrossRectNode_LRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRRLLR ++ vigesimalCrossRects_LLRRLRRLRL

def vigesimalCrossRectNode_LRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRRLRR ++ vigesimalCrossRects_LLRRLRRRLL

def vigesimalCrossRectNode_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRRLL ++ vigesimalCrossRectNode_LRRLRRLR

def vigesimalCrossRectNode_LRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRRRLR ++ vigesimalCrossRects_LLRRLRRRRL

def vigesimalCrossRectNode_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRRRRR ++ vigesimalCrossRects_LLRRRLLLLL

def vigesimalCrossRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRRRL ++ vigesimalCrossRectNode_LRRLRRRR

def vigesimalCrossRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRRL ++ vigesimalCrossRectNode_LRRLRRR

def vigesimalCrossRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRL ++ vigesimalCrossRectNode_LRRLRR

def vigesimalCrossRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLL ++ vigesimalCrossRectNode_LRRLR

def vigesimalCrossRectNode_LRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLLLLR ++ vigesimalCrossRects_LLRRRLLLRL

def vigesimalCrossRectNode_LRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLLLRR ++ vigesimalCrossRects_LLRRRLLRLL

def vigesimalCrossRectNode_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLLLL ++ vigesimalCrossRectNode_LRRRLLLR

def vigesimalCrossRectNode_LRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLLRLR ++ vigesimalCrossRects_LLRRRLLRRL

def vigesimalCrossRectNode_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLLRRR ++ vigesimalCrossRects_LLRRRLRLLL

def vigesimalCrossRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLLRL ++ vigesimalCrossRectNode_LRRRLLRR

def vigesimalCrossRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLLL ++ vigesimalCrossRectNode_LRRRLLR

def vigesimalCrossRectNode_LRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLRLLR ++ vigesimalCrossRects_LLRRRLRLRL

def vigesimalCrossRectNode_LRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLRLRR ++ vigesimalCrossRects_LLRRRLRRLL

def vigesimalCrossRectNode_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLRLL ++ vigesimalCrossRectNode_LRRRLRLR

def vigesimalCrossRectNode_LRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLRRLR ++ vigesimalCrossRects_LLRRRLRRRL

def vigesimalCrossRectNode_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLRRRR ++ vigesimalCrossRects_LLRRRRLLLL

def vigesimalCrossRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLRRL ++ vigesimalCrossRectNode_LRRRLRRR

def vigesimalCrossRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLRL ++ vigesimalCrossRectNode_LRRRLRR

def vigesimalCrossRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLL ++ vigesimalCrossRectNode_LRRRLR

def vigesimalCrossRectNode_LRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRLLLR ++ vigesimalCrossRects_LLRRRRLLRL

def vigesimalCrossRectNode_LRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRLLRR ++ vigesimalCrossRects_LLRRRRLRLL

def vigesimalCrossRectNode_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRRLLL ++ vigesimalCrossRectNode_LRRRRLLR

def vigesimalCrossRectNode_LRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRLRLR ++ vigesimalCrossRects_LLRRRRLRRL

def vigesimalCrossRectNode_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRLRRR ++ vigesimalCrossRects_LLRRRRRLLL

def vigesimalCrossRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRRLRL ++ vigesimalCrossRectNode_LRRRRLRR

def vigesimalCrossRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRRLL ++ vigesimalCrossRectNode_LRRRRLR

def vigesimalCrossRectNode_LRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRRLLR ++ vigesimalCrossRects_LLRRRRRLRL

def vigesimalCrossRectNode_LRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRRLRR ++ vigesimalCrossRects_LLRRRRRRLL

def vigesimalCrossRectNode_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRRRLL ++ vigesimalCrossRectNode_LRRRRRLR

def vigesimalCrossRectNode_LRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRRRLR ++ vigesimalCrossRects_LLRRRRRRRL

def vigesimalCrossRectNode_LRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLLLLL ++ vigesimalCrossRects_LRLLLLLLLR

def vigesimalCrossRectNode_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRRRRR ++ vigesimalCrossRectNode_LRRRRRRRR

def vigesimalCrossRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRRRRL ++ vigesimalCrossRectNode_LRRRRRRR

def vigesimalCrossRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRRRL ++ vigesimalCrossRectNode_LRRRRRR

def vigesimalCrossRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRRL ++ vigesimalCrossRectNode_LRRRRR

def vigesimalCrossRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRL ++ vigesimalCrossRectNode_LRRRR

def vigesimalCrossRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRL ++ vigesimalCrossRectNode_LRRR

def vigesimalCrossRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRL ++ vigesimalCrossRectNode_LRR

def vigesimalCrossRectNode_L : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LL ++ vigesimalCrossRectNode_LR

def vigesimalCrossRectNode_RLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLLLRL ++ vigesimalCrossRects_LRLLLLLLRR

def vigesimalCrossRectNode_RLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLLRLL ++ vigesimalCrossRects_LRLLLLLRLR

def vigesimalCrossRectNode_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLLLL ++ vigesimalCrossRectNode_RLLLLLLR

def vigesimalCrossRectNode_RLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLLRRL ++ vigesimalCrossRects_LRLLLLLRRR

def vigesimalCrossRectNode_RLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLRLLL ++ vigesimalCrossRects_LRLLLLRLLR

def vigesimalCrossRectNode_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLLRL ++ vigesimalCrossRectNode_RLLLLLRR

def vigesimalCrossRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLLL ++ vigesimalCrossRectNode_RLLLLLR

def vigesimalCrossRectNode_RLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLRLRL ++ vigesimalCrossRects_LRLLLLRLRR

def vigesimalCrossRectNode_RLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLRRLL ++ vigesimalCrossRects_LRLLLLRRLR

def vigesimalCrossRectNode_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLRLL ++ vigesimalCrossRectNode_RLLLLRLR

def vigesimalCrossRectNode_RLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLRRRL ++ vigesimalCrossRects_LRLLLLRRRR

def vigesimalCrossRectNode_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRLLLL ++ vigesimalCrossRects_LRLLLRLLLR

def vigesimalCrossRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLRRL ++ vigesimalCrossRectNode_RLLLLRRR

def vigesimalCrossRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLRL ++ vigesimalCrossRectNode_RLLLLRR

def vigesimalCrossRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLL ++ vigesimalCrossRectNode_RLLLLR

def vigesimalCrossRectNode_RLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRLLRL ++ vigesimalCrossRects_LRLLLRLLRR

def vigesimalCrossRectNode_RLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRLRLL ++ vigesimalCrossRects_LRLLLRLRLR

def vigesimalCrossRectNode_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRLLL ++ vigesimalCrossRectNode_RLLLRLLR

def vigesimalCrossRectNode_RLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRLRRL ++ vigesimalCrossRects_LRLLLRLRRR

def vigesimalCrossRectNode_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRRLLL ++ vigesimalCrossRects_LRLLLRRLLR

def vigesimalCrossRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRLRL ++ vigesimalCrossRectNode_RLLLRLRR

def vigesimalCrossRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRLL ++ vigesimalCrossRectNode_RLLLRLR

def vigesimalCrossRectNode_RLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRRLRL ++ vigesimalCrossRects_LRLLLRRLRR

def vigesimalCrossRectNode_RLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRRRLL ++ vigesimalCrossRects_LRLLLRRRLR

def vigesimalCrossRectNode_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRRLL ++ vigesimalCrossRectNode_RLLLRRLR

def vigesimalCrossRectNode_RLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRRRRL ++ vigesimalCrossRects_LRLLLRRRRR

def vigesimalCrossRectNode_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLLLLL ++ vigesimalCrossRects_LRLLRLLLLR

def vigesimalCrossRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRRRL ++ vigesimalCrossRectNode_RLLLRRRR

def vigesimalCrossRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRRL ++ vigesimalCrossRectNode_RLLLRRR

def vigesimalCrossRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRL ++ vigesimalCrossRectNode_RLLLRR

def vigesimalCrossRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLL ++ vigesimalCrossRectNode_RLLLR

def vigesimalCrossRectNode_RLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLLLRL ++ vigesimalCrossRects_LRLLRLLLRR

def vigesimalCrossRectNode_RLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLLRLL ++ vigesimalCrossRects_LRLLRLLRLR

def vigesimalCrossRectNode_RLLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLLLL ++ vigesimalCrossRectNode_RLLRLLLR

def vigesimalCrossRectNode_RLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLLRRL ++ vigesimalCrossRects_LRLLRLLRRR

def vigesimalCrossRectNode_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLRLLL ++ vigesimalCrossRects_LRLLRLRLLR

def vigesimalCrossRectNode_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLLRL ++ vigesimalCrossRectNode_RLLRLLRR

def vigesimalCrossRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLLL ++ vigesimalCrossRectNode_RLLRLLR

def vigesimalCrossRectNode_RLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLRLRL ++ vigesimalCrossRects_LRLLRLRLRR

def vigesimalCrossRectNode_RLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLRRLL ++ vigesimalCrossRects_LRLLRLRRLR

def vigesimalCrossRectNode_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLRLL ++ vigesimalCrossRectNode_RLLRLRLR

def vigesimalCrossRectNode_RLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLRRRL ++ vigesimalCrossRects_LRLLRLRRRR

def vigesimalCrossRectNode_RLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRLLLL ++ vigesimalCrossRects_LRLLRRLLLR

def vigesimalCrossRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLRRL ++ vigesimalCrossRectNode_RLLRLRRR

def vigesimalCrossRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLRL ++ vigesimalCrossRectNode_RLLRLRR

def vigesimalCrossRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLL ++ vigesimalCrossRectNode_RLLRLR

def vigesimalCrossRectNode_RLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRLLRL ++ vigesimalCrossRects_LRLLRRLLRR

def vigesimalCrossRectNode_RLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRLRLL ++ vigesimalCrossRects_LRLLRRLRLR

def vigesimalCrossRectNode_RLLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRLLL ++ vigesimalCrossRectNode_RLLRRLLR

def vigesimalCrossRectNode_RLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRLRRL ++ vigesimalCrossRects_LRLLRRLRRR

def vigesimalCrossRectNode_RLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRRLLL ++ vigesimalCrossRects_LRLLRRRLLR

def vigesimalCrossRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRLRL ++ vigesimalCrossRectNode_RLLRRLRR

def vigesimalCrossRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRLL ++ vigesimalCrossRectNode_RLLRRLR

def vigesimalCrossRectNode_RLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRRLRL ++ vigesimalCrossRects_LRLLRRRLRR

def vigesimalCrossRectNode_RLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRRRLL ++ vigesimalCrossRects_LRLLRRRRLR

def vigesimalCrossRectNode_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRRLL ++ vigesimalCrossRectNode_RLLRRRLR

def vigesimalCrossRectNode_RLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRRRRL ++ vigesimalCrossRects_LRLLRRRRRR

def vigesimalCrossRectNode_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLLLLL ++ vigesimalCrossRects_LRLRLLLLLR

def vigesimalCrossRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRRRL ++ vigesimalCrossRectNode_RLLRRRRR

def vigesimalCrossRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRRL ++ vigesimalCrossRectNode_RLLRRRR

def vigesimalCrossRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRL ++ vigesimalCrossRectNode_RLLRRR

def vigesimalCrossRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRL ++ vigesimalCrossRectNode_RLLRR

def vigesimalCrossRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLL ++ vigesimalCrossRectNode_RLLR

def vigesimalCrossRectNode_RLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLLLRL ++ vigesimalCrossRects_LRLRLLLLRR

def vigesimalCrossRectNode_RLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLLRLL ++ vigesimalCrossRects_LRLRLLLRLR

def vigesimalCrossRectNode_RLRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLLLL ++ vigesimalCrossRectNode_RLRLLLLR

def vigesimalCrossRectNode_RLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLLRRL ++ vigesimalCrossRects_LRLRLLLRRR

def vigesimalCrossRectNode_RLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLRLLL ++ vigesimalCrossRects_LRLRLLRLLR

def vigesimalCrossRectNode_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLLRL ++ vigesimalCrossRectNode_RLRLLLRR

def vigesimalCrossRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLLL ++ vigesimalCrossRectNode_RLRLLLR

def vigesimalCrossRectNode_RLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLRLRL ++ vigesimalCrossRects_LRLRLLRLRR

def vigesimalCrossRectNode_RLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLRRLL ++ vigesimalCrossRects_LRLRLLRRLR

def vigesimalCrossRectNode_RLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLRLL ++ vigesimalCrossRectNode_RLRLLRLR

def vigesimalCrossRectNode_RLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLRRRL ++ vigesimalCrossRects_LRLRLLRRRR

def vigesimalCrossRectNode_RLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRLLLL ++ vigesimalCrossRects_LRLRLRLLLR

def vigesimalCrossRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLRRL ++ vigesimalCrossRectNode_RLRLLRRR

def vigesimalCrossRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLRL ++ vigesimalCrossRectNode_RLRLLRR

def vigesimalCrossRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLL ++ vigesimalCrossRectNode_RLRLLR

def vigesimalCrossRectNode_RLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRLLRL ++ vigesimalCrossRects_LRLRLRLLRR

def vigesimalCrossRectNode_RLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRLRLL ++ vigesimalCrossRects_LRLRLRLRLR

def vigesimalCrossRectNode_RLRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRLLL ++ vigesimalCrossRectNode_RLRLRLLR

def vigesimalCrossRectNode_RLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRLRRL ++ vigesimalCrossRects_LRLRLRLRRR

def vigesimalCrossRectNode_RLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRRLLL ++ vigesimalCrossRects_LRLRLRRLLR

def vigesimalCrossRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRLRL ++ vigesimalCrossRectNode_RLRLRLRR

def vigesimalCrossRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRLL ++ vigesimalCrossRectNode_RLRLRLR

def vigesimalCrossRectNode_RLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRRLRL ++ vigesimalCrossRects_LRLRLRRLRR

def vigesimalCrossRectNode_RLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRRRLL ++ vigesimalCrossRects_LRLRLRRRLR

def vigesimalCrossRectNode_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRRLL ++ vigesimalCrossRectNode_RLRLRRLR

def vigesimalCrossRectNode_RLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRRRRL ++ vigesimalCrossRects_LRLRLRRRRR

def vigesimalCrossRectNode_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLLLLL ++ vigesimalCrossRects_LRLRRLLLLR

def vigesimalCrossRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRRRL ++ vigesimalCrossRectNode_RLRLRRRR

def vigesimalCrossRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRRL ++ vigesimalCrossRectNode_RLRLRRR

def vigesimalCrossRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRL ++ vigesimalCrossRectNode_RLRLRR

def vigesimalCrossRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLL ++ vigesimalCrossRectNode_RLRLR

def vigesimalCrossRectNode_RLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLLLRL ++ vigesimalCrossRects_LRLRRLLLRR

def vigesimalCrossRectNode_RLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLLRLL ++ vigesimalCrossRects_LRLRRLLRLR

def vigesimalCrossRectNode_RLRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLLLL ++ vigesimalCrossRectNode_RLRRLLLR

def vigesimalCrossRectNode_RLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLLRRL ++ vigesimalCrossRects_LRLRRLLRRR

def vigesimalCrossRectNode_RLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLRLLL ++ vigesimalCrossRects_LRLRRLRLLR

def vigesimalCrossRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLLRL ++ vigesimalCrossRectNode_RLRRLLRR

def vigesimalCrossRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLLL ++ vigesimalCrossRectNode_RLRRLLR

def vigesimalCrossRectNode_RLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLRLRL ++ vigesimalCrossRects_LRLRRLRLRR

def vigesimalCrossRectNode_RLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLRRLL ++ vigesimalCrossRects_LRLRRLRRLR

def vigesimalCrossRectNode_RLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLRLL ++ vigesimalCrossRectNode_RLRRLRLR

def vigesimalCrossRectNode_RLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLRRRL ++ vigesimalCrossRects_LRLRRLRRRR

def vigesimalCrossRectNode_RLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRLLLL ++ vigesimalCrossRects_LRLRRRLLLR

def vigesimalCrossRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLRRL ++ vigesimalCrossRectNode_RLRRLRRR

def vigesimalCrossRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLRL ++ vigesimalCrossRectNode_RLRRLRR

def vigesimalCrossRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLL ++ vigesimalCrossRectNode_RLRRLR

def vigesimalCrossRectNode_RLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRLLRL ++ vigesimalCrossRects_LRLRRRLLRR

def vigesimalCrossRectNode_RLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRLRLL ++ vigesimalCrossRects_LRLRRRLRLR

def vigesimalCrossRectNode_RLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRRLLL ++ vigesimalCrossRectNode_RLRRRLLR

def vigesimalCrossRectNode_RLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRLRRL ++ vigesimalCrossRects_LRLRRRLRRR

def vigesimalCrossRectNode_RLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRRLLL ++ vigesimalCrossRects_LRLRRRRLLR

def vigesimalCrossRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRRLRL ++ vigesimalCrossRectNode_RLRRRLRR

def vigesimalCrossRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRRLL ++ vigesimalCrossRectNode_RLRRRLR

def vigesimalCrossRectNode_RLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRRLRL ++ vigesimalCrossRects_LRLRRRRLRR

def vigesimalCrossRectNode_RLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRRRLL ++ vigesimalCrossRects_LRLRRRRRLR

def vigesimalCrossRectNode_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRRRLL ++ vigesimalCrossRectNode_RLRRRRLR

def vigesimalCrossRectNode_RLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRRRRL ++ vigesimalCrossRects_LRLRRRRRRR

def vigesimalCrossRectNode_RLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLLLLR ++ vigesimalCrossRects_LRRLLLLLRL

def vigesimalCrossRectNode_RLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLLLLL ++ vigesimalCrossRectNode_RLRRRRRRR

def vigesimalCrossRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRRRRL ++ vigesimalCrossRectNode_RLRRRRRR

def vigesimalCrossRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRRRL ++ vigesimalCrossRectNode_RLRRRRR

def vigesimalCrossRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRRL ++ vigesimalCrossRectNode_RLRRRR

def vigesimalCrossRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRL ++ vigesimalCrossRectNode_RLRRR

def vigesimalCrossRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRL ++ vigesimalCrossRectNode_RLRR

def vigesimalCrossRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLL ++ vigesimalCrossRectNode_RLR

def vigesimalCrossRectNode_RRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLLLRR ++ vigesimalCrossRects_LRRLLLLRLL

def vigesimalCrossRectNode_RRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLLRLR ++ vigesimalCrossRects_LRRLLLLRRL

def vigesimalCrossRectNode_RRLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLLLL ++ vigesimalCrossRectNode_RRLLLLLR

def vigesimalCrossRectNode_RRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLLRRR ++ vigesimalCrossRects_LRRLLLRLLL

def vigesimalCrossRectNode_RRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLRLLR ++ vigesimalCrossRects_LRRLLLRLRL

def vigesimalCrossRectNode_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLLRL ++ vigesimalCrossRectNode_RRLLLLRR

def vigesimalCrossRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLLL ++ vigesimalCrossRectNode_RRLLLLR

def vigesimalCrossRectNode_RRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLRLRR ++ vigesimalCrossRects_LRRLLLRRLL

def vigesimalCrossRectNode_RRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLRRLR ++ vigesimalCrossRects_LRRLLLRRRL

def vigesimalCrossRectNode_RRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLRLL ++ vigesimalCrossRectNode_RRLLLRLR

def vigesimalCrossRectNode_RRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLRRRR ++ vigesimalCrossRects_LRRLLRLLLL

def vigesimalCrossRectNode_RRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRLLLR ++ vigesimalCrossRects_LRRLLRLLRL

def vigesimalCrossRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLRRL ++ vigesimalCrossRectNode_RRLLLRRR

def vigesimalCrossRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLRL ++ vigesimalCrossRectNode_RRLLLRR

def vigesimalCrossRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLL ++ vigesimalCrossRectNode_RRLLLR

def vigesimalCrossRectNode_RRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRLLRR ++ vigesimalCrossRects_LRRLLRLRLL

def vigesimalCrossRectNode_RRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRLRLR ++ vigesimalCrossRects_LRRLLRLRRL

def vigesimalCrossRectNode_RRLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRLLL ++ vigesimalCrossRectNode_RRLLRLLR

def vigesimalCrossRectNode_RRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRLRRR ++ vigesimalCrossRects_LRRLLRRLLL

def vigesimalCrossRectNode_RRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRRLLR ++ vigesimalCrossRects_LRRLLRRLRL

def vigesimalCrossRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRLRL ++ vigesimalCrossRectNode_RRLLRLRR

def vigesimalCrossRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRLL ++ vigesimalCrossRectNode_RRLLRLR

def vigesimalCrossRectNode_RRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRRLRR ++ vigesimalCrossRects_LRRLLRRRLL

def vigesimalCrossRectNode_RRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRRRLR ++ vigesimalCrossRects_LRRLLRRRRL

def vigesimalCrossRectNode_RRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRRLL ++ vigesimalCrossRectNode_RRLLRRLR

def vigesimalCrossRectNode_RRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRRRRR ++ vigesimalCrossRects_LRRLRLLLLL

def vigesimalCrossRectNode_RRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLLLLR ++ vigesimalCrossRects_LRRLRLLLRL

def vigesimalCrossRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRRRL ++ vigesimalCrossRectNode_RRLLRRRR

def vigesimalCrossRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRRL ++ vigesimalCrossRectNode_RRLLRRR

def vigesimalCrossRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRL ++ vigesimalCrossRectNode_RRLLRR

def vigesimalCrossRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLL ++ vigesimalCrossRectNode_RRLLR

def vigesimalCrossRectNode_RRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLLLRR ++ vigesimalCrossRects_LRRLRLLRLL

def vigesimalCrossRectNode_RRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLLRLR ++ vigesimalCrossRects_LRRLRLLRRL

def vigesimalCrossRectNode_RRLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLLLL ++ vigesimalCrossRectNode_RRLRLLLR

def vigesimalCrossRectNode_RRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLLRRR ++ vigesimalCrossRects_LRRLRLRLLL

def vigesimalCrossRectNode_RRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLRLLR ++ vigesimalCrossRects_LRRLRLRLRL

def vigesimalCrossRectNode_RRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLLRL ++ vigesimalCrossRectNode_RRLRLLRR

def vigesimalCrossRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLLL ++ vigesimalCrossRectNode_RRLRLLR

def vigesimalCrossRectNode_RRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLRLRR ++ vigesimalCrossRects_LRRLRLRRLL

def vigesimalCrossRectNode_RRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLRRLR ++ vigesimalCrossRects_LRRLRLRRRL

def vigesimalCrossRectNode_RRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLRLL ++ vigesimalCrossRectNode_RRLRLRLR

def vigesimalCrossRectNode_RRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLRRRR ++ vigesimalCrossRects_LRRLRRLLLL

def vigesimalCrossRectNode_RRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRLLLR ++ vigesimalCrossRects_LRRLRRLLRL

def vigesimalCrossRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLRRL ++ vigesimalCrossRectNode_RRLRLRRR

def vigesimalCrossRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLRL ++ vigesimalCrossRectNode_RRLRLRR

def vigesimalCrossRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLL ++ vigesimalCrossRectNode_RRLRLR

def vigesimalCrossRectNode_RRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRLLRR ++ vigesimalCrossRects_LRRLRRLRLL

def vigesimalCrossRectNode_RRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRLRLR ++ vigesimalCrossRects_LRRLRRLRRL

def vigesimalCrossRectNode_RRLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRLLL ++ vigesimalCrossRectNode_RRLRRLLR

def vigesimalCrossRectNode_RRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRLRRR ++ vigesimalCrossRects_LRRLRRRLLL

def vigesimalCrossRectNode_RRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRRLLR ++ vigesimalCrossRects_LRRLRRRLRL

def vigesimalCrossRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRLRL ++ vigesimalCrossRectNode_RRLRRLRR

def vigesimalCrossRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRLL ++ vigesimalCrossRectNode_RRLRRLR

def vigesimalCrossRectNode_RRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRRLRR ++ vigesimalCrossRects_LRRLRRRRLL

def vigesimalCrossRectNode_RRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRRRLR ++ vigesimalCrossRects_LRRLRRRRRL

def vigesimalCrossRectNode_RRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRRLL ++ vigesimalCrossRectNode_RRLRRRLR

def vigesimalCrossRectNode_RRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRRRRR ++ vigesimalCrossRects_LRRRLLLLLL

def vigesimalCrossRectNode_RRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLLLLR ++ vigesimalCrossRects_LRRRLLLLRL

def vigesimalCrossRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRRRL ++ vigesimalCrossRectNode_RRLRRRRR

def vigesimalCrossRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRRL ++ vigesimalCrossRectNode_RRLRRRR

def vigesimalCrossRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRL ++ vigesimalCrossRectNode_RRLRRR

def vigesimalCrossRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRL ++ vigesimalCrossRectNode_RRLRR

def vigesimalCrossRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLL ++ vigesimalCrossRectNode_RRLR

def vigesimalCrossRectNode_RRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLLLRR ++ vigesimalCrossRects_LRRRLLLRLL

def vigesimalCrossRectNode_RRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLLRLR ++ vigesimalCrossRects_LRRRLLLRRL

def vigesimalCrossRectNode_RRRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLLLL ++ vigesimalCrossRectNode_RRRLLLLR

def vigesimalCrossRectNode_RRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLLRRR ++ vigesimalCrossRects_LRRRLLRLLL

def vigesimalCrossRectNode_RRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLRLLR ++ vigesimalCrossRects_LRRRLLRLRL

def vigesimalCrossRectNode_RRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLLRL ++ vigesimalCrossRectNode_RRRLLLRR

def vigesimalCrossRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLLL ++ vigesimalCrossRectNode_RRRLLLR

def vigesimalCrossRectNode_RRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLRLRR ++ vigesimalCrossRects_LRRRLLRRLL

def vigesimalCrossRectNode_RRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLRRLR ++ vigesimalCrossRects_LRRRLLRRRL

def vigesimalCrossRectNode_RRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLRLL ++ vigesimalCrossRectNode_RRRLLRLR

def vigesimalCrossRectNode_RRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLRRRR ++ vigesimalCrossRects_LRRRLRLLLL

def vigesimalCrossRectNode_RRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRLLLR ++ vigesimalCrossRects_LRRRLRLLRL

def vigesimalCrossRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLRRL ++ vigesimalCrossRectNode_RRRLLRRR

def vigesimalCrossRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLRL ++ vigesimalCrossRectNode_RRRLLRR

def vigesimalCrossRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLL ++ vigesimalCrossRectNode_RRRLLR

def vigesimalCrossRectNode_RRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRLLRR ++ vigesimalCrossRects_LRRRLRLRLL

def vigesimalCrossRectNode_RRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRLRLR ++ vigesimalCrossRects_LRRRLRLRRL

def vigesimalCrossRectNode_RRRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRLLL ++ vigesimalCrossRectNode_RRRLRLLR

def vigesimalCrossRectNode_RRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRLRRR ++ vigesimalCrossRects_LRRRLRRLLL

def vigesimalCrossRectNode_RRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRRLLR ++ vigesimalCrossRects_LRRRLRRLRL

def vigesimalCrossRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRLRL ++ vigesimalCrossRectNode_RRRLRLRR

def vigesimalCrossRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRLL ++ vigesimalCrossRectNode_RRRLRLR

def vigesimalCrossRectNode_RRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRRLRR ++ vigesimalCrossRects_LRRRLRRRLL

def vigesimalCrossRectNode_RRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRRRLR ++ vigesimalCrossRects_LRRRLRRRRL

def vigesimalCrossRectNode_RRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRRLL ++ vigesimalCrossRectNode_RRRLRRLR

def vigesimalCrossRectNode_RRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRRRRR ++ vigesimalCrossRects_LRRRRLLLLL

def vigesimalCrossRectNode_RRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLLLLR ++ vigesimalCrossRects_LRRRRLLLRL

def vigesimalCrossRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRRRL ++ vigesimalCrossRectNode_RRRLRRRR

def vigesimalCrossRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRRL ++ vigesimalCrossRectNode_RRRLRRR

def vigesimalCrossRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRL ++ vigesimalCrossRectNode_RRRLRR

def vigesimalCrossRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLL ++ vigesimalCrossRectNode_RRRLR

def vigesimalCrossRectNode_RRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLLLRR ++ vigesimalCrossRects_LRRRRLLRLL

def vigesimalCrossRectNode_RRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLLRLR ++ vigesimalCrossRects_LRRRRLLRRL

def vigesimalCrossRectNode_RRRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLLLL ++ vigesimalCrossRectNode_RRRRLLLR

def vigesimalCrossRectNode_RRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLLRRR ++ vigesimalCrossRects_LRRRRLRLLL

def vigesimalCrossRectNode_RRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLRLLR ++ vigesimalCrossRects_LRRRRLRLRL

def vigesimalCrossRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLLRL ++ vigesimalCrossRectNode_RRRRLLRR

def vigesimalCrossRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLLL ++ vigesimalCrossRectNode_RRRRLLR

def vigesimalCrossRectNode_RRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLRLRR ++ vigesimalCrossRects_LRRRRLRRLL

def vigesimalCrossRectNode_RRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLRRLR ++ vigesimalCrossRects_LRRRRLRRRL

def vigesimalCrossRectNode_RRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLRLL ++ vigesimalCrossRectNode_RRRRLRLR

def vigesimalCrossRectNode_RRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLRRRR ++ vigesimalCrossRects_LRRRRRLLLL

def vigesimalCrossRectNode_RRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRLLLR ++ vigesimalCrossRects_LRRRRRLLRL

def vigesimalCrossRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLRRL ++ vigesimalCrossRectNode_RRRRLRRR

def vigesimalCrossRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLRL ++ vigesimalCrossRectNode_RRRRLRR

def vigesimalCrossRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLL ++ vigesimalCrossRectNode_RRRRLR

def vigesimalCrossRectNode_RRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRLLRR ++ vigesimalCrossRects_LRRRRRLRLL

def vigesimalCrossRectNode_RRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRLRLR ++ vigesimalCrossRects_LRRRRRLRRL

def vigesimalCrossRectNode_RRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRRLLL ++ vigesimalCrossRectNode_RRRRRLLR

def vigesimalCrossRectNode_RRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRLRRR ++ vigesimalCrossRects_LRRRRRRLLL

def vigesimalCrossRectNode_RRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRRLLR ++ vigesimalCrossRects_LRRRRRRLRL

def vigesimalCrossRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRRLRL ++ vigesimalCrossRectNode_RRRRRLRR

def vigesimalCrossRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRRLL ++ vigesimalCrossRectNode_RRRRRLR

def vigesimalCrossRectNode_RRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRRLRR ++ vigesimalCrossRects_LRRRRRRRLL

def vigesimalCrossRectNode_RRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRRRLR ++ vigesimalCrossRects_LRRRRRRRRL

def vigesimalCrossRectNode_RRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRRRLL ++ vigesimalCrossRectNode_RRRRRRLR

def vigesimalCrossRectNode_RRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRRRRR ++ vigesimalCrossRects_RLLLLLLLLL

def vigesimalCrossRectNode_RRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLLLLLRL ++ vigesimalCrossRects_RLLLLLLLRR

def vigesimalCrossRectNode_RRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLLLLLLR ++ vigesimalCrossRectNode_RRRRRRRRR

def vigesimalCrossRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRRRRL ++ vigesimalCrossRectNode_RRRRRRRR

def vigesimalCrossRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRRRL ++ vigesimalCrossRectNode_RRRRRRR

def vigesimalCrossRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRRL ++ vigesimalCrossRectNode_RRRRRR

def vigesimalCrossRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRL ++ vigesimalCrossRectNode_RRRRR

def vigesimalCrossRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRL ++ vigesimalCrossRectNode_RRRR

def vigesimalCrossRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRL ++ vigesimalCrossRectNode_RRR

def vigesimalCrossRectNode_R : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RL ++ vigesimalCrossRectNode_RR

def vigesimalCrossAllTileRects : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_L ++ vigesimalCrossRectNode_R

theorem vigesimalCross_sz_cov_ok :
    checkRangeCovers 5636 0 vigesimalCrossSizeChunks = true := by
  decide +kernel

theorem vigesimalCross_sz_batch_ok :
    checkProductSizesBatch 1295 1309 5636 decicPrimarySizes decicSecondarySizes
      vigesimalCrossSizes vigesimalCrossRowsPacked vigesimalCrossSizeChunks = true := by
  decide +kernel

theorem vigesimalCross_symm_cov_ok :
    checkSymmBlocksCover 5636 vigesimalCrossAllSymmBlocks = true := by
  decide +kernel

theorem vigesimalCross_cov_ok :
    checkTileListCovers 5636 vigesimalCrossAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
