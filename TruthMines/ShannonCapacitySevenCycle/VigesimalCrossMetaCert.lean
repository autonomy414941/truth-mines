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

def vigesimalCrossRects_LLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 0, 64)]

def vigesimalCrossRects_LLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 64, 32)]

def vigesimalCrossRects_LLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 96, 32)]

def vigesimalCrossRects_LLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 128, 64)]

def vigesimalCrossRects_LLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 256, 192, 64), (0, 320, 256, 64)]

def vigesimalCrossRects_LLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 320, 64), (0, 448, 384, 64)]

def vigesimalCrossRects_LLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 448, 64), (0, 576, 512, 64)]

def vigesimalCrossRects_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 640, 576, 64), (0, 672, 640, 32)]

def vigesimalCrossRects_LLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 672, 32)]

def vigesimalCrossRects_LLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 736, 704, 32)]

def vigesimalCrossRects_LLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 736, 32)]

def vigesimalCrossRects_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 803, 768, 64)]

def vigesimalCrossRects_LLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(803, 29, 768, 64), (0, 864, 832, 32)]

def vigesimalCrossRects_LLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 864, 32)]

def vigesimalCrossRects_LLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 928, 896, 32)]

def vigesimalCrossRects_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 928, 32)]

def vigesimalCrossRects_LLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 856, 960, 64)]

def vigesimalCrossRects_LLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(856, 168, 960, 64)]

def vigesimalCrossRects_LLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1024, 32)]

def vigesimalCrossRects_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1056, 32)]

def vigesimalCrossRects_LLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 775, 1088, 64)]

def vigesimalCrossRects_LLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(775, 321, 1088, 64)]

def vigesimalCrossRects_LLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1096, 56, 1088, 64)]

def vigesimalCrossRects_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1211, 1152, 64)]

def vigesimalCrossRects_LLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1211, 5, 1152, 64), (0, 1232, 1216, 16)]

def vigesimalCrossRects_LLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1248, 1232, 16)]

def vigesimalCrossRects_LLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1264, 1248, 16)]

def vigesimalCrossRects_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1280, 1264, 16)]

def vigesimalCrossRects_LLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1312, 1280, 32)]

def vigesimalCrossRects_LLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1328, 1312, 16)]

def vigesimalCrossRects_LLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1344, 1328, 16)]

def vigesimalCrossRects_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1376, 1344, 32)]

def vigesimalCrossRects_LLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1392, 1376, 16)]

def vigesimalCrossRects_LLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1408, 1392, 16)]

def vigesimalCrossRects_LLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 978, 1408, 64)]

def vigesimalCrossRects_LLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(978, 494, 1408, 64)]

def vigesimalCrossRects_LLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1016, 1472, 64)]

def vigesimalCrossRects_LLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1016, 348, 1472, 64)]

def vigesimalCrossRects_LLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1364, 172, 1472, 64)]

def vigesimalCrossRects_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1111, 1536, 64)]

def vigesimalCrossRects_LLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1111, 489, 1536, 64)]

def vigesimalCrossRects_LLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1337, 1600, 32)]

def vigesimalCrossRects_LLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1337, 295, 1600, 32)]

def vigesimalCrossRects_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1648, 1632, 16)]

def vigesimalCrossRects_LLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1664, 1648, 16)]

def vigesimalCrossRects_LLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1696, 1664, 32)]

def vigesimalCrossRects_LLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1728, 1696, 32)]

def vigesimalCrossRects_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1760, 1728, 32)]

def vigesimalCrossRects_LLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1792, 1760, 32)]

def vigesimalCrossRects_LLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1824, 1792, 32)]

def vigesimalCrossRects_LLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1856, 1824, 32)]

def vigesimalCrossRects_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1872, 1856, 16)]

def vigesimalCrossRects_LLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1888, 1872, 16)]

def vigesimalCrossRects_LLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1920, 1888, 32)]

def vigesimalCrossRects_LLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1832, 1920, 32)]

def vigesimalCrossRects_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1832, 120, 1920, 32)]

def vigesimalCrossRects_LLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1984, 1952, 32)]

def vigesimalCrossRects_LLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1992, 1984, 8)]

def vigesimalCrossRects_LLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2000, 1992, 8), (0, 2008, 2000, 8)]

def vigesimalCrossRects_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2016, 2008, 8)]

def vigesimalCrossRects_LLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2024, 2016, 8)]

def vigesimalCrossRects_LLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2032, 2024, 8)]

def vigesimalCrossRects_LLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2048, 2032, 16)]

def vigesimalCrossRects_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2064, 2048, 16)]

def vigesimalCrossRects_LRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2080, 2064, 16)]

def vigesimalCrossRects_LRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1312, 2080, 32)]

def vigesimalCrossRects_LRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1312, 800, 2080, 32)]

def vigesimalCrossRects_LRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1155, 2112, 64)]

def vigesimalCrossRects_LRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1155, 593, 2112, 64)]

def vigesimalCrossRects_LRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1748, 428, 2112, 64)]

def vigesimalCrossRects_LRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 924, 2176, 64)]

def vigesimalCrossRects_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(924, 398, 2176, 64)]

def vigesimalCrossRects_LRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1322, 445, 2176, 64)]

def vigesimalCrossRects_LRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1767, 473, 2176, 64)]

def vigesimalCrossRects_LRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2248, 2240, 8)]

def vigesimalCrossRects_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2256, 2248, 8)]

def vigesimalCrossRects_LRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2272, 2256, 16)]

def vigesimalCrossRects_LRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1292, 2272, 32)]

def vigesimalCrossRects_LRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1292, 957, 2272, 32)]

def vigesimalCrossRects_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(2249, 55, 2272, 32)]

def vigesimalCrossRects_LRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1334, 2304, 32)]

def vigesimalCrossRects_LRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1334, 1002, 2304, 32)]

def vigesimalCrossRects_LRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2352, 2336, 16)]

def vigesimalCrossRects_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2360, 2352, 8)]

def vigesimalCrossRects_LRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2368, 2360, 8)]

def vigesimalCrossRects_LRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2319, 2368, 32)]

def vigesimalCrossRects_LRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(2319, 81, 2368, 32), (0, 2416, 2400, 16)]

def vigesimalCrossRects_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2432, 2416, 16)]

def vigesimalCrossRects_LRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 876, 2432, 64)]

def vigesimalCrossRects_LRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(876, 416, 2432, 64)]

def vigesimalCrossRects_LRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1292, 332, 2432, 64)]

def vigesimalCrossRects_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1624, 481, 2432, 64)]

def vigesimalCrossRects_LRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(2105, 391, 2432, 64)]

def vigesimalCrossRects_LRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1054, 2496, 64)]

def vigesimalCrossRects_LRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1054, 429, 2496, 64)]

def vigesimalCrossRects_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1483, 622, 2496, 64)]

def vigesimalCrossRects_LRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(2105, 455, 2496, 64)]

def vigesimalCrossRects_LRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2499, 2560, 16)]

def vigesimalCrossRects_LRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(2499, 77, 2560, 16)]

def vigesimalCrossRects_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2085, 2576, 16)]

def vigesimalCrossRects_LRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(2085, 507, 2576, 16)]

def vigesimalCrossRects_LRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2608, 2592, 16)]

def vigesimalCrossRects_LRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2616, 2608, 8)]

def vigesimalCrossRects_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2624, 2616, 8)]

def vigesimalCrossRects_LRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1301, 2624, 32)]

def vigesimalCrossRects_LRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1301, 890, 2624, 32)]

def vigesimalCrossRects_LRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(2191, 465, 2624, 32)]

def vigesimalCrossRects_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1771, 2656, 32)]

def vigesimalCrossRects_LRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1771, 917, 2656, 32)]

def vigesimalCrossRects_LRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1318, 2688, 64)]

def vigesimalCrossRects_LRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1318, 1127, 2688, 64)]

def vigesimalCrossRects_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(2445, 307, 2688, 64)]

def vigesimalCrossRects_LRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1295, 2752, 64)]

def vigesimalCrossRects_LRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1295, 1046, 2752, 64)]

def vigesimalCrossRects_LRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(2341, 475, 2752, 64)]

def vigesimalCrossRects_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2832, 2816, 16), (0, 2848, 2832, 16)]

def vigesimalCrossRects_LRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2880, 2848, 32), (0, 2912, 2880, 32)]

def vigesimalCrossRects_LRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2944, 2912, 32)]

def vigesimalCrossRects_LRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3008, 2944, 64), (0, 3072, 3008, 64)]

def vigesimalCrossRects_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3136, 3072, 64), (0, 3200, 3136, 64), (0, 3264, 3200, 64)]

def vigesimalCrossRects_LRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3328, 3264, 64)]

def vigesimalCrossRects_LRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3392, 3328, 64)]

def vigesimalCrossRects_LRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3456, 3392, 64)]

def vigesimalCrossRects_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3520, 3456, 64)]

def vigesimalCrossRects_LRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3584, 3520, 64)]

def vigesimalCrossRects_LRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3626, 3584, 64)]

def vigesimalCrossRects_LRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(3626, 22, 3584, 64)]

def vigesimalCrossRects_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3551, 3648, 64)]

def vigesimalCrossRects_RLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(3551, 152, 3648, 64)]

def vigesimalCrossRects_RLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(3703, 9, 3648, 64)]

def vigesimalCrossRects_RLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3744, 3712, 32)]

def vigesimalCrossRects_RLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3776, 3744, 32)]

def vigesimalCrossRects_RLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3808, 3776, 32)]

def vigesimalCrossRects_RLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3840, 3808, 32)]

def vigesimalCrossRects_RLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3856, 3840, 16)]

def vigesimalCrossRects_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3872, 3856, 16)]

def vigesimalCrossRects_RLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3904, 3872, 32)]

def vigesimalCrossRects_RLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3936, 3904, 32)]

def vigesimalCrossRects_RLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3968, 3936, 32)]

def vigesimalCrossRects_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3984, 3968, 16)]

def vigesimalCrossRects_RLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4000, 3984, 16)]

def vigesimalCrossRects_RLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4016, 4000, 16)]

def vigesimalCrossRects_RLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4032, 4016, 16)]

def vigesimalCrossRects_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4064, 4032, 32)]

def vigesimalCrossRects_RLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4080, 4064, 16)]

def vigesimalCrossRects_RLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4096, 4080, 16)]

def vigesimalCrossRects_RLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3973, 4096, 32)]

def vigesimalCrossRects_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(3973, 155, 4096, 32)]

def vigesimalCrossRects_RLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3769, 4128, 32)]

def vigesimalCrossRects_RLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(3769, 391, 4128, 32)]

def vigesimalCrossRects_RLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4192, 4160, 32)]

def vigesimalCrossRects_RLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4208, 4192, 16)]

def vigesimalCrossRects_RLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4224, 4208, 16)]

def vigesimalCrossRects_RLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4256, 4224, 32)]

def vigesimalCrossRects_RLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4288, 4256, 32)]

def vigesimalCrossRects_RLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4320, 4288, 32)]

def vigesimalCrossRects_RLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4336, 4320, 16)]

def vigesimalCrossRects_RLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4352, 4336, 16)]

def vigesimalCrossRects_RLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3682, 4352, 64)]

def vigesimalCrossRects_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(3682, 407, 4352, 64)]

def vigesimalCrossRects_RLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(4089, 327, 4352, 64)]

def vigesimalCrossRects_RLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4448, 4416, 32)]

def vigesimalCrossRects_RLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4464, 4448, 16)]

def vigesimalCrossRects_RLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4480, 4464, 16)]

def vigesimalCrossRects_RLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4496, 4480, 16)]

def vigesimalCrossRects_RLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4512, 4496, 16)]

def vigesimalCrossRects_RLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4172, 4512, 32)]

def vigesimalCrossRects_RLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(4172, 372, 4512, 32)]

def vigesimalCrossRects_RLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3690, 4544, 64)]

def vigesimalCrossRects_RLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(3690, 588, 4544, 64)]

def vigesimalCrossRects_RLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(4278, 330, 4544, 64)]

def vigesimalCrossRects_RLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3785, 4608, 64)]

def vigesimalCrossRects_RLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(3785, 675, 4608, 64)]

def vigesimalCrossRects_RLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(4460, 212, 4608, 64)]

def vigesimalCrossRects_RLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3791, 4672, 64)]

def vigesimalCrossRects_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(3791, 885, 4672, 64)]

def vigesimalCrossRects_RLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(4676, 60, 4672, 64), (0, 4768, 4736, 32)]

def vigesimalCrossRects_RLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4764, 4768, 32)]

def vigesimalCrossRects_RLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(4764, 36, 4768, 32)]

def vigesimalCrossRects_RLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4832, 4800, 32)]

def vigesimalCrossRects_RLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4848, 4832, 16)]

def vigesimalCrossRects_RLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4864, 4848, 16)]

def vigesimalCrossRects_RLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3790, 4864, 64)]

def vigesimalCrossRects_RLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(3790, 713, 4864, 64)]

def vigesimalCrossRects_RLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(4503, 425, 4864, 64)]

def vigesimalCrossRects_RLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3791, 4928, 64)]

def vigesimalCrossRects_RLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(3791, 816, 4928, 64)]

def vigesimalCrossRects_RLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(4607, 385, 4928, 64)]

def vigesimalCrossRects_RLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5008, 4992, 16)]

def vigesimalCrossRects_RLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5024, 5008, 16)]

def vigesimalCrossRects_RLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5040, 5024, 16)]

def vigesimalCrossRects_RLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5056, 5040, 16)]

def vigesimalCrossRects_RRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4995, 5056, 32)]

def vigesimalCrossRects_RRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(4995, 93, 5056, 32)]

def vigesimalCrossRects_RRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5104, 5088, 16)]

def vigesimalCrossRects_RRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5108, 5104, 4), (0, 5112, 5108, 4)]

def vigesimalCrossRects_RRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5120, 5112, 8)]

def vigesimalCrossRects_RRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5136, 5120, 16)]

def vigesimalCrossRects_RRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5152, 5136, 16)]

def vigesimalCrossRects_RRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4502, 5152, 32)]

def vigesimalCrossRects_RRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(4502, 682, 5152, 32)]

def vigesimalCrossRects_RRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5200, 5184, 16)]

def vigesimalCrossRects_RRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5208, 5200, 8)]

def vigesimalCrossRects_RRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5216, 5208, 8)]

def vigesimalCrossRects_RRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5081, 5216, 32)]

def vigesimalCrossRects_RRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(5081, 167, 5216, 32)]

def vigesimalCrossRects_RRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4737, 5248, 64)]

def vigesimalCrossRects_RRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(4737, 575, 5248, 64)]

def vigesimalCrossRects_RRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4986, 5312, 16)]

def vigesimalCrossRects_RRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(4986, 342, 5312, 16), (0, 5336, 5328, 8)]

def vigesimalCrossRects_RRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5344, 5336, 8)]

def vigesimalCrossRects_RRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5343, 5344, 32)]

def vigesimalCrossRects_RRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(5343, 33, 5344, 32)]

def vigesimalCrossRects_RRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 4430, 5376, 64)]

def vigesimalCrossRects_RRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(4430, 1001, 5376, 64)]

def vigesimalCrossRects_RRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(5431, 9, 5376, 64)]

def vigesimalCrossRects_RRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 4962, 5440, 32)]

def vigesimalCrossRects_RRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(4962, 510, 5440, 32)]

def vigesimalCrossRects_RRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5488, 5472, 16)]

def vigesimalCrossRects_RRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5504, 5488, 16)]

def vigesimalCrossRects_RRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3969, 5504, 64)]

def vigesimalCrossRects_RRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(3969, 993, 5504, 64)]

def vigesimalCrossRects_RRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(4962, 606, 5504, 64)]

def vigesimalCrossRects_RRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5048, 5568, 32)]

def vigesimalCrossRects_RRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(5048, 552, 5568, 32), (0, 5608, 5600, 8)]

def vigesimalCrossRects_RRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5616, 5608, 8)]

def vigesimalCrossRects_RRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 5632, 5616, 16)]

def vigesimalCrossRects_RRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 5636, 5632, 4)]

def vigesimalCrossRectNode_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLLR ++ vigesimalCrossRects_LLLLLLRL

def vigesimalCrossRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLLL ++ vigesimalCrossRectNode_LLLLLLR

def vigesimalCrossRectNode_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLLRR ++ vigesimalCrossRects_LLLLLRLL

def vigesimalCrossRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRLR ++ vigesimalCrossRects_LLLLLRRL

def vigesimalCrossRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLRL ++ vigesimalCrossRectNode_LLLLLRR

def vigesimalCrossRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLLL ++ vigesimalCrossRectNode_LLLLLR

def vigesimalCrossRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLLL ++ vigesimalCrossRects_LLLLRLLR

def vigesimalCrossRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLLRRR ++ vigesimalCrossRectNode_LLLLRLR

def vigesimalCrossRectNode_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRLRL ++ vigesimalCrossRects_LLLLRLRR

def vigesimalCrossRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRLL ++ vigesimalCrossRects_LLLLRRLR

def vigesimalCrossRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRRL ++ vigesimalCrossRectNode_LLLLRRR

def vigesimalCrossRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLRL ++ vigesimalCrossRectNode_LLLLRR

def vigesimalCrossRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLLL ++ vigesimalCrossRectNode_LLLLR

def vigesimalCrossRectNode_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRRR ++ vigesimalCrossRects_LLLRLLLL

def vigesimalCrossRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLLRRRL ++ vigesimalCrossRectNode_LLLRLLR

def vigesimalCrossRectNode_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLLR ++ vigesimalCrossRects_LLLRLLRL

def vigesimalCrossRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLLRR ++ vigesimalCrossRects_LLLRLRLL

def vigesimalCrossRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLRL ++ vigesimalCrossRectNode_LLLRLRR

def vigesimalCrossRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRLL ++ vigesimalCrossRectNode_LLLRLR

def vigesimalCrossRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRRL ++ vigesimalCrossRects_LLLRLRRR

def vigesimalCrossRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRLRLR ++ vigesimalCrossRectNode_LLLRRLR

def vigesimalCrossRectNode_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLLL ++ vigesimalCrossRects_LLLRRLLR

def vigesimalCrossRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRLRL ++ vigesimalCrossRects_LLLRRLRR

def vigesimalCrossRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRRL ++ vigesimalCrossRectNode_LLLRRRR

def vigesimalCrossRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRRL ++ vigesimalCrossRectNode_LLLRRR

def vigesimalCrossRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLRL ++ vigesimalCrossRectNode_LLLRR

def vigesimalCrossRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLLL ++ vigesimalCrossRectNode_LLLR

def vigesimalCrossRectNode_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRLR ++ vigesimalCrossRects_LLLRRRRL

def vigesimalCrossRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRLL ++ vigesimalCrossRectNode_LLRLLLR

def vigesimalCrossRectNode_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLLRRRRR ++ vigesimalCrossRects_LLRLLLLL

def vigesimalCrossRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLLR ++ vigesimalCrossRects_LLRLLLRL

def vigesimalCrossRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLRL ++ vigesimalCrossRectNode_LLRLLRR

def vigesimalCrossRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLLL ++ vigesimalCrossRectNode_LLRLLR

def vigesimalCrossRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRLL ++ vigesimalCrossRects_LLRLLRLR

def vigesimalCrossRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLLRR ++ vigesimalCrossRectNode_LLRLRLR

def vigesimalCrossRectNode_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLLRRL ++ vigesimalCrossRects_LLRLLRRR

def vigesimalCrossRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLLL ++ vigesimalCrossRects_LLRLRLLR

def vigesimalCrossRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRRL ++ vigesimalCrossRectNode_LLRLRRR

def vigesimalCrossRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLRL ++ vigesimalCrossRectNode_LLRLRR

def vigesimalCrossRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRLL ++ vigesimalCrossRectNode_LLRLR

def vigesimalCrossRectNode_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLRR ++ vigesimalCrossRects_LLRLRRLL

def vigesimalCrossRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRLRL ++ vigesimalCrossRectNode_LLRRLLR

def vigesimalCrossRectNode_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRLR ++ vigesimalCrossRects_LLRLRRRL

def vigesimalCrossRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRLRRRR ++ vigesimalCrossRects_LLRRLLLL

def vigesimalCrossRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLRL ++ vigesimalCrossRectNode_LLRRLRR

def vigesimalCrossRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRLL ++ vigesimalCrossRectNode_LLRRLR

def vigesimalCrossRectNode_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLLR ++ vigesimalCrossRects_LLRRLLRL

def vigesimalCrossRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLLRR ++ vigesimalCrossRects_LLRRLRLL

def vigesimalCrossRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LLRRRLL ++ vigesimalCrossRectNode_LLRRRLR

def vigesimalCrossRectNode_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRLR ++ vigesimalCrossRects_LLRRLRRL

def vigesimalCrossRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRLRRR ++ vigesimalCrossRects_LLRRRLLL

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

def vigesimalCrossRectNode_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLRL ++ vigesimalCrossRects_LLRRRLRR

def vigesimalCrossRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRLLR ++ vigesimalCrossRectNode_LRLLLLR

def vigesimalCrossRectNode_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRLL ++ vigesimalCrossRects_LLRRRRLR

def vigesimalCrossRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LLRRRRRL ++ vigesimalCrossRects_LLRRRRRR

def vigesimalCrossRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLRL ++ vigesimalCrossRectNode_LRLLLRR

def vigesimalCrossRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLLL ++ vigesimalCrossRectNode_LRLLLR

def vigesimalCrossRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLLR ++ vigesimalCrossRects_LRLLLLRL

def vigesimalCrossRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLLL ++ vigesimalCrossRectNode_LRLLRLR

def vigesimalCrossRectNode_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLLRR ++ vigesimalCrossRects_LRLLLRLL

def vigesimalCrossRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRLR ++ vigesimalCrossRects_LRLLLRRL

def vigesimalCrossRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRRL ++ vigesimalCrossRectNode_LRLLRRR

def vigesimalCrossRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLRL ++ vigesimalCrossRectNode_LRLLRR

def vigesimalCrossRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLLL ++ vigesimalCrossRectNode_LRLLR

def vigesimalCrossRectNode_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLLL ++ vigesimalCrossRects_LRLLRLLR

def vigesimalCrossRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLLRRR ++ vigesimalCrossRectNode_LRLRLLR

def vigesimalCrossRectNode_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRLRL ++ vigesimalCrossRects_LRLLRLRR

def vigesimalCrossRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRLL ++ vigesimalCrossRects_LRLLRRLR

def vigesimalCrossRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLRL ++ vigesimalCrossRectNode_LRLRLRR

def vigesimalCrossRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRLL ++ vigesimalCrossRectNode_LRLRLR

def vigesimalCrossRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRRR ++ vigesimalCrossRects_LRLRLLLL

def vigesimalCrossRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLLRRRL ++ vigesimalCrossRectNode_LRLRRLR

def vigesimalCrossRectNode_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLLR ++ vigesimalCrossRects_LRLRLLRL

def vigesimalCrossRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLLRR ++ vigesimalCrossRects_LRLRLRLL

def vigesimalCrossRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRRL ++ vigesimalCrossRectNode_LRLRRRR

def vigesimalCrossRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRRL ++ vigesimalCrossRectNode_LRLRRR

def vigesimalCrossRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLRL ++ vigesimalCrossRectNode_LRLRR

def vigesimalCrossRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRLL ++ vigesimalCrossRectNode_LRLR

def vigesimalCrossRectNode_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRRL ++ vigesimalCrossRects_LRLRLRRR

def vigesimalCrossRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRLRLR ++ vigesimalCrossRectNode_LRRLLLR

def vigesimalCrossRectNode_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLLL ++ vigesimalCrossRects_LRLRRLLR

def vigesimalCrossRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRLRL ++ vigesimalCrossRects_LRLRRLRR

def vigesimalCrossRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLRL ++ vigesimalCrossRectNode_LRRLLRR

def vigesimalCrossRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLLL ++ vigesimalCrossRectNode_LRRLLR

def vigesimalCrossRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRLR ++ vigesimalCrossRects_LRLRRRRL

def vigesimalCrossRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRLL ++ vigesimalCrossRectNode_LRRLRLR

def vigesimalCrossRectNode_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRLRRRRR ++ vigesimalCrossRects_LRRLLLLL

def vigesimalCrossRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLLR ++ vigesimalCrossRects_LRRLLLRL

def vigesimalCrossRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRRL ++ vigesimalCrossRectNode_LRRLRRR

def vigesimalCrossRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLRL ++ vigesimalCrossRectNode_LRRLRR

def vigesimalCrossRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRLL ++ vigesimalCrossRectNode_LRRLR

def vigesimalCrossRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRLL ++ vigesimalCrossRects_LRRLLRLR

def vigesimalCrossRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLLRR ++ vigesimalCrossRectNode_LRRRLLR

def vigesimalCrossRectNode_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLLRRL ++ vigesimalCrossRects_LRRLLRRR

def vigesimalCrossRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLLL ++ vigesimalCrossRects_LRRLRLLR

def vigesimalCrossRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLRL ++ vigesimalCrossRectNode_LRRRLRR

def vigesimalCrossRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRLL ++ vigesimalCrossRectNode_LRRRLR

def vigesimalCrossRectNode_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRLRL ++ vigesimalCrossRects_LRRLRLRR

def vigesimalCrossRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRLL ++ vigesimalCrossRects_LRRLRRLR

def vigesimalCrossRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_LRRRRLL ++ vigesimalCrossRectNode_LRRRRLR

def vigesimalCrossRectNode_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRLRRRL ++ vigesimalCrossRects_LRRLRRRR

def vigesimalCrossRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLLL ++ vigesimalCrossRects_LRRRLLLR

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

def vigesimalCrossRectNode_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLRR ++ vigesimalCrossRects_LRRRLRLL

def vigesimalCrossRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLLRL ++ vigesimalCrossRectNode_RLLLLLR

def vigesimalCrossRectNode_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRLR ++ vigesimalCrossRects_LRRRLRRL

def vigesimalCrossRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRLRRR ++ vigesimalCrossRects_LRRRRLLL

def vigesimalCrossRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLRL ++ vigesimalCrossRectNode_RLLLLRR

def vigesimalCrossRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLLL ++ vigesimalCrossRectNode_RLLLLR

def vigesimalCrossRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLRL ++ vigesimalCrossRects_LRRRRLRR

def vigesimalCrossRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRLLR ++ vigesimalCrossRectNode_RLLLRLR

def vigesimalCrossRectNode_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRLL ++ vigesimalCrossRects_LRRRRRLR

def vigesimalCrossRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_LRRRRRRL ++ vigesimalCrossRects_LRRRRRRR

def vigesimalCrossRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRRL ++ vigesimalCrossRectNode_RLLLRRR

def vigesimalCrossRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLRL ++ vigesimalCrossRectNode_RLLLRR

def vigesimalCrossRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLLL ++ vigesimalCrossRectNode_RLLLR

def vigesimalCrossRectNode_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLLLLR ++ vigesimalCrossRects_RLLLLLRL

def vigesimalCrossRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLLLLL ++ vigesimalCrossRectNode_RLLRLLR

def vigesimalCrossRectNode_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLLLRR ++ vigesimalCrossRects_RLLLLRLL

def vigesimalCrossRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLLRLR ++ vigesimalCrossRects_RLLLLRRL

def vigesimalCrossRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLRL ++ vigesimalCrossRectNode_RLLRLRR

def vigesimalCrossRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRLL ++ vigesimalCrossRectNode_RLLRLR

def vigesimalCrossRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLRLLL ++ vigesimalCrossRects_RLLLRLLR

def vigesimalCrossRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLLRRR ++ vigesimalCrossRectNode_RLLRRLR

def vigesimalCrossRectNode_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLRLRL ++ vigesimalCrossRects_RLLLRLRR

def vigesimalCrossRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLRRLL ++ vigesimalCrossRects_RLLLRRLR

def vigesimalCrossRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRRL ++ vigesimalCrossRectNode_RLLRRRR

def vigesimalCrossRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRRL ++ vigesimalCrossRectNode_RLLRRR

def vigesimalCrossRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLRL ++ vigesimalCrossRectNode_RLLRR

def vigesimalCrossRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLLL ++ vigesimalCrossRectNode_RLLR

def vigesimalCrossRectNode_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLRRRR ++ vigesimalCrossRects_RLLRLLLL

def vigesimalCrossRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLLRRRL ++ vigesimalCrossRectNode_RLRLLLR

def vigesimalCrossRectNode_RLRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRLLLR ++ vigesimalCrossRects_RLLRLLRL

def vigesimalCrossRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRLLRR ++ vigesimalCrossRects_RLLRLRLL

def vigesimalCrossRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLRL ++ vigesimalCrossRectNode_RLRLLRR

def vigesimalCrossRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLLL ++ vigesimalCrossRectNode_RLRLLR

def vigesimalCrossRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRLRRL ++ vigesimalCrossRects_RLLRLRRR

def vigesimalCrossRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRLRLR ++ vigesimalCrossRectNode_RLRLRLR

def vigesimalCrossRectNode_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRRLLL ++ vigesimalCrossRects_RLLRRLLR

def vigesimalCrossRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRRLRL ++ vigesimalCrossRects_RLLRRLRR

def vigesimalCrossRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRRL ++ vigesimalCrossRectNode_RLRLRRR

def vigesimalCrossRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLRL ++ vigesimalCrossRectNode_RLRLRR

def vigesimalCrossRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRLL ++ vigesimalCrossRectNode_RLRLR

def vigesimalCrossRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRRRLR ++ vigesimalCrossRects_RLLRRRRL

def vigesimalCrossRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRRRLL ++ vigesimalCrossRectNode_RLRRLLR

def vigesimalCrossRectNode_RLRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLLRRRRR ++ vigesimalCrossRects_RLRLLLLL

def vigesimalCrossRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRLLLLR ++ vigesimalCrossRects_RLRLLLRL

def vigesimalCrossRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLRL ++ vigesimalCrossRectNode_RLRRLRR

def vigesimalCrossRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRLL ++ vigesimalCrossRectNode_RLRRLR

def vigesimalCrossRectNode_RLRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRLLLRR ++ vigesimalCrossRects_RLRLLRLL

def vigesimalCrossRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRLLRLR ++ vigesimalCrossRects_RLRLLRRL

def vigesimalCrossRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RLRRRLL ++ vigesimalCrossRectNode_RLRRRLR

def vigesimalCrossRectNode_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRLLRRR ++ vigesimalCrossRects_RLRLRLLL

def vigesimalCrossRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRLRLLR ++ vigesimalCrossRects_RLRLRLRL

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

def vigesimalCrossRectNode_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRLRRLL ++ vigesimalCrossRects_RLRLRRLR

def vigesimalCrossRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRLRLRR ++ vigesimalCrossRectNode_RRLLLLR

def vigesimalCrossRectNode_RRLLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRLRRRL ++ vigesimalCrossRects_RLRLRRRR

def vigesimalCrossRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRLLLL ++ vigesimalCrossRects_RLRRLLLR

def vigesimalCrossRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLRL ++ vigesimalCrossRectNode_RRLLLRR

def vigesimalCrossRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLLL ++ vigesimalCrossRectNode_RRLLLR

def vigesimalCrossRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRLLRR ++ vigesimalCrossRects_RLRRLRLL

def vigesimalCrossRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRLLRL ++ vigesimalCrossRectNode_RRLLRLR

def vigesimalCrossRectNode_RRLLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRLRLR ++ vigesimalCrossRects_RLRRLRRL

def vigesimalCrossRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRLRRR ++ vigesimalCrossRects_RLRRRLLL

def vigesimalCrossRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRRL ++ vigesimalCrossRectNode_RRLLRRR

def vigesimalCrossRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLRL ++ vigesimalCrossRectNode_RRLLRR

def vigesimalCrossRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLLL ++ vigesimalCrossRectNode_RRLLR

def vigesimalCrossRectNode_RRLRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRRLRL ++ vigesimalCrossRects_RLRRRLRR

def vigesimalCrossRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRRLLR ++ vigesimalCrossRectNode_RRLRLLR

def vigesimalCrossRectNode_RRLRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRRRLL ++ vigesimalCrossRects_RLRRRRLR

def vigesimalCrossRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RLRRRRRL ++ vigesimalCrossRects_RLRRRRRR

def vigesimalCrossRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLRL ++ vigesimalCrossRectNode_RRLRLRR

def vigesimalCrossRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRLL ++ vigesimalCrossRectNode_RRLRLR

def vigesimalCrossRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLLLLR ++ vigesimalCrossRects_RRLLLLRL

def vigesimalCrossRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLLLLL ++ vigesimalCrossRectNode_RRLRRLR

def vigesimalCrossRectNode_RRLRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLLLRR ++ vigesimalCrossRects_RRLLLRLL

def vigesimalCrossRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLLRLR ++ vigesimalCrossRects_RRLLLRRL

def vigesimalCrossRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRRL ++ vigesimalCrossRectNode_RRLRRRR

def vigesimalCrossRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRRL ++ vigesimalCrossRectNode_RRLRRR

def vigesimalCrossRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLRL ++ vigesimalCrossRectNode_RRLRR

def vigesimalCrossRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRLL ++ vigesimalCrossRectNode_RRLR

def vigesimalCrossRectNode_RRRLLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLRLLL ++ vigesimalCrossRects_RRLLRLLR

def vigesimalCrossRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLLRRR ++ vigesimalCrossRectNode_RRRLLLR

def vigesimalCrossRectNode_RRRLLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLRLRL ++ vigesimalCrossRects_RRLLRLRR

def vigesimalCrossRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLRRLL ++ vigesimalCrossRects_RRLLRRLR

def vigesimalCrossRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLRL ++ vigesimalCrossRectNode_RRRLLRR

def vigesimalCrossRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLLL ++ vigesimalCrossRectNode_RRRLLR

def vigesimalCrossRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLRRRR ++ vigesimalCrossRects_RRLRLLLL

def vigesimalCrossRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLLRRRL ++ vigesimalCrossRectNode_RRRLRLR

def vigesimalCrossRectNode_RRRLRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLRLLLR ++ vigesimalCrossRects_RRLRLLRL

def vigesimalCrossRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLRLLRR ++ vigesimalCrossRects_RRLRLRLL

def vigesimalCrossRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRRL ++ vigesimalCrossRectNode_RRRLRRR

def vigesimalCrossRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLRL ++ vigesimalCrossRectNode_RRRLRR

def vigesimalCrossRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRLL ++ vigesimalCrossRectNode_RRRLR

def vigesimalCrossRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLRLRRL ++ vigesimalCrossRects_RRLRLRRR

def vigesimalCrossRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLRLRLR ++ vigesimalCrossRectNode_RRRRLLR

def vigesimalCrossRectNode_RRRRLRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLRRLLL ++ vigesimalCrossRects_RRLRRLLR

def vigesimalCrossRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLRRLRL ++ vigesimalCrossRects_RRLRRLRR

def vigesimalCrossRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLRL ++ vigesimalCrossRectNode_RRRRLRR

def vigesimalCrossRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRLL ++ vigesimalCrossRectNode_RRRRLR

def vigesimalCrossRectNode_RRRRRLL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLRRRLL ++ vigesimalCrossRects_RRLRRRLR

def vigesimalCrossRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRLRRRRL ++ vigesimalCrossRects_RRLRRRRR

def vigesimalCrossRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRectNode_RRRRRLL ++ vigesimalCrossRectNode_RRRRRLR

def vigesimalCrossRectNode_RRRRRRL : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRRLLLLL ++ vigesimalCrossRects_RRRLLLLR

def vigesimalCrossRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  vigesimalCrossRects_RRRLLLRL ++ vigesimalCrossRects_RRRLLLRR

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

theorem vigesimalCross_rpacked_ok :
    checkRPackedSound 1309 decicSecondarySepRPacked decicSecondarySepByA = true := by
  decide +kernel

theorem vigesimalCross_symm_cov_ok :
    checkSymmBlocksCover 5636 vigesimalCrossAllSymmBlocks = true := by
  decide +kernel

theorem vigesimalCross_cov_ok :
    checkTileListCovers 5636 vigesimalCrossAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
