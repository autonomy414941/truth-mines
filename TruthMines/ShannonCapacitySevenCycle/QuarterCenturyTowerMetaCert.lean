import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def quarterCenturyTowerSizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 512), (1536, 512), (2048, 512), (2560, 512), (3072, 499)]

def quarterCenturyTowerSymmBlocks_LLLLL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def quarterCenturyTowerSymmBlocks_LLLLR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def quarterCenturyTowerSymmBlocks_LLLRL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def quarterCenturyTowerSymmBlocks_LLLRR : List (Nat × Nat) :=
  [(3, 3), (4, 0), (4, 1)]

def quarterCenturyTowerSymmBlocks_LLRLL : List (Nat × Nat) :=
  [(4, 2), (4, 3), (4, 4)]

def quarterCenturyTowerSymmBlocks_LLRLR : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4)]

def quarterCenturyTowerSymmBlocks_LLRRL : List (Nat × Nat) :=
  [(5, 5), (6, 0), (6, 1), (6, 2), (6, 3)]

def quarterCenturyTowerSymmBlocks_LLRRR : List (Nat × Nat) :=
  [(6, 4), (6, 5), (6, 6)]

def quarterCenturyTowerSymmBlocks_LRLLL : List (Nat × Nat) :=
  [(7, 0), (7, 1), (7, 2), (7, 3), (7, 4)]

def quarterCenturyTowerSymmBlocks_LRLLR : List (Nat × Nat) :=
  [(7, 5), (7, 6), (7, 7)]

def quarterCenturyTowerSymmBlocks_LRLRL : List (Nat × Nat) :=
  [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4)]

def quarterCenturyTowerSymmBlocks_LRLRR : List (Nat × Nat) :=
  [(8, 5), (8, 6), (8, 7)]

def quarterCenturyTowerSymmBlocks_LRRLL : List (Nat × Nat) :=
  [(8, 8), (9, 0), (9, 1), (9, 2), (9, 3)]

def quarterCenturyTowerSymmBlocks_LRRLR : List (Nat × Nat) :=
  [(9, 4), (9, 5), (9, 6)]

def quarterCenturyTowerSymmBlocks_LRRRL : List (Nat × Nat) :=
  [(9, 7), (9, 8), (9, 9)]

def quarterCenturyTowerSymmBlocks_LRRRR : List (Nat × Nat) :=
  [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4)]

def quarterCenturyTowerSymmBlocks_RLLLL : List (Nat × Nat) :=
  [(10, 5), (10, 6), (10, 7)]

def quarterCenturyTowerSymmBlocks_RLLLR : List (Nat × Nat) :=
  [(10, 8), (10, 9), (10, 10)]

def quarterCenturyTowerSymmBlocks_RLLRL : List (Nat × Nat) :=
  [(11, 0), (11, 1), (11, 2), (11, 3), (11, 4)]

def quarterCenturyTowerSymmBlocks_RLLRR : List (Nat × Nat) :=
  [(11, 5), (11, 6), (11, 7)]

def quarterCenturyTowerSymmBlocks_RLRLL : List (Nat × Nat) :=
  [(11, 8), (11, 9), (11, 10)]

def quarterCenturyTowerSymmBlocks_RLRLR : List (Nat × Nat) :=
  [(11, 11), (12, 0), (12, 1), (12, 2), (12, 3)]

def quarterCenturyTowerSymmBlocks_RLRRL : List (Nat × Nat) :=
  [(12, 4), (12, 5), (12, 6)]

def quarterCenturyTowerSymmBlocks_RLRRR : List (Nat × Nat) :=
  [(12, 7), (12, 8), (12, 9)]

def quarterCenturyTowerSymmBlocks_RRLLL : List (Nat × Nat) :=
  [(12, 10), (12, 11), (12, 12)]

def quarterCenturyTowerSymmBlocks_RRLLR : List (Nat × Nat) :=
  [(13, 0), (13, 1), (13, 2), (13, 3), (13, 4)]

def quarterCenturyTowerSymmBlocks_RRLRL : List (Nat × Nat) :=
  [(13, 5), (13, 6), (13, 7)]

def quarterCenturyTowerSymmBlocks_RRLRR : List (Nat × Nat) :=
  [(13, 8), (13, 9), (13, 10)]

def quarterCenturyTowerSymmBlocks_RRRLL : List (Nat × Nat) :=
  [(13, 11), (13, 12), (13, 13)]

def quarterCenturyTowerSymmNodeBlocks_LLLR : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LLLLR ++ quarterCenturyTowerSymmBlocks_LLLRL

def quarterCenturyTowerSymmNodeBlocks_LLL : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LLLLL ++ quarterCenturyTowerSymmNodeBlocks_LLLR

def quarterCenturyTowerSymmNodeBlocks_LLRL : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LLLRR ++ quarterCenturyTowerSymmBlocks_LLRLL

def quarterCenturyTowerSymmNodeBlocks_LLRR : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LLRLR ++ quarterCenturyTowerSymmBlocks_LLRRL

def quarterCenturyTowerSymmNodeBlocks_LLR : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_LLRL ++ quarterCenturyTowerSymmNodeBlocks_LLRR

def quarterCenturyTowerSymmNodeBlocks_LL : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_LLL ++ quarterCenturyTowerSymmNodeBlocks_LLR

def quarterCenturyTowerSymmNodeBlocks_LRLR : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LRLLL ++ quarterCenturyTowerSymmBlocks_LRLLR

def quarterCenturyTowerSymmNodeBlocks_LRL : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LLRRR ++ quarterCenturyTowerSymmNodeBlocks_LRLR

def quarterCenturyTowerSymmNodeBlocks_LRRL : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LRLRL ++ quarterCenturyTowerSymmBlocks_LRLRR

def quarterCenturyTowerSymmNodeBlocks_LRRR : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LRRLL ++ quarterCenturyTowerSymmBlocks_LRRLR

def quarterCenturyTowerSymmNodeBlocks_LRR : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_LRRL ++ quarterCenturyTowerSymmNodeBlocks_LRRR

def quarterCenturyTowerSymmNodeBlocks_LR : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_LRL ++ quarterCenturyTowerSymmNodeBlocks_LRR

def quarterCenturyTowerSymmNodeBlocks_L : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_LL ++ quarterCenturyTowerSymmNodeBlocks_LR

def quarterCenturyTowerSymmNodeBlocks_RLLR : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LRRRR ++ quarterCenturyTowerSymmBlocks_RLLLL

def quarterCenturyTowerSymmNodeBlocks_RLL : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_LRRRL ++ quarterCenturyTowerSymmNodeBlocks_RLLR

def quarterCenturyTowerSymmNodeBlocks_RLRL : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_RLLLR ++ quarterCenturyTowerSymmBlocks_RLLRL

def quarterCenturyTowerSymmNodeBlocks_RLRR : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_RLLRR ++ quarterCenturyTowerSymmBlocks_RLRLL

def quarterCenturyTowerSymmNodeBlocks_RLR : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_RLRL ++ quarterCenturyTowerSymmNodeBlocks_RLRR

def quarterCenturyTowerSymmNodeBlocks_RL : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_RLL ++ quarterCenturyTowerSymmNodeBlocks_RLR

def quarterCenturyTowerSymmNodeBlocks_RRLL : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_RLRLR ++ quarterCenturyTowerSymmBlocks_RLRRL

def quarterCenturyTowerSymmNodeBlocks_RRLR : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_RLRRR ++ quarterCenturyTowerSymmBlocks_RRLLL

def quarterCenturyTowerSymmNodeBlocks_RRL : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_RRLL ++ quarterCenturyTowerSymmNodeBlocks_RRLR

def quarterCenturyTowerSymmNodeBlocks_RRRL : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_RRLLR ++ quarterCenturyTowerSymmBlocks_RRLRL

def quarterCenturyTowerSymmNodeBlocks_RRRR : List (Nat × Nat) :=
  quarterCenturyTowerSymmBlocks_RRLRR ++ quarterCenturyTowerSymmBlocks_RRRLL

def quarterCenturyTowerSymmNodeBlocks_RRR : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_RRRL ++ quarterCenturyTowerSymmNodeBlocks_RRRR

def quarterCenturyTowerSymmNodeBlocks_RR : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_RRL ++ quarterCenturyTowerSymmNodeBlocks_RRR

def quarterCenturyTowerSymmNodeBlocks_R : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_RL ++ quarterCenturyTowerSymmNodeBlocks_RR

def quarterCenturyTowerAllSymmBlocks : List (Nat × Nat) :=
  quarterCenturyTowerSymmNodeBlocks_L ++ quarterCenturyTowerSymmNodeBlocks_R

def quarterCenturyTowerRects_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32)]

def quarterCenturyTowerRects_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 32, 32)]

def quarterCenturyTowerRects_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 64, 64)]

def quarterCenturyTowerRects_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32)]

def quarterCenturyTowerRects_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 160, 32)]

def quarterCenturyTowerRects_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 208, 192, 16)]

def quarterCenturyTowerRects_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 224, 208, 16)]

def quarterCenturyTowerRects_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 256, 224, 32)]

def quarterCenturyTowerRects_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 256, 64)]

def quarterCenturyTowerRects_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 320, 64)]

def quarterCenturyTowerRects_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 384, 64)]

def quarterCenturyTowerRects_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 448, 64)]

def quarterCenturyTowerRects_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 544, 512, 32)]

def quarterCenturyTowerRects_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 544, 32)]

def quarterCenturyTowerRects_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 457, 576, 64)]

def quarterCenturyTowerRects_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(457, 183, 576, 64)]

def quarterCenturyTowerRects_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 627, 640, 64)]

def quarterCenturyTowerRects_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(627, 77, 640, 64), (0, 736, 704, 32)]

def quarterCenturyTowerRects_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 736, 32)]

def quarterCenturyTowerRects_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 791, 768, 64)]

def quarterCenturyTowerRects_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(791, 41, 768, 64), (0, 896, 832, 64)]

def quarterCenturyTowerRects_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 896, 64)]

def quarterCenturyTowerRects_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 844, 960, 64)]

def quarterCenturyTowerRects_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(844, 180, 960, 64)]

def quarterCenturyTowerRects_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1024, 32)]

def quarterCenturyTowerRects_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1056, 32)]

def quarterCenturyTowerRects_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1152, 1088, 64), (0, 1216, 1152, 64), (0, 1280, 1216, 64)]

def quarterCenturyTowerRects_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1344, 1280, 64), (0, 1408, 1344, 64)]

def quarterCenturyTowerRects_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1472, 1408, 64)]

def quarterCenturyTowerRects_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1536, 1472, 64)]

def quarterCenturyTowerRects_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1600, 1536, 64), (0, 1664, 1600, 64)]

def quarterCenturyTowerRects_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1728, 1664, 64)]

def quarterCenturyTowerRects_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1792, 1728, 64)]

def quarterCenturyTowerRects_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1856, 1792, 64)]

def quarterCenturyTowerRects_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1920, 1856, 64)]

def quarterCenturyTowerRects_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1984, 1920, 64)]

def quarterCenturyTowerRects_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2048, 1984, 64)]

def quarterCenturyTowerRects_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2080, 2048, 32)]

def quarterCenturyTowerRects_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2112, 2080, 32), (0, 2144, 2112, 32)]

def quarterCenturyTowerRects_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2176, 2144, 32)]

def quarterCenturyTowerRects_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2208, 2176, 32)]

def quarterCenturyTowerRects_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2240, 2208, 32)]

def quarterCenturyTowerRects_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2272, 2240, 32)]

def quarterCenturyTowerRects_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2304, 2272, 32)]

def quarterCenturyTowerRects_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2355, 2304, 64)]

def quarterCenturyTowerRects_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(2355, 13, 2304, 64)]

def quarterCenturyTowerRects_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2395, 2368, 64)]

def quarterCenturyTowerRects_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(2395, 37, 2368, 64), (0, 2464, 2432, 32)]

def quarterCenturyTowerRects_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2496, 2464, 32)]

def quarterCenturyTowerRects_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2464, 2496, 64)]

def quarterCenturyTowerRects_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(2464, 96, 2496, 64), (0, 2592, 2560, 32)]

def quarterCenturyTowerRects_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2624, 2592, 32)]

def quarterCenturyTowerRects_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2656, 2624, 32)]

def quarterCenturyTowerRects_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2688, 2656, 32)]

def quarterCenturyTowerRects_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2752, 2688, 64)]

def quarterCenturyTowerRects_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2816, 2752, 64)]

def quarterCenturyTowerRects_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2880, 2816, 64)]

def quarterCenturyTowerRects_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2912, 2880, 32)]

def quarterCenturyTowerRects_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2944, 2912, 32)]

def quarterCenturyTowerRects_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2976, 2944, 32)]

def quarterCenturyTowerRects_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3008, 2976, 32)]

def quarterCenturyTowerRects_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3044, 3008, 64)]

def quarterCenturyTowerRects_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(3044, 28, 3008, 64), (0, 3104, 3072, 32)]

def quarterCenturyTowerRects_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3136, 3104, 32)]

def quarterCenturyTowerRects_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2785, 3136, 64)]

def quarterCenturyTowerRects_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(2785, 415, 3136, 64)]

def quarterCenturyTowerRects_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2727, 3200, 64)]

def quarterCenturyTowerRects_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(2727, 482, 3200, 64)]

def quarterCenturyTowerRects_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(3209, 55, 3200, 64)]

def quarterCenturyTowerRects_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3296, 3264, 32)]

def quarterCenturyTowerRects_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3328, 3296, 32)]

def quarterCenturyTowerRects_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2946, 3328, 64)]

def quarterCenturyTowerRects_RLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(2946, 446, 3328, 64)]

def quarterCenturyTowerRects_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2655, 3392, 64)]

def quarterCenturyTowerRects_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(2655, 801, 3392, 64)]

def quarterCenturyTowerRects_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2808, 3456, 64)]

def quarterCenturyTowerRects_RLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(2808, 712, 3456, 64)]

def quarterCenturyTowerRects_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3552, 3520, 32)]

def quarterCenturyTowerRects_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3571, 3552, 19)]

def quarterCenturyTowerRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLLLL ++ quarterCenturyTowerRects_LLLLLLR

def quarterCenturyTowerRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLLRL ++ quarterCenturyTowerRects_LLLLLRR

def quarterCenturyTowerRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLLL ++ quarterCenturyTowerRectNode_LLLLR

def quarterCenturyTowerRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLRLL ++ quarterCenturyTowerRects_LLLLRLR

def quarterCenturyTowerRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLRRR ++ quarterCenturyTowerRects_LLLRLLL

def quarterCenturyTowerRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLRRL ++ quarterCenturyTowerRectNode_LLLRRR

def quarterCenturyTowerRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLRL ++ quarterCenturyTowerRectNode_LLLRR

def quarterCenturyTowerRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLL ++ quarterCenturyTowerRectNode_LLLR

def quarterCenturyTowerRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRLLR ++ quarterCenturyTowerRects_LLLRLRL

def quarterCenturyTowerRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRRLL ++ quarterCenturyTowerRects_LLLRRLR

def quarterCenturyTowerRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRLRR ++ quarterCenturyTowerRectNode_LLRLRR

def quarterCenturyTowerRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRLL ++ quarterCenturyTowerRectNode_LLRLR

def quarterCenturyTowerRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRRRL ++ quarterCenturyTowerRects_LLLRRRR

def quarterCenturyTowerRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLLLR ++ quarterCenturyTowerRects_LLRLLRL

def quarterCenturyTowerRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLLLL ++ quarterCenturyTowerRectNode_LLRRRR

def quarterCenturyTowerRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRRL ++ quarterCenturyTowerRectNode_LLRRR

def quarterCenturyTowerRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRL ++ quarterCenturyTowerRectNode_LLRR

def quarterCenturyTowerRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLL ++ quarterCenturyTowerRectNode_LLR

def quarterCenturyTowerRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLLRR ++ quarterCenturyTowerRects_LLRLRLL

def quarterCenturyTowerRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLRRL ++ quarterCenturyTowerRects_LLRLRRR

def quarterCenturyTowerRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLRLR ++ quarterCenturyTowerRectNode_LRLLRR

def quarterCenturyTowerRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLLL ++ quarterCenturyTowerRectNode_LRLLR

def quarterCenturyTowerRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRLLL ++ quarterCenturyTowerRects_LLRRLLR

def quarterCenturyTowerRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRLRR ++ quarterCenturyTowerRects_LLRRRLL

def quarterCenturyTowerRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRLRL ++ quarterCenturyTowerRectNode_LRLRRR

def quarterCenturyTowerRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLRL ++ quarterCenturyTowerRectNode_LRLRR

def quarterCenturyTowerRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLL ++ quarterCenturyTowerRectNode_LRLR

def quarterCenturyTowerRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRRLR ++ quarterCenturyTowerRects_LLRRRRL

def quarterCenturyTowerRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLLLL ++ quarterCenturyTowerRects_LRLLLLR

def quarterCenturyTowerRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRRRR ++ quarterCenturyTowerRectNode_LRRLRR

def quarterCenturyTowerRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRLL ++ quarterCenturyTowerRectNode_LRRLR

def quarterCenturyTowerRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLLRL ++ quarterCenturyTowerRects_LRLLLRR

def quarterCenturyTowerRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLRLR ++ quarterCenturyTowerRects_LRLLRRL

def quarterCenturyTowerRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLRLL ++ quarterCenturyTowerRectNode_LRRRRR

def quarterCenturyTowerRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRRL ++ quarterCenturyTowerRectNode_LRRRR

def quarterCenturyTowerRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRL ++ quarterCenturyTowerRectNode_LRRR

def quarterCenturyTowerRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRL ++ quarterCenturyTowerRectNode_LRR

def quarterCenturyTowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LL ++ quarterCenturyTowerRectNode_LR

def quarterCenturyTowerRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLRRR ++ quarterCenturyTowerRects_LRLRLLL

def quarterCenturyTowerRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRLRL ++ quarterCenturyTowerRects_LRLRLRR

def quarterCenturyTowerRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRLLR ++ quarterCenturyTowerRectNode_RLLLRR

def quarterCenturyTowerRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLLL ++ quarterCenturyTowerRectNode_RLLLR

def quarterCenturyTowerRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRRLL ++ quarterCenturyTowerRects_LRLRRLR

def quarterCenturyTowerRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRRRR ++ quarterCenturyTowerRects_LRRLLLL

def quarterCenturyTowerRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRRRL ++ quarterCenturyTowerRectNode_RLLRRR

def quarterCenturyTowerRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLRL ++ quarterCenturyTowerRectNode_RLLRR

def quarterCenturyTowerRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLL ++ quarterCenturyTowerRectNode_RLLR

def quarterCenturyTowerRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLLLR ++ quarterCenturyTowerRects_LRRLLRL

def quarterCenturyTowerRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLRLL ++ quarterCenturyTowerRects_LRRLRLR

def quarterCenturyTowerRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLLRR ++ quarterCenturyTowerRectNode_RLRLRR

def quarterCenturyTowerRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRLL ++ quarterCenturyTowerRectNode_RLRLR

def quarterCenturyTowerRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLRRL ++ quarterCenturyTowerRects_LRRLRRR

def quarterCenturyTowerRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRLLR ++ quarterCenturyTowerRects_LRRRLRL

def quarterCenturyTowerRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRLLL ++ quarterCenturyTowerRectNode_RLRRRR

def quarterCenturyTowerRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRRL ++ quarterCenturyTowerRectNode_RLRRR

def quarterCenturyTowerRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRL ++ quarterCenturyTowerRectNode_RLRR

def quarterCenturyTowerRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLL ++ quarterCenturyTowerRectNode_RLR

def quarterCenturyTowerRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRLRR ++ quarterCenturyTowerRects_LRRRRLL

def quarterCenturyTowerRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRRRL ++ quarterCenturyTowerRects_LRRRRRR

def quarterCenturyTowerRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRRLR ++ quarterCenturyTowerRectNode_RRLLRR

def quarterCenturyTowerRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLLL ++ quarterCenturyTowerRectNode_RRLLR

def quarterCenturyTowerRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLLLL ++ quarterCenturyTowerRects_RLLLLLR

def quarterCenturyTowerRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLLRR ++ quarterCenturyTowerRects_RLLLRLL

def quarterCenturyTowerRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLLRL ++ quarterCenturyTowerRectNode_RRLRRR

def quarterCenturyTowerRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLRL ++ quarterCenturyTowerRectNode_RRLRR

def quarterCenturyTowerRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLL ++ quarterCenturyTowerRectNode_RRLR

def quarterCenturyTowerRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLRLR ++ quarterCenturyTowerRects_RLLLRRL

def quarterCenturyTowerRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLRLLL ++ quarterCenturyTowerRects_RLLRLLR

def quarterCenturyTowerRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLRRR ++ quarterCenturyTowerRectNode_RRRLRR

def quarterCenturyTowerRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRRLL ++ quarterCenturyTowerRectNode_RRRLR

def quarterCenturyTowerRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLRLRL ++ quarterCenturyTowerRects_RLLRLRR

def quarterCenturyTowerRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLRRLR ++ quarterCenturyTowerRects_RLLRRRL

def quarterCenturyTowerRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLRRLL ++ quarterCenturyTowerRectNode_RRRRRR

def quarterCenturyTowerRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRRRL ++ quarterCenturyTowerRectNode_RRRRR

def quarterCenturyTowerRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRRL ++ quarterCenturyTowerRectNode_RRRR

def quarterCenturyTowerRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRL ++ quarterCenturyTowerRectNode_RRR

def quarterCenturyTowerRectNode_R : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RL ++ quarterCenturyTowerRectNode_RR

def quarterCenturyTowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_L ++ quarterCenturyTowerRectNode_R

theorem quarterCenturyTower_sz_cov_ok :
    checkRangeCovers 3571 0 quarterCenturyTowerSizeChunks = true := by
  decide +kernel

theorem quarterCenturyTower_sz_batch_ok :
    checkProductSizesBatch 4728 107 3571 vigesimalPrimarySizes quinticPowerSizes
      quarterCenturyTowerSizes quarterCenturyTowerRowsPacked quarterCenturyTowerSizeChunks = true := by
  decide +kernel

theorem quarterCenturyTower_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem quarterCenturyTower_symm_cov_ok :
    checkSymmBlocksCover 3571 quarterCenturyTowerAllSymmBlocks = true := by
  decide +kernel

theorem quarterCenturyTower_cov_ok :
    checkTileListCovers 3571 quarterCenturyTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
