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

def quarterCenturyTowerRects_LLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16), (0, 24, 16, 8)]

def quarterCenturyTowerRects_LLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 24, 8)]

def quarterCenturyTowerRects_LLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 32, 32)]

def quarterCenturyTowerRects_LLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 64, 32)]

def quarterCenturyTowerRects_LLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 96, 32)]

def quarterCenturyTowerRects_LLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32)]

def quarterCenturyTowerRects_LLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 176, 160, 16)]

def quarterCenturyTowerRects_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 176, 16)]

def quarterCenturyTowerRects_LLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 200, 192, 8)]

def quarterCenturyTowerRects_LLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 208, 200, 8)]

def quarterCenturyTowerRects_LLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 224, 208, 16)]

def quarterCenturyTowerRects_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 185, 224, 32)]

def quarterCenturyTowerRects_LLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(185, 71, 224, 32), (0, 288, 256, 32)]

def quarterCenturyTowerRects_LLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 288, 32), (0, 352, 320, 32)]

def quarterCenturyTowerRects_LLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 352, 32)]

def quarterCenturyTowerRects_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 416, 384, 32)]

def quarterCenturyTowerRects_LLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 416, 32)]

def quarterCenturyTowerRects_LLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 480, 448, 32)]

def quarterCenturyTowerRects_LLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 480, 32)]

def quarterCenturyTowerRects_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 528, 512, 16)]

def quarterCenturyTowerRects_LLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 544, 528, 16)]

def quarterCenturyTowerRects_LLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 554, 544, 32)]

def quarterCenturyTowerRects_LLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(554, 22, 544, 32)]

def quarterCenturyTowerRects_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 608, 576, 32)]

def quarterCenturyTowerRects_LLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 419, 608, 32)]

def quarterCenturyTowerRects_LLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(419, 209, 608, 32)]

def quarterCenturyTowerRects_LLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(628, 12, 608, 32)]

def quarterCenturyTowerRects_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 492, 640, 32)]

def quarterCenturyTowerRects_LLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(492, 180, 640, 32)]

def quarterCenturyTowerRects_LLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 636, 672, 32)]

def quarterCenturyTowerRects_LLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(636, 68, 672, 32)]

def quarterCenturyTowerRects_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 735, 704, 32)]

def quarterCenturyTowerRects_LLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(735, 1, 704, 32)]

def quarterCenturyTowerRects_LLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 736, 32)]

def quarterCenturyTowerRects_LLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 778, 768, 32)]

def quarterCenturyTowerRects_LLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(778, 22, 768, 32), (0, 816, 800, 16)]

def quarterCenturyTowerRects_LLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 832, 816, 16)]

def quarterCenturyTowerRects_LLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 864, 832, 32)]

def quarterCenturyTowerRects_LLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 864, 32)]

def quarterCenturyTowerRects_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 928, 896, 32)]

def quarterCenturyTowerRects_LLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 928, 32)]

def quarterCenturyTowerRects_LLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 790, 960, 32)]

def quarterCenturyTowerRects_LLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(790, 202, 960, 32)]

def quarterCenturyTowerRects_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 887, 992, 32)]

def quarterCenturyTowerRects_LLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(887, 137, 992, 32)]

def quarterCenturyTowerRects_LLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 866, 1024, 32)]

def quarterCenturyTowerRects_LLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(866, 190, 1024, 32)]

def quarterCenturyTowerRects_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 616, 1056, 32)]

def quarterCenturyTowerRects_LLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(616, 472, 1056, 32), (0, 1120, 1088, 32), (0, 1152, 1120, 32)]

def quarterCenturyTowerRects_LLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1184, 1152, 32), (0, 1216, 1184, 32), (0, 1248, 1216, 32), (0, 1280, 1248, 32)]

def quarterCenturyTowerRects_LLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1312, 1280, 32), (0, 1344, 1312, 32)]

def quarterCenturyTowerRects_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1376, 1344, 32), (0, 1408, 1376, 32)]

def quarterCenturyTowerRects_LLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1440, 1408, 32), (0, 1472, 1440, 32)]

def quarterCenturyTowerRects_LLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1504, 1472, 32)]

def quarterCenturyTowerRects_LLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1536, 1504, 32)]

def quarterCenturyTowerRects_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1568, 1536, 32), (0, 1600, 1568, 32)]

def quarterCenturyTowerRects_LLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1632, 1600, 32), (0, 1664, 1632, 32)]

def quarterCenturyTowerRects_LLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1696, 1664, 32)]

def quarterCenturyTowerRects_LLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1728, 1696, 32)]

def quarterCenturyTowerRects_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1760, 1728, 32)]

def quarterCenturyTowerRects_LLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1792, 1760, 32)]

def quarterCenturyTowerRects_LLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1824, 1792, 32)]

def quarterCenturyTowerRects_LLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1856, 1824, 32)]

def quarterCenturyTowerRects_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1888, 1856, 32)]

def quarterCenturyTowerRects_LRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1920, 1888, 32)]

def quarterCenturyTowerRects_LRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1952, 1920, 32)]

def quarterCenturyTowerRects_LRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1984, 1952, 32)]

def quarterCenturyTowerRects_LRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2016, 1984, 32)]

def quarterCenturyTowerRects_LRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2048, 2016, 32)]

def quarterCenturyTowerRects_LRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1947, 2048, 32)]

def quarterCenturyTowerRects_LRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1947, 133, 2048, 32)]

def quarterCenturyTowerRects_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2112, 2080, 32)]

def quarterCenturyTowerRects_LRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2144, 2112, 32)]

def quarterCenturyTowerRects_LRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2175, 2144, 32)]

def quarterCenturyTowerRects_LRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(2175, 1, 2144, 32), (0, 2208, 2176, 32)]

def quarterCenturyTowerRects_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1918, 2208, 32)]

def quarterCenturyTowerRects_LRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1918, 322, 2208, 32)]

def quarterCenturyTowerRects_LRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1955, 2240, 32)]

def quarterCenturyTowerRects_LRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1955, 317, 2240, 32)]

def quarterCenturyTowerRects_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2288, 2272, 16)]

def quarterCenturyTowerRects_LRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2304, 2288, 16)]

def quarterCenturyTowerRects_LRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2336, 2304, 32)]

def quarterCenturyTowerRects_LRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2352, 2336, 16)]

def quarterCenturyTowerRects_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2368, 2352, 16)]

def quarterCenturyTowerRects_LRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2400, 2368, 32)]

def quarterCenturyTowerRects_LRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2416, 2400, 16)]

def quarterCenturyTowerRects_LRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2432, 2416, 16), (0, 2448, 2432, 16)]

def quarterCenturyTowerRects_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2464, 2448, 16)]

def quarterCenturyTowerRects_LRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2480, 2464, 16), (0, 2496, 2480, 16)]

def quarterCenturyTowerRects_LRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2336, 2496, 32)]

def quarterCenturyTowerRects_LRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(2336, 192, 2496, 32), (0, 2544, 2528, 16)]

def quarterCenturyTowerRects_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2560, 2544, 16)]

def quarterCenturyTowerRects_LRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2576, 2560, 16)]

def quarterCenturyTowerRects_LRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2592, 2576, 16)]

def quarterCenturyTowerRects_LRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2523, 2592, 32)]

def quarterCenturyTowerRects_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(2523, 101, 2592, 32), (0, 2640, 2624, 16)]

def quarterCenturyTowerRects_LRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2656, 2640, 16)]

def quarterCenturyTowerRects_LRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2677, 2656, 32)]

def quarterCenturyTowerRects_LRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(2677, 11, 2656, 32), (0, 2720, 2688, 32)]

def quarterCenturyTowerRects_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2752, 2720, 32), (0, 2784, 2752, 32)]

def quarterCenturyTowerRects_LRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2816, 2784, 32)]

def quarterCenturyTowerRects_LRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2848, 2816, 32)]

def quarterCenturyTowerRects_LRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2880, 2848, 32)]

def quarterCenturyTowerRects_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2879, 2880, 32)]

def quarterCenturyTowerRects_LRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(2879, 33, 2880, 32), (0, 2944, 2912, 32)]

def quarterCenturyTowerRects_LRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2916, 2944, 32)]

def quarterCenturyTowerRects_LRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(2916, 60, 2944, 32)]

def quarterCenturyTowerRects_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2907, 2976, 32)]

def quarterCenturyTowerRects_LRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(2907, 101, 2976, 32)]

def quarterCenturyTowerRects_LRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3024, 3008, 16)]

def quarterCenturyTowerRects_LRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3040, 3024, 16)]

def quarterCenturyTowerRects_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3072, 3040, 32)]

def quarterCenturyTowerRects_LRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2888, 3072, 32)]

def quarterCenturyTowerRects_LRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(2888, 216, 3072, 32)]

def quarterCenturyTowerRects_LRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2604, 3104, 32)]

def quarterCenturyTowerRects_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(2604, 532, 3104, 32)]

def quarterCenturyTowerRects_LRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3093, 3136, 32)]

def quarterCenturyTowerRects_LRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(3093, 75, 3136, 32)]

def quarterCenturyTowerRects_LRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2661, 3168, 32)]

def quarterCenturyTowerRects_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(2661, 455, 3168, 32)]

def quarterCenturyTowerRects_LRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(3116, 84, 3168, 32)]

def quarterCenturyTowerRects_LRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2951, 3200, 16)]

def quarterCenturyTowerRects_LRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(2951, 265, 3200, 16)]

def quarterCenturyTowerRects_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3216, 3216, 16)]

def quarterCenturyTowerRects_LRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(3216, 16, 3216, 16)]

def quarterCenturyTowerRects_LRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2759, 3232, 32)]

def quarterCenturyTowerRects_LRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(2759, 466, 3232, 32)]

def quarterCenturyTowerRects_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(3225, 39, 3232, 32)]

def quarterCenturyTowerRects_RLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2893, 3264, 32)]

def quarterCenturyTowerRects_RLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(2893, 403, 3264, 32)]

def quarterCenturyTowerRects_RLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3197, 3296, 32)]

def quarterCenturyTowerRects_RLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(3197, 131, 3296, 32)]

def quarterCenturyTowerRects_RLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3290, 3328, 32)]

def quarterCenturyTowerRects_RLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(3290, 70, 3328, 32)]

def quarterCenturyTowerRects_RLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2639, 3360, 32)]

def quarterCenturyTowerRects_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(2639, 753, 3360, 32)]

def quarterCenturyTowerRects_RLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2448, 3392, 32)]

def quarterCenturyTowerRects_RLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(2448, 762, 3392, 32)]

def quarterCenturyTowerRects_RLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(3210, 214, 3392, 32)]

def quarterCenturyTowerRects_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 2546, 3424, 32)]

def quarterCenturyTowerRects_RLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(2546, 669, 3424, 32)]

def quarterCenturyTowerRects_RLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(3215, 241, 3424, 32)]

def quarterCenturyTowerRects_RLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2859, 3456, 32)]

def quarterCenturyTowerRects_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(2859, 629, 3456, 32)]

def quarterCenturyTowerRects_RLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 2589, 3488, 32)]

def quarterCenturyTowerRects_RLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(2589, 699, 3488, 32)]

def quarterCenturyTowerRects_RLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(3288, 232, 3488, 32)]

def quarterCenturyTowerRects_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3536, 3520, 16)]

def quarterCenturyTowerRects_RLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 3552, 3536, 16)]

def quarterCenturyTowerRects_RLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 3571, 3552, 19)]

def quarterCenturyTowerRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLLLLL ++ quarterCenturyTowerRects_LLLLLLLR

def quarterCenturyTowerRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLLLRL ++ quarterCenturyTowerRects_LLLLLLRR

def quarterCenturyTowerRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLLLL ++ quarterCenturyTowerRectNode_LLLLLR

def quarterCenturyTowerRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLLRLL ++ quarterCenturyTowerRects_LLLLLRLR

def quarterCenturyTowerRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLLRRR ++ quarterCenturyTowerRects_LLLLRLLL

def quarterCenturyTowerRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLLRRL ++ quarterCenturyTowerRectNode_LLLLRRR

def quarterCenturyTowerRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLLRL ++ quarterCenturyTowerRectNode_LLLLRR

def quarterCenturyTowerRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLLL ++ quarterCenturyTowerRectNode_LLLLR

def quarterCenturyTowerRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLRLLR ++ quarterCenturyTowerRects_LLLLRLRL

def quarterCenturyTowerRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLRLRR ++ quarterCenturyTowerRects_LLLLRRLL

def quarterCenturyTowerRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLRLL ++ quarterCenturyTowerRectNode_LLLRLR

def quarterCenturyTowerRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLRRLR ++ quarterCenturyTowerRects_LLLLRRRL

def quarterCenturyTowerRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRLLLL ++ quarterCenturyTowerRects_LLLRLLLR

def quarterCenturyTowerRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLLRRRR ++ quarterCenturyTowerRectNode_LLLRRRR

def quarterCenturyTowerRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLRRL ++ quarterCenturyTowerRectNode_LLLRRR

def quarterCenturyTowerRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLRL ++ quarterCenturyTowerRectNode_LLLRR

def quarterCenturyTowerRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLLL ++ quarterCenturyTowerRectNode_LLLR

def quarterCenturyTowerRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRLLRL ++ quarterCenturyTowerRects_LLLRLLRR

def quarterCenturyTowerRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRLRLL ++ quarterCenturyTowerRects_LLLRLRLR

def quarterCenturyTowerRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRLLL ++ quarterCenturyTowerRectNode_LLRLLR

def quarterCenturyTowerRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRLRRL ++ quarterCenturyTowerRects_LLLRLRRR

def quarterCenturyTowerRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRRLLR ++ quarterCenturyTowerRects_LLLRRLRL

def quarterCenturyTowerRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRRLLL ++ quarterCenturyTowerRectNode_LLRLRRR

def quarterCenturyTowerRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRLRL ++ quarterCenturyTowerRectNode_LLRLRR

def quarterCenturyTowerRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRLL ++ quarterCenturyTowerRectNode_LLRLR

def quarterCenturyTowerRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRRLRR ++ quarterCenturyTowerRects_LLLRRRLL

def quarterCenturyTowerRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRRRRL ++ quarterCenturyTowerRects_LLLRRRRR

def quarterCenturyTowerRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLLRRRLR ++ quarterCenturyTowerRectNode_LLRRLRR

def quarterCenturyTowerRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRRLL ++ quarterCenturyTowerRectNode_LLRRLR

def quarterCenturyTowerRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLLLLL ++ quarterCenturyTowerRects_LLRLLLLR

def quarterCenturyTowerRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLLLRR ++ quarterCenturyTowerRects_LLRLLRLL

def quarterCenturyTowerRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLLLRL ++ quarterCenturyTowerRectNode_LLRRRRR

def quarterCenturyTowerRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRRRL ++ quarterCenturyTowerRectNode_LLRRRR

def quarterCenturyTowerRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRRL ++ quarterCenturyTowerRectNode_LLRRR

def quarterCenturyTowerRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLRL ++ quarterCenturyTowerRectNode_LLRR

def quarterCenturyTowerRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LLL ++ quarterCenturyTowerRectNode_LLR

def quarterCenturyTowerRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLLRLR ++ quarterCenturyTowerRects_LLRLLRRL

def quarterCenturyTowerRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLLRRR ++ quarterCenturyTowerRects_LLRLRLLL

def quarterCenturyTowerRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLLLL ++ quarterCenturyTowerRectNode_LRLLLR

def quarterCenturyTowerRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLRLLR ++ quarterCenturyTowerRects_LLRLRLRL

def quarterCenturyTowerRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLRRLL ++ quarterCenturyTowerRects_LLRLRRLR

def quarterCenturyTowerRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLRLRR ++ quarterCenturyTowerRectNode_LRLLRRR

def quarterCenturyTowerRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLLRL ++ quarterCenturyTowerRectNode_LRLLRR

def quarterCenturyTowerRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLLL ++ quarterCenturyTowerRectNode_LRLLR

def quarterCenturyTowerRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRLRRRL ++ quarterCenturyTowerRects_LLRLRRRR

def quarterCenturyTowerRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRLLLR ++ quarterCenturyTowerRects_LLRRLLRL

def quarterCenturyTowerRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRLLLL ++ quarterCenturyTowerRectNode_LRLRLRR

def quarterCenturyTowerRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLRLL ++ quarterCenturyTowerRectNode_LRLRLR

def quarterCenturyTowerRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRLLRR ++ quarterCenturyTowerRects_LLRRLRLL

def quarterCenturyTowerRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRLRRL ++ quarterCenturyTowerRects_LLRRLRRR

def quarterCenturyTowerRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRLRLR ++ quarterCenturyTowerRectNode_LRLRRRR

def quarterCenturyTowerRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLRRL ++ quarterCenturyTowerRectNode_LRLRRR

def quarterCenturyTowerRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLRL ++ quarterCenturyTowerRectNode_LRLRR

def quarterCenturyTowerRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRLL ++ quarterCenturyTowerRectNode_LRLR

def quarterCenturyTowerRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRRLLL ++ quarterCenturyTowerRects_LLRRRLLR

def quarterCenturyTowerRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRRLRL ++ quarterCenturyTowerRects_LLRRRLRR

def quarterCenturyTowerRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRLLL ++ quarterCenturyTowerRectNode_LRRLLR

def quarterCenturyTowerRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRRRLL ++ quarterCenturyTowerRects_LLRRRRLR

def quarterCenturyTowerRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRRRRR ++ quarterCenturyTowerRects_LRLLLLLL

def quarterCenturyTowerRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LLRRRRRL ++ quarterCenturyTowerRectNode_LRRLRRR

def quarterCenturyTowerRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRLRL ++ quarterCenturyTowerRectNode_LRRLRR

def quarterCenturyTowerRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRLL ++ quarterCenturyTowerRectNode_LRRLR

def quarterCenturyTowerRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLLLLR ++ quarterCenturyTowerRects_LRLLLLRL

def quarterCenturyTowerRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLLRLL ++ quarterCenturyTowerRects_LRLLLRLR

def quarterCenturyTowerRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLLLRR ++ quarterCenturyTowerRectNode_LRRRLRR

def quarterCenturyTowerRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRRLL ++ quarterCenturyTowerRectNode_LRRRLR

def quarterCenturyTowerRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLLRRL ++ quarterCenturyTowerRects_LRLLLRRR

def quarterCenturyTowerRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLRLLR ++ quarterCenturyTowerRects_LRLLRLRL

def quarterCenturyTowerRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLRLLL ++ quarterCenturyTowerRectNode_LRRRRRR

def quarterCenturyTowerRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRRRL ++ quarterCenturyTowerRectNode_LRRRRR

def quarterCenturyTowerRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRRL ++ quarterCenturyTowerRectNode_LRRRR

def quarterCenturyTowerRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRRL ++ quarterCenturyTowerRectNode_LRRR

def quarterCenturyTowerRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LRL ++ quarterCenturyTowerRectNode_LRR

def quarterCenturyTowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_LL ++ quarterCenturyTowerRectNode_LR

def quarterCenturyTowerRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLRLRR ++ quarterCenturyTowerRects_LRLLRRLL

def quarterCenturyTowerRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLRRLR ++ quarterCenturyTowerRects_LRLLRRRL

def quarterCenturyTowerRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLLLL ++ quarterCenturyTowerRectNode_RLLLLR

def quarterCenturyTowerRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLLRRRR ++ quarterCenturyTowerRects_LRLRLLLL

def quarterCenturyTowerRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRLLRL ++ quarterCenturyTowerRects_LRLRLLRR

def quarterCenturyTowerRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRLLLR ++ quarterCenturyTowerRectNode_RLLLRRR

def quarterCenturyTowerRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLLRL ++ quarterCenturyTowerRectNode_RLLLRR

def quarterCenturyTowerRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLLL ++ quarterCenturyTowerRectNode_RLLLR

def quarterCenturyTowerRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRLRLL ++ quarterCenturyTowerRects_LRLRLRLR

def quarterCenturyTowerRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRLRRL ++ quarterCenturyTowerRects_LRLRLRRR

def quarterCenturyTowerRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLRLL ++ quarterCenturyTowerRectNode_RLLRLR

def quarterCenturyTowerRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRRLLL ++ quarterCenturyTowerRects_LRLRRLLR

def quarterCenturyTowerRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRRLRR ++ quarterCenturyTowerRects_LRLRRRLL

def quarterCenturyTowerRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRRLRL ++ quarterCenturyTowerRectNode_RLLRRRR

def quarterCenturyTowerRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLRRL ++ quarterCenturyTowerRectNode_RLLRRR

def quarterCenturyTowerRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLRL ++ quarterCenturyTowerRectNode_RLLRR

def quarterCenturyTowerRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLLL ++ quarterCenturyTowerRectNode_RLLR

def quarterCenturyTowerRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRRRLR ++ quarterCenturyTowerRects_LRLRRRRL

def quarterCenturyTowerRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRLRRRRR ++ quarterCenturyTowerRects_LRRLLLLL

def quarterCenturyTowerRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRLLL ++ quarterCenturyTowerRectNode_RLRLLR

def quarterCenturyTowerRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLLLLR ++ quarterCenturyTowerRects_LRRLLLRL

def quarterCenturyTowerRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLLRLL ++ quarterCenturyTowerRects_LRRLLRLR

def quarterCenturyTowerRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLLLRR ++ quarterCenturyTowerRectNode_RLRLRRR

def quarterCenturyTowerRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRLRL ++ quarterCenturyTowerRectNode_RLRLRR

def quarterCenturyTowerRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRLL ++ quarterCenturyTowerRectNode_RLRLR

def quarterCenturyTowerRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLLRRL ++ quarterCenturyTowerRects_LRRLLRRR

def quarterCenturyTowerRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLRLLR ++ quarterCenturyTowerRects_LRRLRLRL

def quarterCenturyTowerRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLRLLL ++ quarterCenturyTowerRectNode_RLRRLRR

def quarterCenturyTowerRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRRLL ++ quarterCenturyTowerRectNode_RLRRLR

def quarterCenturyTowerRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLRLRR ++ quarterCenturyTowerRects_LRRLRRLL

def quarterCenturyTowerRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLRRRL ++ quarterCenturyTowerRects_LRRLRRRR

def quarterCenturyTowerRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRLRRLR ++ quarterCenturyTowerRectNode_RLRRRRR

def quarterCenturyTowerRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRRRL ++ quarterCenturyTowerRectNode_RLRRRR

def quarterCenturyTowerRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRRL ++ quarterCenturyTowerRectNode_RLRRR

def quarterCenturyTowerRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLRL ++ quarterCenturyTowerRectNode_RLRR

def quarterCenturyTowerRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RLL ++ quarterCenturyTowerRectNode_RLR

def quarterCenturyTowerRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRLLLL ++ quarterCenturyTowerRects_LRRRLLLR

def quarterCenturyTowerRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRLLRL ++ quarterCenturyTowerRects_LRRRLLRR

def quarterCenturyTowerRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLLLL ++ quarterCenturyTowerRectNode_RRLLLR

def quarterCenturyTowerRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRLRLL ++ quarterCenturyTowerRects_LRRRLRLR

def quarterCenturyTowerRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRLRRR ++ quarterCenturyTowerRects_LRRRRLLL

def quarterCenturyTowerRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRLRRL ++ quarterCenturyTowerRectNode_RRLLRRR

def quarterCenturyTowerRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLLRL ++ quarterCenturyTowerRectNode_RRLLRR

def quarterCenturyTowerRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLLL ++ quarterCenturyTowerRectNode_RRLLR

def quarterCenturyTowerRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRRLLR ++ quarterCenturyTowerRects_LRRRRLRL

def quarterCenturyTowerRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRRRLL ++ quarterCenturyTowerRects_LRRRRRLR

def quarterCenturyTowerRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRRLRR ++ quarterCenturyTowerRectNode_RRLRLRR

def quarterCenturyTowerRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLRLL ++ quarterCenturyTowerRectNode_RRLRLR

def quarterCenturyTowerRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_LRRRRRRL ++ quarterCenturyTowerRects_LRRRRRRR

def quarterCenturyTowerRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLLLLR ++ quarterCenturyTowerRects_RLLLLLRL

def quarterCenturyTowerRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLLLLL ++ quarterCenturyTowerRectNode_RRLRRRR

def quarterCenturyTowerRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLRRL ++ quarterCenturyTowerRectNode_RRLRRR

def quarterCenturyTowerRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLRL ++ quarterCenturyTowerRectNode_RRLRR

def quarterCenturyTowerRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRLL ++ quarterCenturyTowerRectNode_RRLR

def quarterCenturyTowerRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLLLRR ++ quarterCenturyTowerRects_RLLLLRLL

def quarterCenturyTowerRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLLRLR ++ quarterCenturyTowerRects_RLLLLRRL

def quarterCenturyTowerRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRRLLL ++ quarterCenturyTowerRectNode_RRRLLR

def quarterCenturyTowerRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLLRRR ++ quarterCenturyTowerRects_RLLLRLLL

def quarterCenturyTowerRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLRLRL ++ quarterCenturyTowerRects_RLLLRLRR

def quarterCenturyTowerRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLRLLR ++ quarterCenturyTowerRectNode_RRRLRRR

def quarterCenturyTowerRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRRLRL ++ quarterCenturyTowerRectNode_RRRLRR

def quarterCenturyTowerRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRRLL ++ quarterCenturyTowerRectNode_RRRLR

def quarterCenturyTowerRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLRRLL ++ quarterCenturyTowerRects_RLLLRRLR

def quarterCenturyTowerRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLRRRR ++ quarterCenturyTowerRects_RLLRLLLL

def quarterCenturyTowerRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLLRRRL ++ quarterCenturyTowerRectNode_RRRRLRR

def quarterCenturyTowerRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRRRLL ++ quarterCenturyTowerRectNode_RRRRLR

def quarterCenturyTowerRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLRLLLR ++ quarterCenturyTowerRects_RLLRLLRL

def quarterCenturyTowerRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLRLRLL ++ quarterCenturyTowerRects_RLLRLRLR

def quarterCenturyTowerRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRects_RLLRLLRR ++ quarterCenturyTowerRectNode_RRRRRRR

def quarterCenturyTowerRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  quarterCenturyTowerRectNode_RRRRRL ++ quarterCenturyTowerRectNode_RRRRRR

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

theorem quarterCenturyTower_symm_cov_ok :
    checkSymmBlocksCover 3571 quarterCenturyTowerAllSymmBlocks = true := by
  decide +kernel

theorem quarterCenturyTower_cov_ok :
    checkTileListCovers 3571 quarterCenturyTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
