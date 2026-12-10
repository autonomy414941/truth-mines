import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarterCenturyTowerData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def trigesimalPrimarySizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 205)]

def trigesimalPrimarySymmBlocks_LLL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def trigesimalPrimarySymmBlocks_LLR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def trigesimalPrimarySymmBlocks_LRL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def trigesimalPrimarySymmBlocks_LRR : List (Nat × Nat) :=
  [(3, 3), (4, 0), (4, 1)]

def trigesimalPrimarySymmBlocks_RLL : List (Nat × Nat) :=
  [(4, 2), (4, 3), (4, 4)]

def trigesimalPrimarySymmNodeBlocks_L : List (Nat × Nat) :=
  trigesimalPrimarySymmBlocks_LLL ++ trigesimalPrimarySymmBlocks_LLR

def trigesimalPrimarySymmNodeBlocks_RR : List (Nat × Nat) :=
  trigesimalPrimarySymmBlocks_LRR ++ trigesimalPrimarySymmBlocks_RLL

def trigesimalPrimarySymmNodeBlocks_R : List (Nat × Nat) :=
  trigesimalPrimarySymmBlocks_LRL ++ trigesimalPrimarySymmNodeBlocks_RR

def trigesimalPrimaryAllSymmBlocks : List (Nat × Nat) :=
  trigesimalPrimarySymmNodeBlocks_L ++ trigesimalPrimarySymmNodeBlocks_R

def trigesimalPrimaryRects_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16)]

def trigesimalPrimaryRects_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 16, 16)]

def trigesimalPrimaryRects_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 48, 32, 16)]

def trigesimalPrimaryRects_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 48, 16), (0, 80, 64, 16)]

def trigesimalPrimaryRects_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 80, 16)]

def trigesimalPrimaryRects_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 95, 96, 32)]

def trigesimalPrimaryRects_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(95, 33, 96, 32)]

def trigesimalPrimaryRects_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 89, 128, 16)]

def trigesimalPrimaryRects_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(89, 51, 128, 16)]

def trigesimalPrimaryRects_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(140, 4, 128, 16)]

def trigesimalPrimaryRects_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 150, 144, 16)]

def trigesimalPrimaryRects_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(150, 10, 144, 16)]

def trigesimalPrimaryRects_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 176, 160, 16)]

def trigesimalPrimaryRects_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 184, 176, 8)]

def trigesimalPrimaryRects_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 184, 8)]

def trigesimalPrimaryRects_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 208, 192, 16)]

def trigesimalPrimaryRects_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 177, 208, 16)]

def trigesimalPrimaryRects_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(177, 47, 208, 16)]

def trigesimalPrimaryRects_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 224, 32)]

def trigesimalPrimaryRects_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(128, 128, 224, 32)]

def trigesimalPrimaryRects_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 288, 256, 32), (0, 320, 288, 32)]

def trigesimalPrimaryRects_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 352, 320, 32)]

def trigesimalPrimaryRects_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 375, 352, 32)]

def trigesimalPrimaryRects_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(375, 9, 352, 32)]

def trigesimalPrimaryRects_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 416, 384, 32)]

def trigesimalPrimaryRects_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 432, 416, 16)]

def trigesimalPrimaryRects_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 432, 16), (0, 480, 448, 32)]

def trigesimalPrimaryRects_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 510, 480, 32)]

def trigesimalPrimaryRects_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(510, 2, 480, 32)]

def trigesimalPrimaryRects_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 488, 512, 32)]

def trigesimalPrimaryRects_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(488, 56, 512, 32)]

def trigesimalPrimaryRects_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 473, 544, 32)]

def trigesimalPrimaryRects_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(473, 103, 544, 32)]

def trigesimalPrimaryRects_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 526, 576, 32)]

def trigesimalPrimaryRects_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(526, 82, 576, 32)]

def trigesimalPrimaryRects_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 486, 608, 32)]

def trigesimalPrimaryRects_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(486, 100, 608, 32)]

def trigesimalPrimaryRects_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(586, 54, 608, 32)]

def trigesimalPrimaryRects_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 523, 640, 16)]

def trigesimalPrimaryRects_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(523, 133, 640, 16)]

def trigesimalPrimaryRects_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 545, 656, 16)]

def trigesimalPrimaryRects_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(545, 115, 656, 16)]

def trigesimalPrimaryRects_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(660, 12, 656, 16)]

def trigesimalPrimaryRects_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 541, 672, 16)]

def trigesimalPrimaryRects_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(541, 147, 672, 16)]

def trigesimalPrimaryRects_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 688, 16)]

def trigesimalPrimaryRects_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 720, 704, 16)]

def trigesimalPrimaryRects_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 736, 720, 16)]

def trigesimalPrimaryRects_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 744, 736, 8)]

def trigesimalPrimaryRects_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 752, 744, 8)]

def trigesimalPrimaryRects_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 720, 752, 8)]

def trigesimalPrimaryRects_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(720, 40, 752, 8)]

def trigesimalPrimaryRects_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 760, 8)]

def trigesimalPrimaryRects_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 501, 768, 32)]

def trigesimalPrimaryRects_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(501, 299, 768, 32)]

def trigesimalPrimaryRects_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 740, 800, 16)]

def trigesimalPrimaryRects_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(740, 76, 800, 16)]

def trigesimalPrimaryRects_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 723, 816, 16)]

def trigesimalPrimaryRects_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(723, 109, 816, 16)]

def trigesimalPrimaryRects_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 848, 832, 16)]

def trigesimalPrimaryRects_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 864, 848, 16)]

def trigesimalPrimaryRects_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 864, 864, 32)]

def trigesimalPrimaryRects_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(864, 32, 864, 32)]

def trigesimalPrimaryRects_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 887, 896, 16)]

def trigesimalPrimaryRects_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(887, 25, 896, 16)]

def trigesimalPrimaryRects_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 832, 912, 16)]

def trigesimalPrimaryRects_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(832, 96, 912, 16)]

def trigesimalPrimaryRects_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 833, 928, 16)]

def trigesimalPrimaryRects_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(833, 111, 928, 16)]

def trigesimalPrimaryRects_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 952, 944, 8)]

def trigesimalPrimaryRects_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 952, 8)]

def trigesimalPrimaryRects_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 976, 960, 16)]

def trigesimalPrimaryRects_RLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 823, 976, 16)]

def trigesimalPrimaryRects_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(823, 157, 976, 16)]

def trigesimalPrimaryRects_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(980, 12, 976, 16)]

def trigesimalPrimaryRects_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 787, 992, 16)]

def trigesimalPrimaryRects_RLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(787, 172, 992, 16)]

def trigesimalPrimaryRects_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(959, 49, 992, 16)]

def trigesimalPrimaryRects_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 809, 1008, 16)]

def trigesimalPrimaryRects_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(809, 129, 1008, 16)]

def trigesimalPrimaryRects_RLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(938, 86, 1008, 16)]

def trigesimalPrimaryRects_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 936, 1024, 16)]

def trigesimalPrimaryRects_RLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(936, 104, 1024, 16)]

def trigesimalPrimaryRects_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 856, 1040, 16)]

def trigesimalPrimaryRects_RLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(856, 200, 1040, 16)]

def trigesimalPrimaryRects_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 693, 1056, 32)]

def trigesimalPrimaryRects_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(693, 272, 1056, 32)]

def trigesimalPrimaryRects_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(965, 123, 1056, 32)]

def trigesimalPrimaryRects_RLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 471, 1088, 32)]

def trigesimalPrimaryRects_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(471, 361, 1088, 32)]

def trigesimalPrimaryRects_RLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(832, 217, 1088, 32)]

def trigesimalPrimaryRects_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1049, 71, 1088, 32)]

def trigesimalPrimaryRects_RLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 707, 1120, 32)]

def trigesimalPrimaryRects_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(707, 177, 1120, 32)]

def trigesimalPrimaryRects_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(884, 150, 1120, 32)]

def trigesimalPrimaryRects_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1034, 118, 1120, 32)]

def trigesimalPrimaryRects_RRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 709, 1152, 32)]

def trigesimalPrimaryRects_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(709, 189, 1152, 32)]

def trigesimalPrimaryRects_RRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(898, 152, 1152, 32)]

def trigesimalPrimaryRects_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1050, 134, 1152, 32)]

def trigesimalPrimaryRects_RRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 685, 1184, 32)]

def trigesimalPrimaryRects_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(685, 367, 1184, 32)]

def trigesimalPrimaryRects_RRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1052, 164, 1184, 32), (0, 1229, 1216, 13)]

def trigesimalPrimaryRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLLLR ++ trigesimalPrimaryRects_LLLLLRL

def trigesimalPrimaryRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLLLL ++ trigesimalPrimaryRectNode_LLLLLR

def trigesimalPrimaryRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLRLL ++ trigesimalPrimaryRects_LLLLRLR

def trigesimalPrimaryRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLLRR ++ trigesimalPrimaryRectNode_LLLLRR

def trigesimalPrimaryRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLLLL ++ trigesimalPrimaryRectNode_LLLLR

def trigesimalPrimaryRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLRRR ++ trigesimalPrimaryRects_LLLRLLL

def trigesimalPrimaryRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLRRL ++ trigesimalPrimaryRectNode_LLLRLR

def trigesimalPrimaryRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLRLRL ++ trigesimalPrimaryRects_LLLRLRR

def trigesimalPrimaryRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLRLLR ++ trigesimalPrimaryRectNode_LLLRRR

def trigesimalPrimaryRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLLRL ++ trigesimalPrimaryRectNode_LLLRR

def trigesimalPrimaryRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLLL ++ trigesimalPrimaryRectNode_LLLR

def trigesimalPrimaryRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLRRLR ++ trigesimalPrimaryRects_LLLRRRL

def trigesimalPrimaryRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLRRLL ++ trigesimalPrimaryRectNode_LLRLLR

def trigesimalPrimaryRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRLLLL ++ trigesimalPrimaryRects_LLRLLLR

def trigesimalPrimaryRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLRRRR ++ trigesimalPrimaryRectNode_LLRLRR

def trigesimalPrimaryRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLRLL ++ trigesimalPrimaryRectNode_LLRLR

def trigesimalPrimaryRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRLLRR ++ trigesimalPrimaryRects_LLRLRLL

def trigesimalPrimaryRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRLLRL ++ trigesimalPrimaryRectNode_LLRRLR

def trigesimalPrimaryRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRLRLR ++ trigesimalPrimaryRects_LLRLRRL

def trigesimalPrimaryRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRLRRR ++ trigesimalPrimaryRects_LLRRLLL

def trigesimalPrimaryRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLRRRL ++ trigesimalPrimaryRectNode_LLRRRR

def trigesimalPrimaryRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLRRL ++ trigesimalPrimaryRectNode_LLRRR

def trigesimalPrimaryRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLRL ++ trigesimalPrimaryRectNode_LLRR

def trigesimalPrimaryRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLL ++ trigesimalPrimaryRectNode_LLR

def trigesimalPrimaryRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRRLRL ++ trigesimalPrimaryRects_LLRRLRR

def trigesimalPrimaryRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRRLLR ++ trigesimalPrimaryRectNode_LRLLLR

def trigesimalPrimaryRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRRRLR ++ trigesimalPrimaryRects_LLRRRRL

def trigesimalPrimaryRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRRRLL ++ trigesimalPrimaryRectNode_LRLLRR

def trigesimalPrimaryRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRLLL ++ trigesimalPrimaryRectNode_LRLLR

def trigesimalPrimaryRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLLLLL ++ trigesimalPrimaryRects_LRLLLLR

def trigesimalPrimaryRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRRRRR ++ trigesimalPrimaryRectNode_LRLRLR

def trigesimalPrimaryRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLLLRL ++ trigesimalPrimaryRects_LRLLLRR

def trigesimalPrimaryRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLLRLL ++ trigesimalPrimaryRects_LRLLRLR

def trigesimalPrimaryRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRLRRL ++ trigesimalPrimaryRectNode_LRLRRR

def trigesimalPrimaryRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRLRL ++ trigesimalPrimaryRectNode_LRLRR

def trigesimalPrimaryRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRLL ++ trigesimalPrimaryRectNode_LRLR

def trigesimalPrimaryRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLLRRR ++ trigesimalPrimaryRects_LRLRLLL

def trigesimalPrimaryRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLLRRL ++ trigesimalPrimaryRectNode_LRRLLR

def trigesimalPrimaryRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLRLRL ++ trigesimalPrimaryRects_LRLRLRR

def trigesimalPrimaryRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLRLLR ++ trigesimalPrimaryRectNode_LRRLRR

def trigesimalPrimaryRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRRLL ++ trigesimalPrimaryRectNode_LRRLR

def trigesimalPrimaryRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLRRLR ++ trigesimalPrimaryRects_LRLRRRL

def trigesimalPrimaryRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLRRLL ++ trigesimalPrimaryRectNode_LRRRLR

def trigesimalPrimaryRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLRRRR ++ trigesimalPrimaryRects_LRRLLLL

def trigesimalPrimaryRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRLLLR ++ trigesimalPrimaryRects_LRRLLRL

def trigesimalPrimaryRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRRRRL ++ trigesimalPrimaryRectNode_LRRRRR

def trigesimalPrimaryRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRRRL ++ trigesimalPrimaryRectNode_LRRRR

def trigesimalPrimaryRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRRL ++ trigesimalPrimaryRectNode_LRRR

def trigesimalPrimaryRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRL ++ trigesimalPrimaryRectNode_LRR

def trigesimalPrimaryRectNode_L : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LL ++ trigesimalPrimaryRectNode_LR

def trigesimalPrimaryRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRLRLL ++ trigesimalPrimaryRects_LRRLRLR

def trigesimalPrimaryRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRLLRR ++ trigesimalPrimaryRectNode_RLLLLR

def trigesimalPrimaryRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRLRRR ++ trigesimalPrimaryRects_LRRRLLL

def trigesimalPrimaryRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRLRRL ++ trigesimalPrimaryRectNode_RLLLRR

def trigesimalPrimaryRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLLLL ++ trigesimalPrimaryRectNode_RLLLR

def trigesimalPrimaryRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRRLRL ++ trigesimalPrimaryRects_LRRRLRR

def trigesimalPrimaryRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRRLLR ++ trigesimalPrimaryRectNode_RLLRLR

def trigesimalPrimaryRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRRRLL ++ trigesimalPrimaryRects_LRRRRLR

def trigesimalPrimaryRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRRRRL ++ trigesimalPrimaryRects_LRRRRRR

def trigesimalPrimaryRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLLRRL ++ trigesimalPrimaryRectNode_RLLRRR

def trigesimalPrimaryRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLLRL ++ trigesimalPrimaryRectNode_RLLRR

def trigesimalPrimaryRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLLL ++ trigesimalPrimaryRectNode_RLLR

def trigesimalPrimaryRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLLLLR ++ trigesimalPrimaryRects_RLLLLRL

def trigesimalPrimaryRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLLLLL ++ trigesimalPrimaryRectNode_RLRLLR

def trigesimalPrimaryRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLLRLL ++ trigesimalPrimaryRects_RLLLRLR

def trigesimalPrimaryRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLLLRR ++ trigesimalPrimaryRectNode_RLRLRR

def trigesimalPrimaryRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLRLL ++ trigesimalPrimaryRectNode_RLRLR

def trigesimalPrimaryRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLLRRR ++ trigesimalPrimaryRects_RLLRLLL

def trigesimalPrimaryRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLLRRL ++ trigesimalPrimaryRectNode_RLRRLR

def trigesimalPrimaryRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLRLLR ++ trigesimalPrimaryRects_RLLRLRL

def trigesimalPrimaryRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLRLRR ++ trigesimalPrimaryRects_RLLRRLL

def trigesimalPrimaryRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLRRRL ++ trigesimalPrimaryRectNode_RLRRRR

def trigesimalPrimaryRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLRRL ++ trigesimalPrimaryRectNode_RLRRR

def trigesimalPrimaryRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLRL ++ trigesimalPrimaryRectNode_RLRR

def trigesimalPrimaryRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLL ++ trigesimalPrimaryRectNode_RLR

def trigesimalPrimaryRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLRRRL ++ trigesimalPrimaryRects_RLLRRRR

def trigesimalPrimaryRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLRRLR ++ trigesimalPrimaryRectNode_RRLLLR

def trigesimalPrimaryRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRLLLR ++ trigesimalPrimaryRects_RLRLLRL

def trigesimalPrimaryRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRLLLL ++ trigesimalPrimaryRectNode_RRLLRR

def trigesimalPrimaryRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRLLL ++ trigesimalPrimaryRectNode_RRLLR

def trigesimalPrimaryRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRLRLL ++ trigesimalPrimaryRects_RLRLRLR

def trigesimalPrimaryRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRLLRR ++ trigesimalPrimaryRectNode_RRLRLR

def trigesimalPrimaryRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRLRRL ++ trigesimalPrimaryRects_RLRLRRR

def trigesimalPrimaryRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRRLLL ++ trigesimalPrimaryRects_RLRRLLR

def trigesimalPrimaryRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRLRRL ++ trigesimalPrimaryRectNode_RRLRRR

def trigesimalPrimaryRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRLRL ++ trigesimalPrimaryRectNode_RRLRR

def trigesimalPrimaryRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRLL ++ trigesimalPrimaryRectNode_RRLR

def trigesimalPrimaryRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRRLRR ++ trigesimalPrimaryRects_RLRRRLL

def trigesimalPrimaryRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRRLRL ++ trigesimalPrimaryRectNode_RRRLLR

def trigesimalPrimaryRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRRRRL ++ trigesimalPrimaryRects_RLRRRRR

def trigesimalPrimaryRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRRRLR ++ trigesimalPrimaryRectNode_RRRLRR

def trigesimalPrimaryRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRRLL ++ trigesimalPrimaryRectNode_RRRLR

def trigesimalPrimaryRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRLLLLR ++ trigesimalPrimaryRects_RRLLLRL

def trigesimalPrimaryRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRLLLLL ++ trigesimalPrimaryRectNode_RRRRLR

def trigesimalPrimaryRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRLLLRR ++ trigesimalPrimaryRects_RRLLRLL

def trigesimalPrimaryRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRLLRLR ++ trigesimalPrimaryRects_RRLLRRL

def trigesimalPrimaryRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRRRRL ++ trigesimalPrimaryRectNode_RRRRRR

def trigesimalPrimaryRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRRRL ++ trigesimalPrimaryRectNode_RRRRR

def trigesimalPrimaryRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRRL ++ trigesimalPrimaryRectNode_RRRR

def trigesimalPrimaryRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRL ++ trigesimalPrimaryRectNode_RRR

def trigesimalPrimaryRectNode_R : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RL ++ trigesimalPrimaryRectNode_RR

def trigesimalPrimaryAllTileRects : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_L ++ trigesimalPrimaryRectNode_R

theorem trigesimalPrimary_sz_cov_ok :
    checkRangeCovers 1229 0 trigesimalPrimarySizeChunks = true := by
  decide +kernel

theorem trigesimalPrimary_sz_batch_ok :
    checkProductSizesBatch 3571 107 1229 quarterCenturyTowerSizes quinticPowerSizes
      trigesimalPrimarySizes trigesimalPrimaryRowsPacked trigesimalPrimarySizeChunks = true := by
  decide +kernel

theorem trigesimalPrimary_symm_cov_ok :
    checkSymmBlocksCover 1229 trigesimalPrimaryAllSymmBlocks = true := by
  decide +kernel

theorem trigesimalPrimary_cov_ok :
    checkTileListCovers 1229 trigesimalPrimaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
