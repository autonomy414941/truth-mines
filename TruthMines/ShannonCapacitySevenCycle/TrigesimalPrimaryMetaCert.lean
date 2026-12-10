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

def trigesimalPrimaryRects_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32)]

def trigesimalPrimaryRects_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 32, 32)]

def trigesimalPrimaryRects_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 64, 32)]

def trigesimalPrimaryRects_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 112, 96, 16)]

def trigesimalPrimaryRects_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 112, 16)]

def trigesimalPrimaryRects_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 140, 128, 16)]

def trigesimalPrimaryRects_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(140, 4, 128, 16), (0, 160, 144, 16)]

def trigesimalPrimaryRects_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 176, 160, 16)]

def trigesimalPrimaryRects_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 176, 16)]

def trigesimalPrimaryRects_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 112, 192, 64)]

def trigesimalPrimaryRects_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(112, 102, 192, 64)]

def trigesimalPrimaryRects_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(214, 42, 192, 64), (0, 320, 256, 64)]

def trigesimalPrimaryRects_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 383, 320, 64)]

def trigesimalPrimaryRects_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(383, 1, 320, 64)]

def trigesimalPrimaryRects_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 430, 384, 64)]

def trigesimalPrimaryRects_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(430, 18, 384, 64)]

def trigesimalPrimaryRects_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 448, 64)]

def trigesimalPrimaryRects_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 544, 512, 32)]

def trigesimalPrimaryRects_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 560, 544, 16)]

def trigesimalPrimaryRects_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 560, 16)]

def trigesimalPrimaryRects_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 608, 576, 32)]

def trigesimalPrimaryRects_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 573, 608, 32)]

def trigesimalPrimaryRects_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(573, 67, 608, 32)]

def trigesimalPrimaryRects_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 656, 640, 16)]

def trigesimalPrimaryRects_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 655, 656, 16)]

def trigesimalPrimaryRects_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(655, 17, 656, 16)]

def trigesimalPrimaryRects_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 678, 672, 16)]

def trigesimalPrimaryRects_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(678, 10, 672, 16), (0, 704, 688, 16)]

def trigesimalPrimaryRects_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 428, 704, 64)]

def trigesimalPrimaryRects_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(428, 292, 704, 64)]

def trigesimalPrimaryRects_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(720, 48, 704, 64)]

def trigesimalPrimaryRects_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 800, 768, 32)]

def trigesimalPrimaryRects_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 816, 800, 16)]

def trigesimalPrimaryRects_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 832, 816, 16)]

def trigesimalPrimaryRects_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 864, 832, 32)]

def trigesimalPrimaryRects_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 896, 864, 32)]

def trigesimalPrimaryRects_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 912, 896, 16)]

def trigesimalPrimaryRects_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 928, 912, 16)]

def trigesimalPrimaryRects_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 944, 928, 16)]

def trigesimalPrimaryRects_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 960, 944, 16)]

def trigesimalPrimaryRects_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 869, 960, 32)]

def trigesimalPrimaryRects_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(869, 123, 960, 32)]

def trigesimalPrimaryRects_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1000, 992, 8)]

def trigesimalPrimaryRects_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1008, 1000, 8)]

def trigesimalPrimaryRects_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 929, 1008, 16)]

def trigesimalPrimaryRects_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(929, 95, 1008, 16)]

def trigesimalPrimaryRects_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 884, 1024, 32)]

def trigesimalPrimaryRects_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(884, 172, 1024, 32)]

def trigesimalPrimaryRects_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 926, 1056, 32)]

def trigesimalPrimaryRects_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(926, 162, 1056, 32)]

def trigesimalPrimaryRects_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 703, 1088, 64)]

def trigesimalPrimaryRects_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(703, 188, 1088, 64)]

def trigesimalPrimaryRects_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(891, 161, 1088, 64)]

def trigesimalPrimaryRects_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1052, 100, 1088, 64)]

def trigesimalPrimaryRects_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 863, 1152, 32)]

def trigesimalPrimaryRects_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(863, 321, 1152, 32)]

def trigesimalPrimaryRects_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 993, 1184, 32)]

def trigesimalPrimaryRects_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(993, 223, 1184, 32), (0, 1229, 1216, 13)]

def trigesimalPrimaryRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLLR ++ trigesimalPrimaryRects_LLLLRL

def trigesimalPrimaryRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLLL ++ trigesimalPrimaryRectNode_LLLLR

def trigesimalPrimaryRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLLRR ++ trigesimalPrimaryRects_LLLRLL

def trigesimalPrimaryRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLRLR ++ trigesimalPrimaryRects_LLLRRL

def trigesimalPrimaryRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLLRL ++ trigesimalPrimaryRectNode_LLLRR

def trigesimalPrimaryRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLLL ++ trigesimalPrimaryRectNode_LLLR

def trigesimalPrimaryRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRLLL ++ trigesimalPrimaryRects_LLRLLR

def trigesimalPrimaryRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLLRRR ++ trigesimalPrimaryRectNode_LLRLR

def trigesimalPrimaryRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRLRL ++ trigesimalPrimaryRects_LLRLRR

def trigesimalPrimaryRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRRLL ++ trigesimalPrimaryRects_LLRRLR

def trigesimalPrimaryRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLRRL ++ trigesimalPrimaryRectNode_LLRRR

def trigesimalPrimaryRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLRL ++ trigesimalPrimaryRectNode_LLRR

def trigesimalPrimaryRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LLL ++ trigesimalPrimaryRectNode_LLR

def trigesimalPrimaryRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRRRR ++ trigesimalPrimaryRects_LRLLLL

def trigesimalPrimaryRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LLRRRL ++ trigesimalPrimaryRectNode_LRLLR

def trigesimalPrimaryRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLLLR ++ trigesimalPrimaryRects_LRLLRL

def trigesimalPrimaryRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLLRR ++ trigesimalPrimaryRects_LRLRLL

def trigesimalPrimaryRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRLRL ++ trigesimalPrimaryRectNode_LRLRR

def trigesimalPrimaryRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRLL ++ trigesimalPrimaryRectNode_LRLR

def trigesimalPrimaryRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLRLR ++ trigesimalPrimaryRects_LRLRRL

def trigesimalPrimaryRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRLRRR ++ trigesimalPrimaryRects_LRRLLL

def trigesimalPrimaryRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRRLL ++ trigesimalPrimaryRectNode_LRRLR

def trigesimalPrimaryRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRLLR ++ trigesimalPrimaryRects_LRRLRL

def trigesimalPrimaryRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRLRR ++ trigesimalPrimaryRects_LRRRLL

def trigesimalPrimaryRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRRRL ++ trigesimalPrimaryRectNode_LRRRR

def trigesimalPrimaryRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRRL ++ trigesimalPrimaryRectNode_LRRR

def trigesimalPrimaryRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LRL ++ trigesimalPrimaryRectNode_LRR

def trigesimalPrimaryRectNode_L : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_LL ++ trigesimalPrimaryRectNode_LR

def trigesimalPrimaryRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRRRL ++ trigesimalPrimaryRects_LRRRRR

def trigesimalPrimaryRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_LRRRLR ++ trigesimalPrimaryRectNode_RLLLR

def trigesimalPrimaryRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLLLL ++ trigesimalPrimaryRects_RLLLLR

def trigesimalPrimaryRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLLRL ++ trigesimalPrimaryRects_RLLLRR

def trigesimalPrimaryRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLLRL ++ trigesimalPrimaryRectNode_RLLRR

def trigesimalPrimaryRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLLL ++ trigesimalPrimaryRectNode_RLLR

def trigesimalPrimaryRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLRLR ++ trigesimalPrimaryRects_RLLRRL

def trigesimalPrimaryRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLRLL ++ trigesimalPrimaryRectNode_RLRLR

def trigesimalPrimaryRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLLRRR ++ trigesimalPrimaryRects_RLRLLL

def trigesimalPrimaryRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRLLR ++ trigesimalPrimaryRects_RLRLRL

def trigesimalPrimaryRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLRRL ++ trigesimalPrimaryRectNode_RLRRR

def trigesimalPrimaryRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLRL ++ trigesimalPrimaryRectNode_RLRR

def trigesimalPrimaryRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RLL ++ trigesimalPrimaryRectNode_RLR

def trigesimalPrimaryRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRRLL ++ trigesimalPrimaryRects_RLRRLR

def trigesimalPrimaryRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRLRR ++ trigesimalPrimaryRectNode_RRLLR

def trigesimalPrimaryRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RLRRRL ++ trigesimalPrimaryRects_RLRRRR

def trigesimalPrimaryRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRLLLL ++ trigesimalPrimaryRects_RRLLLR

def trigesimalPrimaryRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRLRL ++ trigesimalPrimaryRectNode_RRLRR

def trigesimalPrimaryRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRLL ++ trigesimalPrimaryRectNode_RRLR

def trigesimalPrimaryRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRLLRL ++ trigesimalPrimaryRects_RRLLRR

def trigesimalPrimaryRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRLRLL ++ trigesimalPrimaryRects_RRLRLR

def trigesimalPrimaryRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRectNode_RRRLL ++ trigesimalPrimaryRectNode_RRRLR

def trigesimalPrimaryRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRLRRL ++ trigesimalPrimaryRects_RRLRRR

def trigesimalPrimaryRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalPrimaryRects_RRRLLL ++ trigesimalPrimaryRects_RRRLLR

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

theorem trigesimalPrimary_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem trigesimalPrimary_symm_cov_ok :
    checkSymmBlocksCover 1229 trigesimalPrimaryAllSymmBlocks = true := by
  decide +kernel

theorem trigesimalPrimary_cov_ok :
    checkTileListCovers 1229 trigesimalPrimaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
