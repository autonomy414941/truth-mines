import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalWideData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def quadragesimalWideSizeChunks : List (Nat × Nat) := [(0, 512), (512, 306)]

def quadragesimalWideSymmBlocks_LL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def quadragesimalWideSymmBlocks_LR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def quadragesimalWideSymmBlocks_RL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def quadragesimalWideSymmBlocks_RR : List (Nat × Nat) :=
  [(3, 3)]

def quadragesimalWideSymmNodeBlocks_L : List (Nat × Nat) :=
  quadragesimalWideSymmBlocks_LL ++ quadragesimalWideSymmBlocks_LR

def quadragesimalWideSymmNodeBlocks_R : List (Nat × Nat) :=
  quadragesimalWideSymmBlocks_RL ++ quadragesimalWideSymmBlocks_RR

def quadragesimalWideAllSymmBlocks : List (Nat × Nat) :=
  quadragesimalWideSymmNodeBlocks_L ++ quadragesimalWideSymmNodeBlocks_R

def quadragesimalWideRects_LLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16)]

def quadragesimalWideRects_LLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 19, 16, 16)]

def quadragesimalWideRects_LLLRL : List (Nat × Nat × Nat × Nat) :=
  [(19, 13, 16, 16)]

def quadragesimalWideRects_LLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 36, 32, 4)]

def quadragesimalWideRects_LLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 38, 36, 2)]

def quadragesimalWideRects_LLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 38, 2)]

def quadragesimalWideRects_LLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 44, 40, 4)]

def quadragesimalWideRects_LLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 46, 44, 2)]

def quadragesimalWideRects_LRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 48, 46, 2)]

def quadragesimalWideRects_LRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 48, 16), (0, 96, 64, 32), (0, 128, 96, 32)]

def quadragesimalWideRects_LRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32), (0, 288, 256, 32)]

def quadragesimalWideRects_LRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 288, 32), (0, 352, 320, 32)]

def quadragesimalWideRects_LRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 352, 32), (0, 416, 384, 32)]

def quadragesimalWideRects_LRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 416, 32), (0, 480, 448, 32)]

def quadragesimalWideRects_LRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 512, 480, 32), (0, 544, 512, 32)]

def quadragesimalWideRects_LRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 544, 32), (0, 608, 576, 32)]

def quadragesimalWideRects_RLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 640, 608, 32), (0, 672, 640, 32)]

def quadragesimalWideRects_RLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 672, 32)]

def quadragesimalWideRects_RLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 736, 704, 32)]

def quadragesimalWideRects_RLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 736, 32)]

def quadragesimalWideRects_RLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 800, 768, 32), (0, 818, 800, 18)]

def quadragesimalWideRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LLLLL ++ quadragesimalWideRects_LLLLR

def quadragesimalWideRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LLLRR ++ quadragesimalWideRects_LLRLL

def quadragesimalWideRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LLLRL ++ quadragesimalWideRectNode_LLRR

def quadragesimalWideRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRectNode_LLL ++ quadragesimalWideRectNode_LLR

def quadragesimalWideRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LLRLR ++ quadragesimalWideRects_LLRRL

def quadragesimalWideRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LRLLL ++ quadragesimalWideRects_LRLLR

def quadragesimalWideRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LLRRR ++ quadragesimalWideRectNode_LRRR

def quadragesimalWideRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRectNode_LRL ++ quadragesimalWideRectNode_LRR

def quadragesimalWideRectNode_L : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRectNode_LL ++ quadragesimalWideRectNode_LR

def quadragesimalWideRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LRLRL ++ quadragesimalWideRects_LRLRR

def quadragesimalWideRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LRRLR ++ quadragesimalWideRects_LRRRL

def quadragesimalWideRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LRRLL ++ quadragesimalWideRectNode_RLRR

def quadragesimalWideRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRectNode_RLL ++ quadragesimalWideRectNode_RLR

def quadragesimalWideRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_RLLLL ++ quadragesimalWideRects_RLLLR

def quadragesimalWideRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LRRRR ++ quadragesimalWideRectNode_RRLR

def quadragesimalWideRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_RLLRR ++ quadragesimalWideRects_RLRLL

def quadragesimalWideRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_RLLRL ++ quadragesimalWideRectNode_RRRR

def quadragesimalWideRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRectNode_RRL ++ quadragesimalWideRectNode_RRR

def quadragesimalWideRectNode_R : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRectNode_RL ++ quadragesimalWideRectNode_RR

def quadragesimalWideAllTileRects : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRectNode_L ++ quadragesimalWideRectNode_R

theorem quadragesimalWide_sz_cov_ok :
    checkRangeCovers 818 0 quadragesimalWideSizeChunks = true := by
  decide +kernel

theorem quadragesimalWide_sz_batch_ok :
    checkProductSizesBatch 386 107 818 midThirtyFiveTowerSizes quinticPowerSizes
      quadragesimalWideSizes quadragesimalWideRowsPacked quadragesimalWideSizeChunks = true := by
  decide +kernel

theorem quadragesimalWide_symm_cov_ok :
    checkSymmBlocksCover 818 quadragesimalWideAllSymmBlocks = true := by
  decide +kernel

theorem quadragesimalWide_cov_ok :
    checkTileListCovers 818 quadragesimalWideAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
