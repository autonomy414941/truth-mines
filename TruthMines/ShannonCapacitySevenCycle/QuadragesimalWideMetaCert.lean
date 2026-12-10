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

def quadragesimalWideRects_LLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16)]

def quadragesimalWideRects_LLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 16, 16)]

def quadragesimalWideRects_LLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 36, 32, 4)]

def quadragesimalWideRects_LLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 40, 36, 4)]

def quadragesimalWideRects_LRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 44, 40, 4)]

def quadragesimalWideRects_LRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 48, 44, 4)]

def quadragesimalWideRects_LRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 48, 16), (0, 128, 64, 64), (0, 192, 128, 64), (0, 256, 192, 64)]

def quadragesimalWideRects_LRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 256, 64), (0, 384, 320, 64)]

def quadragesimalWideRects_RLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 384, 64), (0, 512, 448, 64)]

def quadragesimalWideRects_RLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 576, 512, 64), (0, 640, 576, 64)]

def quadragesimalWideRects_RLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 704, 640, 64)]

def quadragesimalWideRects_RLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 768, 704, 64)]

def quadragesimalWideRects_RRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 818, 768, 50)]

def quadragesimalWideRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LLLR ++ quadragesimalWideRects_LLRL

def quadragesimalWideRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LLLL ++ quadragesimalWideRectNode_LLR

def quadragesimalWideRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LRLL ++ quadragesimalWideRects_LRLR

def quadragesimalWideRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LLRR ++ quadragesimalWideRectNode_LRR

def quadragesimalWideRectNode_L : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRectNode_LL ++ quadragesimalWideRectNode_LR

def quadragesimalWideRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LRRR ++ quadragesimalWideRects_RLLL

def quadragesimalWideRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_LRRL ++ quadragesimalWideRectNode_RLR

def quadragesimalWideRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_RLLR ++ quadragesimalWideRects_RLRL

def quadragesimalWideRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  quadragesimalWideRects_RLRR ++ quadragesimalWideRects_RRLL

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

theorem quadragesimalWide_rpacked_ok :
    checkRPackedSound 107 quinticPowerSepRPacked quinticPowerSepByA = true := by
  decide +kernel

theorem quadragesimalWide_symm_cov_ok :
    checkSymmBlocksCover 818 quadragesimalWideAllSymmBlocks = true := by
  decide +kernel

theorem quadragesimalWide_cov_ok :
    checkTileListCovers 818 quadragesimalWideAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
