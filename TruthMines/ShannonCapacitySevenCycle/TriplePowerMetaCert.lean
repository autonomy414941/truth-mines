import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PairPowerData
import TruthMines.ShannonCapacitySevenCycle.TriplePowerData
import TruthMines.ShannonCapacitySevenCycle.UnitLetterData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def triplePowerSizeChunks : List (Nat × Nat) := [(0, 479)]

def triplePowerSymmBlocks_Root : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def triplePowerAllSymmBlocks : List (Nat × Nat) := triplePowerSymmBlocks_Root

def triplePowerRects_LLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32)]

def triplePowerRects_LLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 32, 32)]

def triplePowerRects_LLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 64, 32), (0, 128, 96, 32)]

def triplePowerRects_LLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32), (0, 192, 160, 32)]

def triplePowerRects_LRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 224, 192, 32), (0, 256, 224, 32)]

def triplePowerRects_LRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 288, 256, 32)]

def triplePowerRects_LRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 288, 32), (0, 352, 320, 32)]

def triplePowerRects_LRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 384, 352, 32)]

def triplePowerRects_RLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 416, 384, 32)]

def triplePowerRects_RLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 416, 32)]

def triplePowerRects_RLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 479, 448, 31)]

def triplePowerRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_LLLL ++ triplePowerRects_LLLR

def triplePowerRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_LLRR ++ triplePowerRects_LRLL

def triplePowerRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_LLRL ++ triplePowerRectNode_LRR

def triplePowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  triplePowerRectNode_LL ++ triplePowerRectNode_LR

def triplePowerRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_LRRL ++ triplePowerRects_LRRR

def triplePowerRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_LRLR ++ triplePowerRectNode_RLR

def triplePowerRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_RLLR ++ triplePowerRects_RLRL

def triplePowerRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_RLLL ++ triplePowerRectNode_RRR

def triplePowerRectNode_R : List (Nat × Nat × Nat × Nat) :=
  triplePowerRectNode_RL ++ triplePowerRectNode_RR

def triplePowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  triplePowerRectNode_L ++ triplePowerRectNode_R

theorem triplePower_sz_cov_ok :
    checkRangeCovers 479 0 triplePowerSizeChunks = true := by
  decide +kernel

theorem triplePower_sz_batch_ok :
    checkProductSizesBatch 110 12 479 pairPowerSizes unitLetterSizes
      triplePowerSizes triplePowerRowsPacked triplePowerSizeChunks = true := by
  decide +kernel

theorem triplePower_symm_cov_ok :
    checkSymmBlocksCover 479 triplePowerAllSymmBlocks = true := by
  decide +kernel

theorem triplePower_cov_ok :
    checkTileListCovers 479 triplePowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
