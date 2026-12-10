import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.QuarticPowerData
import TruthMines.ShannonCapacitySevenCycle.TriplePowerData
import TruthMines.ShannonCapacitySevenCycle.UnitLetterData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def quarticPowerSizeChunks : List (Nat × Nat) := [(0, 257)]

def quarticPowerSymmBlocks_Root : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def quarticPowerAllSymmBlocks : List (Nat × Nat) := quarticPowerSymmBlocks_Root

def quarticPowerRects_LLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 0, 64), (0, 96, 64, 32)]

def quarticPowerRects_LLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 128, 96, 32)]

def quarticPowerRects_LRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 128, 32)]

def quarticPowerRects_LRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 160, 32)]

def quarticPowerRects_RLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 256, 192, 64), (0, 257, 256, 1)]

def quarticPowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  quarticPowerRects_LLL ++ quarticPowerRects_LLR

def quarticPowerRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  quarticPowerRects_LRR ++ quarticPowerRects_RLL

def quarticPowerRectNode_R : List (Nat × Nat × Nat × Nat) :=
  quarticPowerRects_LRL ++ quarticPowerRectNode_RR

def quarticPowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  quarticPowerRectNode_L ++ quarticPowerRectNode_R

theorem quarticPower_sz_cov_ok :
    checkRangeCovers 257 0 quarticPowerSizeChunks = true := by
  decide +kernel

theorem quarticPower_sz_batch_ok :
    checkProductSizesBatch 479 12 257 triplePowerSizes unitLetterSizes
      quarticPowerSizes quarticPowerRowsPacked quarticPowerSizeChunks = true := by
  decide +kernel

theorem quarticPower_rpacked_ok :
    checkRPackedSound 12 unitLetterSepRPacked unitLetterSepByA = true := by
  decide +kernel

theorem quarticPower_symm_cov_ok :
    checkSymmBlocksCover 257 quarticPowerAllSymmBlocks = true := by
  decide +kernel

theorem quarticPower_cov_ok :
    checkTileListCovers 257 quarticPowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
