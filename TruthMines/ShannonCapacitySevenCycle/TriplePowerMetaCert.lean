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

def triplePowerRects_LL : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 0, 64), (0, 128, 64, 64)]

def triplePowerRects_LR : List (Nat × Nat × Nat × Nat) :=
  [(0, 192, 128, 64), (0, 256, 192, 64)]

def triplePowerRects_RL : List (Nat × Nat × Nat × Nat) :=
  [(0, 320, 256, 64), (0, 384, 320, 64)]

def triplePowerRects_RR : List (Nat × Nat × Nat × Nat) :=
  [(0, 448, 384, 64), (0, 479, 448, 31)]

def triplePowerRectNode_L : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_LL ++ triplePowerRects_LR

def triplePowerRectNode_R : List (Nat × Nat × Nat × Nat) :=
  triplePowerRects_RL ++ triplePowerRects_RR

def triplePowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  triplePowerRectNode_L ++ triplePowerRectNode_R

theorem triplePower_sz_cov_ok :
    checkRangeCovers 479 0 triplePowerSizeChunks = true := by
  decide +kernel

theorem triplePower_sz_batch_ok :
    checkProductSizesBatch 110 12 479 pairPowerSizes unitLetterSizes
      triplePowerSizes triplePowerRowsPacked triplePowerSizeChunks = true := by
  decide +kernel

theorem triplePower_rpacked_ok :
    checkRPackedSound 12 unitLetterSepRPacked unitLetterSepByA = true := by
  decide +kernel

theorem triplePower_symm_cov_ok :
    checkSymmBlocksCover 479 triplePowerAllSymmBlocks = true := by
  decide +kernel

theorem triplePower_cov_ok :
    checkTileListCovers 479 triplePowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
