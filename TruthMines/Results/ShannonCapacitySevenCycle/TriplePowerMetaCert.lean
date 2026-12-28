module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.PairPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.TriplePowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def triplePowerSizeChunks : List (Nat × Nat) := [(0, 479)]

def triplePowerSymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def triplePowerAllSymmBlocks : List (Nat × Nat) :=
  triplePowerSymmBlocks_Alpha

def triplePowerTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32), (0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32), (0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32), (0, 416, 384, 32), (0, 448, 416, 32), (0, 479, 448, 31)]

def triplePowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  triplePowerTileRects_Alpha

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
