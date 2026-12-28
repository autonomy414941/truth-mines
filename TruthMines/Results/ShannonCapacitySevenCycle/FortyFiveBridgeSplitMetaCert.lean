module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveBridgeSplitData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def fortyFiveBridgeSplitSizeChunks : List (Nat × Nat) := [(0, 76)]

def fortyFiveBridgeSplitSymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0)]

def fortyFiveBridgeSplitAllSymmBlocks : List (Nat × Nat) :=
  fortyFiveBridgeSplitSymmBlocks_Alpha

def fortyFiveBridgeSplitTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 8, 0, 8), (0, 16, 8, 8), (0, 24, 16, 8), (0, 28, 24, 4), (0, 29, 28, 1), (0, 30, 29, 1), (0, 31, 30, 1), (0, 31, 31, 1), (31, 1, 31, 1), (0, 31, 32, 1), (31, 2, 32, 1), (0, 34, 33, 1), (0, 32, 34, 1), (32, 3, 34, 1), (0, 36, 35, 1), (0, 37, 36, 1), (0, 38, 37, 1), (0, 31, 38, 1), (31, 7, 38, 1), (38, 1, 38, 1), (0, 33, 39, 1), (33, 7, 39, 1), (0, 41, 40, 1), (0, 42, 41, 1), (0, 33, 42, 1), (33, 9, 42, 1), (42, 1, 42, 1), (0, 44, 43, 1), (0, 45, 44, 1), (0, 46, 45, 1)]

def fortyFiveBridgeSplitTileRects_Beta : List (Nat × Nat × Nat × Nat) :=
  [(0, 47, 46, 1), (0, 48, 47, 1), (0, 49, 48, 1), (0, 50, 49, 1), (0, 45, 50, 2), (45, 7, 50, 2), (0, 46, 52, 2), (46, 8, 52, 2), (0, 46, 54, 2), (46, 10, 54, 2), (0, 54, 56, 1), (54, 3, 56, 1), (0, 48, 57, 1), (48, 10, 57, 1), (0, 48, 58, 1), (48, 11, 58, 1), (0, 46, 59, 1), (46, 14, 59, 1), (0, 59, 60, 1), (59, 2, 60, 1), (0, 60, 61, 1), (60, 2, 61, 1), (0, 60, 62, 1), (60, 3, 62, 1), (0, 61, 63, 1), (61, 3, 63, 1), (0, 56, 64, 1), (56, 9, 64, 1), (0, 53, 65, 1), (53, 13, 65, 1)]

def fortyFiveBridgeSplitTileRects_Gamma : List (Nat × Nat × Nat × Nat) :=
  [(0, 53, 66, 1), (53, 14, 66, 1), (0, 49, 67, 1), (49, 19, 67, 1), (0, 56, 68, 1), (56, 13, 68, 1), (0, 57, 69, 1), (57, 13, 69, 1), (0, 45, 70, 2), (45, 19, 70, 2), (64, 8, 70, 2), (0, 76, 72, 4)]

def fortyFiveBridgeSplitAllTileRects : List (Nat × Nat × Nat × Nat) :=
  (fortyFiveBridgeSplitTileRects_Alpha ++ (fortyFiveBridgeSplitTileRects_Beta ++ fortyFiveBridgeSplitTileRects_Gamma))

theorem fortyFiveBridgeSplit_sz_cov_ok :
    checkRangeCovers 76 0 fortyFiveBridgeSplitSizeChunks = true := by
  decide +kernel

theorem fortyFiveBridgeSplit_sz_batch_ok :
    checkProductSizesBatch 818 107 76 quadragesimalWideSizes quinticPowerSizes
      fortyFiveBridgeSplitSizes fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSizeChunks = true := by
  decide +kernel

theorem fortyFiveBridgeSplit_symm_cov_ok :
    checkSymmBlocksCover 76 fortyFiveBridgeSplitAllSymmBlocks = true := by
  decide +kernel

theorem fortyFiveBridgeSplit_cov_ok :
    checkTileListCovers 76 fortyFiveBridgeSplitAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
