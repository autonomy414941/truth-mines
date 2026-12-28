module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalPrimaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def midThirtyFiveTowerSizeChunks : List (Nat × Nat) := [(0, 386)]

def midThirtyFiveTowerSymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def midThirtyFiveTowerAllSymmBlocks : List (Nat × Nat) :=
  midThirtyFiveTowerSymmBlocks_Alpha

def midThirtyFiveTowerTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32), (0, 46, 32, 32), (46, 18, 32, 32), (0, 96, 64, 32), (0, 112, 96, 16), (0, 128, 112, 16), (0, 144, 128, 16), (0, 157, 144, 16), (157, 3, 144, 16), (0, 141, 160, 32), (141, 28, 160, 32), (169, 23, 160, 32), (0, 200, 192, 8), (0, 208, 200, 8), (0, 207, 208, 16), (207, 17, 208, 16), (0, 214, 224, 32), (214, 42, 224, 32), (0, 264, 256, 8), (0, 272, 264, 8), (0, 245, 272, 16), (245, 43, 272, 16), (0, 193, 288, 32), (193, 77, 288, 32), (270, 50, 288, 32), (0, 205, 320, 32), (205, 71, 320, 32), (276, 76, 320, 32), (0, 286, 352, 32), (286, 98, 352, 32)]

def midThirtyFiveTowerTileRects_Beta : List (Nat × Nat × Nat × Nat) :=
  [(0, 386, 384, 2)]

def midThirtyFiveTowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  (midThirtyFiveTowerTileRects_Alpha ++ midThirtyFiveTowerTileRects_Beta)

theorem midThirtyFiveTower_sz_cov_ok :
    checkRangeCovers 386 0 midThirtyFiveTowerSizeChunks = true := by
  decide +kernel

theorem midThirtyFiveTower_sz_batch_ok :
    checkProductSizesBatch 1229 107 386 trigesimalPrimarySizes quinticPowerSizes
      midThirtyFiveTowerSizes midThirtyFiveTowerRowsPacked midThirtyFiveTowerSizeChunks = true := by
  decide +kernel

theorem midThirtyFiveTower_symm_cov_ok :
    checkSymmBlocksCover 386 midThirtyFiveTowerAllSymmBlocks = true := by
  decide +kernel

theorem midThirtyFiveTower_cov_ok :
    checkTileListCovers 386 midThirtyFiveTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
