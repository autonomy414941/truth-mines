module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.DecicSecondaryData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def decicSecondarySizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 285)]

def decicSecondarySymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)]

def decicSecondarySymmBlocks_Beta : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]

def decicSecondaryAllSymmBlocks : List (Nat × Nat) :=
  (decicSecondarySymmBlocks_Alpha ++ decicSecondarySymmBlocks_Beta)

def decicSecondaryTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32), (0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32), (0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32), (0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32), (0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32), (0, 640, 608, 32), (0, 672, 640, 32), (0, 704, 672, 32), (0, 736, 704, 32), (0, 768, 736, 32), (0, 800, 768, 32), (0, 832, 800, 32), (0, 864, 832, 32), (0, 896, 864, 32), (0, 928, 896, 32), (0, 960, 928, 32)]

def decicSecondaryTileRects_Beta : List (Nat × Nat × Nat × Nat) :=
  [(0, 992, 960, 32), (0, 1024, 992, 32), (0, 1056, 1024, 32), (0, 1088, 1056, 32), (0, 1120, 1088, 32), (0, 1152, 1120, 32), (0, 1184, 1152, 32), (0, 1216, 1184, 32), (0, 1248, 1216, 32), (0, 1280, 1248, 32), (0, 1309, 1280, 29)]

def decicSecondaryAllTileRects : List (Nat × Nat × Nat × Nat) :=
  (decicSecondaryTileRects_Alpha ++ decicSecondaryTileRects_Beta)

theorem decicSecondary_sz_cov_ok :
    checkRangeCovers 1309 0 decicSecondarySizeChunks = true := by
  decide +kernel

theorem decicSecondary_sz_batch_ok :
    checkProductSizesBatch 107 107 1309 quinticPowerSizes quinticPowerSizes
      decicSecondarySizes decicSecondaryRowsPacked decicSecondarySizeChunks = true := by
  decide +kernel

theorem decicSecondary_symm_cov_ok :
    checkSymmBlocksCover 1309 decicSecondaryAllSymmBlocks = true := by
  decide +kernel

theorem decicSecondary_cov_ok :
    checkTileListCovers 1309 decicSecondaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
