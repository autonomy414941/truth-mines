module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuadragesimalWideData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def quadragesimalWideSizeChunks : List (Nat × Nat) := [(0, 512), (512, 306)]

def quadragesimalWideSymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)]

def quadragesimalWideAllSymmBlocks : List (Nat × Nat) :=
  quadragesimalWideSymmBlocks_Alpha

def quadragesimalWideTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16), (0, 19, 16, 16), (19, 13, 16, 16), (0, 36, 32, 4), (0, 38, 36, 2), (0, 40, 38, 2), (0, 44, 40, 4), (0, 46, 44, 2), (0, 48, 46, 2), (0, 64, 48, 16), (0, 96, 64, 32), (0, 128, 96, 32), (0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32), (0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32), (0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32), (0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32), (0, 640, 608, 32), (0, 672, 640, 32), (0, 704, 672, 32)]

def quadragesimalWideTileRects_Beta : List (Nat × Nat × Nat × Nat) :=
  [(0, 736, 704, 32), (0, 768, 736, 32), (0, 800, 768, 32), (0, 818, 800, 18)]

def quadragesimalWideAllTileRects : List (Nat × Nat × Nat × Nat) :=
  (quadragesimalWideTileRects_Alpha ++ quadragesimalWideTileRects_Beta)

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
