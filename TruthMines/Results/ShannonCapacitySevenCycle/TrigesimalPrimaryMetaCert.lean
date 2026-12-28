module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.QuarterCenturyTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalPrimaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def trigesimalPrimarySizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 205)]

def trigesimalPrimarySymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)]

def trigesimalPrimaryAllSymmBlocks : List (Nat × Nat) :=
  trigesimalPrimarySymmBlocks_Alpha

def trigesimalPrimaryTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16), (0, 32, 16, 16), (0, 48, 32, 16), (0, 64, 48, 16), (0, 80, 64, 16), (0, 96, 80, 16), (0, 95, 96, 32), (95, 33, 96, 32), (0, 89, 128, 16), (89, 51, 128, 16), (140, 4, 128, 16), (0, 150, 144, 16), (150, 10, 144, 16), (0, 176, 160, 16), (0, 184, 176, 8), (0, 192, 184, 8), (0, 208, 192, 16), (0, 177, 208, 16), (177, 47, 208, 16), (0, 128, 224, 32), (128, 128, 224, 32), (0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 375, 352, 32), (375, 9, 352, 32), (0, 416, 384, 32), (0, 432, 416, 16), (0, 448, 432, 16), (0, 480, 448, 32)]

def trigesimalPrimaryTileRects_Beta : List (Nat × Nat × Nat × Nat) :=
  [(0, 510, 480, 32), (510, 2, 480, 32), (0, 488, 512, 32), (488, 56, 512, 32), (0, 473, 544, 32), (473, 103, 544, 32), (0, 526, 576, 32), (526, 82, 576, 32), (0, 486, 608, 32), (486, 100, 608, 32), (586, 54, 608, 32), (0, 523, 640, 16), (523, 133, 640, 16), (0, 545, 656, 16), (545, 115, 656, 16), (660, 12, 656, 16), (0, 541, 672, 16), (541, 147, 672, 16), (0, 704, 688, 16), (0, 720, 704, 16), (0, 736, 720, 16), (0, 744, 736, 8), (0, 752, 744, 8), (0, 720, 752, 8), (720, 40, 752, 8), (0, 768, 760, 8), (0, 501, 768, 32), (501, 299, 768, 32), (0, 740, 800, 16), (740, 76, 800, 16)]

def trigesimalPrimaryTileRects_Gamma : List (Nat × Nat × Nat × Nat) :=
  [(0, 723, 816, 16), (723, 109, 816, 16), (0, 848, 832, 16), (0, 864, 848, 16), (0, 864, 864, 32), (864, 32, 864, 32), (0, 887, 896, 16), (887, 25, 896, 16), (0, 832, 912, 16), (832, 96, 912, 16), (0, 833, 928, 16), (833, 111, 928, 16), (0, 952, 944, 8), (0, 960, 952, 8), (0, 976, 960, 16), (0, 823, 976, 16), (823, 157, 976, 16), (980, 12, 976, 16), (0, 787, 992, 16), (787, 172, 992, 16), (959, 49, 992, 16), (0, 809, 1008, 16), (809, 129, 1008, 16), (938, 86, 1008, 16), (0, 936, 1024, 16), (936, 104, 1024, 16), (0, 856, 1040, 16), (856, 200, 1040, 16), (0, 693, 1056, 32), (693, 272, 1056, 32)]

def trigesimalPrimaryTileRects_Delta : List (Nat × Nat × Nat × Nat) :=
  [(965, 123, 1056, 32), (0, 471, 1088, 32), (471, 361, 1088, 32), (832, 217, 1088, 32), (1049, 71, 1088, 32), (0, 707, 1120, 32), (707, 177, 1120, 32), (884, 150, 1120, 32), (1034, 118, 1120, 32), (0, 709, 1152, 32), (709, 189, 1152, 32), (898, 152, 1152, 32), (1050, 134, 1152, 32), (0, 685, 1184, 32), (685, 367, 1184, 32), (1052, 164, 1184, 32), (0, 1229, 1216, 13)]

def trigesimalPrimaryAllTileRects : List (Nat × Nat × Nat × Nat) :=
  ((trigesimalPrimaryTileRects_Alpha ++ trigesimalPrimaryTileRects_Beta) ++ (trigesimalPrimaryTileRects_Gamma ++ trigesimalPrimaryTileRects_Delta))

theorem trigesimalPrimary_sz_cov_ok :
    checkRangeCovers 1229 0 trigesimalPrimarySizeChunks = true := by
  decide +kernel

theorem trigesimalPrimary_sz_batch_ok :
    checkProductSizesBatch 3571 107 1229 quarterCenturyTowerSizes quinticPowerSizes
      trigesimalPrimarySizes trigesimalPrimaryRowsPacked trigesimalPrimarySizeChunks = true := by
  decide +kernel

theorem trigesimalPrimary_symm_cov_ok :
    checkSymmBlocksCover 1229 trigesimalPrimaryAllSymmBlocks = true := by
  decide +kernel

theorem trigesimalPrimary_cov_ok :
    checkTileListCovers 1229 trigesimalPrimaryAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
