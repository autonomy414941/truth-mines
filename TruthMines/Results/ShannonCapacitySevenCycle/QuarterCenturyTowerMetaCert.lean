module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.QuarterCenturyTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.VigesimalPrimaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def quarterCenturyTowerSizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 512), (1536, 512), (2048, 512), (2560, 512), (3072, 499)]

def quarterCenturyTowerSymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)]

def quarterCenturyTowerSymmBlocks_Beta : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (7, 0), (7, 1)]

def quarterCenturyTowerSymmBlocks_Gamma : List (Nat × Nat) :=
  [(7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (8, 8)]

def quarterCenturyTowerSymmBlocks_Delta : List (Nat × Nat) :=
  [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4), (9, 5), (9, 6), (9, 7), (9, 8), (9, 9), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4)]

def quarterCenturyTowerSymmBlocks_Epsilon : List (Nat × Nat) :=
  [(10, 5), (10, 6), (10, 7), (10, 8), (10, 9), (10, 10), (11, 0), (11, 1), (11, 2), (11, 3), (11, 4), (11, 5), (11, 6), (11, 7), (11, 8)]

def quarterCenturyTowerSymmBlocks_Zeta : List (Nat × Nat) :=
  [(11, 9), (11, 10), (11, 11), (12, 0), (12, 1), (12, 2), (12, 3), (12, 4), (12, 5), (12, 6), (12, 7), (12, 8), (12, 9), (12, 10), (12, 11)]

def quarterCenturyTowerSymmBlocks_Eta : List (Nat × Nat) :=
  [(12, 12), (13, 0), (13, 1), (13, 2), (13, 3), (13, 4), (13, 5), (13, 6), (13, 7), (13, 8), (13, 9), (13, 10), (13, 11), (13, 12), (13, 13)]

def quarterCenturyTowerAllSymmBlocks : List (Nat × Nat) :=
  ((quarterCenturyTowerSymmBlocks_Alpha ++ (quarterCenturyTowerSymmBlocks_Beta ++ quarterCenturyTowerSymmBlocks_Gamma)) ++ ((quarterCenturyTowerSymmBlocks_Delta ++ quarterCenturyTowerSymmBlocks_Epsilon) ++ (quarterCenturyTowerSymmBlocks_Zeta ++ quarterCenturyTowerSymmBlocks_Eta)))

def quarterCenturyTowerTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16), (0, 24, 16, 8), (0, 32, 24, 8), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32), (0, 160, 128, 32), (0, 176, 160, 16), (0, 192, 176, 16), (0, 200, 192, 8), (0, 208, 200, 8), (0, 224, 208, 16), (0, 185, 224, 32), (185, 71, 224, 32), (0, 288, 256, 32), (0, 320, 288, 32), (0, 352, 320, 32), (0, 384, 352, 32), (0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32), (0, 528, 512, 16), (0, 544, 528, 16), (0, 554, 544, 32), (554, 22, 544, 32), (0, 608, 576, 32), (0, 419, 608, 32), (419, 209, 608, 32), (628, 12, 608, 32)]

def quarterCenturyTowerTileRects_Beta : List (Nat × Nat × Nat × Nat) :=
  [(0, 492, 640, 32), (492, 180, 640, 32), (0, 636, 672, 32), (636, 68, 672, 32), (0, 735, 704, 32), (735, 1, 704, 32), (0, 768, 736, 32), (0, 778, 768, 32), (778, 22, 768, 32), (0, 816, 800, 16), (0, 832, 816, 16), (0, 864, 832, 32), (0, 896, 864, 32), (0, 928, 896, 32), (0, 960, 928, 32), (0, 790, 960, 32), (790, 202, 960, 32), (0, 887, 992, 32), (887, 137, 992, 32), (0, 866, 1024, 32), (866, 190, 1024, 32), (0, 616, 1056, 32), (616, 472, 1056, 32), (0, 1120, 1088, 32), (0, 1152, 1120, 32), (0, 1184, 1152, 32), (0, 1216, 1184, 32), (0, 1248, 1216, 32), (0, 1280, 1248, 32), (0, 1312, 1280, 32)]

def quarterCenturyTowerTileRects_Gamma : List (Nat × Nat × Nat × Nat) :=
  [(0, 1344, 1312, 32), (0, 1376, 1344, 32), (0, 1408, 1376, 32), (0, 1440, 1408, 32), (0, 1472, 1440, 32), (0, 1504, 1472, 32), (0, 1536, 1504, 32), (0, 1568, 1536, 32), (0, 1600, 1568, 32), (0, 1632, 1600, 32), (0, 1664, 1632, 32), (0, 1696, 1664, 32), (0, 1728, 1696, 32), (0, 1760, 1728, 32), (0, 1792, 1760, 32), (0, 1824, 1792, 32), (0, 1856, 1824, 32), (0, 1888, 1856, 32), (0, 1920, 1888, 32), (0, 1952, 1920, 32), (0, 1984, 1952, 32), (0, 2016, 1984, 32), (0, 2048, 2016, 32), (0, 1947, 2048, 32), (1947, 133, 2048, 32), (0, 2112, 2080, 32), (0, 2144, 2112, 32), (0, 2175, 2144, 32), (2175, 1, 2144, 32), (0, 2208, 2176, 32)]

def quarterCenturyTowerTileRects_Delta : List (Nat × Nat × Nat × Nat) :=
  [(0, 1918, 2208, 32), (1918, 322, 2208, 32), (0, 1955, 2240, 32), (1955, 317, 2240, 32), (0, 2288, 2272, 16), (0, 2304, 2288, 16), (0, 2336, 2304, 32), (0, 2352, 2336, 16), (0, 2368, 2352, 16), (0, 2400, 2368, 32), (0, 2416, 2400, 16), (0, 2432, 2416, 16), (0, 2448, 2432, 16), (0, 2464, 2448, 16), (0, 2480, 2464, 16), (0, 2496, 2480, 16), (0, 2336, 2496, 32), (2336, 192, 2496, 32), (0, 2544, 2528, 16), (0, 2560, 2544, 16), (0, 2576, 2560, 16), (0, 2592, 2576, 16), (0, 2523, 2592, 32), (2523, 101, 2592, 32), (0, 2640, 2624, 16), (0, 2656, 2640, 16), (0, 2677, 2656, 32), (2677, 11, 2656, 32), (0, 2720, 2688, 32), (0, 2752, 2720, 32)]

def quarterCenturyTowerTileRects_Epsilon : List (Nat × Nat × Nat × Nat) :=
  [(0, 2784, 2752, 32), (0, 2816, 2784, 32), (0, 2848, 2816, 32), (0, 2880, 2848, 32), (0, 2879, 2880, 32), (2879, 33, 2880, 32), (0, 2944, 2912, 32), (0, 2916, 2944, 32), (2916, 60, 2944, 32), (0, 2907, 2976, 32), (2907, 101, 2976, 32), (0, 3024, 3008, 16), (0, 3040, 3024, 16), (0, 3072, 3040, 32), (0, 2888, 3072, 32), (2888, 216, 3072, 32), (0, 2604, 3104, 32), (2604, 532, 3104, 32), (0, 3093, 3136, 32), (3093, 75, 3136, 32), (0, 2661, 3168, 32), (2661, 455, 3168, 32), (3116, 84, 3168, 32), (0, 2951, 3200, 16), (2951, 265, 3200, 16), (0, 3216, 3216, 16), (3216, 16, 3216, 16), (0, 2759, 3232, 32), (2759, 466, 3232, 32), (3225, 39, 3232, 32)]

def quarterCenturyTowerTileRects_Zeta : List (Nat × Nat × Nat × Nat) :=
  [(0, 2893, 3264, 32), (2893, 403, 3264, 32), (0, 3197, 3296, 32), (3197, 131, 3296, 32), (0, 3290, 3328, 32), (3290, 70, 3328, 32), (0, 2639, 3360, 32), (2639, 753, 3360, 32), (0, 2448, 3392, 32), (2448, 762, 3392, 32), (3210, 214, 3392, 32), (0, 2546, 3424, 32), (2546, 669, 3424, 32), (3215, 241, 3424, 32), (0, 2859, 3456, 32), (2859, 629, 3456, 32), (0, 2589, 3488, 32), (2589, 699, 3488, 32), (3288, 232, 3488, 32), (0, 3536, 3520, 16), (0, 3552, 3536, 16), (0, 3571, 3552, 19)]

def quarterCenturyTowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  ((quarterCenturyTowerTileRects_Alpha ++ (quarterCenturyTowerTileRects_Beta ++ quarterCenturyTowerTileRects_Gamma)) ++ (quarterCenturyTowerTileRects_Delta ++ (quarterCenturyTowerTileRects_Epsilon ++ quarterCenturyTowerTileRects_Zeta)))

theorem quarterCenturyTower_sz_cov_ok :
    checkRangeCovers 3571 0 quarterCenturyTowerSizeChunks = true := by
  decide +kernel

theorem quarterCenturyTower_sz_batch_ok :
    checkProductSizesBatch 4728 107 3571 vigesimalPrimarySizes quinticPowerSizes
      quarterCenturyTowerSizes quarterCenturyTowerRowsPacked quarterCenturyTowerSizeChunks = true := by
  decide +kernel

theorem quarterCenturyTower_symm_cov_ok :
    checkSymmBlocksCover 3571 quarterCenturyTowerAllSymmBlocks = true := by
  decide +kernel

theorem quarterCenturyTower_cov_ok :
    checkTileListCovers 3571 quarterCenturyTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
