module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.DecicPrimaryData
public import TruthMines.Results.ShannonCapacitySevenCycle.PentadecicTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def pentadecicTowerSizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 512), (1536, 512), (2048, 512), (2560, 512), (3072, 512), (3584, 512), (4096, 512), (4608, 284)]

def pentadecicTowerSymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)]

def pentadecicTowerSymmBlocks_Beta : List (Nat × Nat) :=
  [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (7, 0), (7, 1)]

def pentadecicTowerSymmBlocks_Gamma : List (Nat × Nat) :=
  [(7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (8, 8)]

def pentadecicTowerSymmBlocks_Delta : List (Nat × Nat) :=
  [(9, 0), (9, 1), (9, 2), (9, 3), (9, 4), (9, 5), (9, 6), (9, 7), (9, 8), (9, 9), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4)]

def pentadecicTowerSymmBlocks_Epsilon : List (Nat × Nat) :=
  [(10, 5), (10, 6), (10, 7), (10, 8), (10, 9), (10, 10), (11, 0), (11, 1), (11, 2), (11, 3), (11, 4), (11, 5), (11, 6), (11, 7), (11, 8)]

def pentadecicTowerSymmBlocks_Zeta : List (Nat × Nat) :=
  [(11, 9), (11, 10), (11, 11), (12, 0), (12, 1), (12, 2), (12, 3), (12, 4), (12, 5), (12, 6), (12, 7), (12, 8), (12, 9), (12, 10), (12, 11)]

def pentadecicTowerSymmBlocks_Eta : List (Nat × Nat) :=
  [(12, 12), (13, 0), (13, 1), (13, 2), (13, 3), (13, 4), (13, 5), (13, 6), (13, 7), (13, 8), (13, 9), (13, 10), (13, 11), (13, 12), (13, 13)]

def pentadecicTowerSymmBlocks_Theta : List (Nat × Nat) :=
  [(14, 0), (14, 1), (14, 2), (14, 3), (14, 4), (14, 5), (14, 6), (14, 7), (14, 8), (14, 9), (14, 10), (14, 11), (14, 12), (14, 13), (14, 14)]

def pentadecicTowerSymmBlocks_Iota : List (Nat × Nat) :=
  [(15, 0), (15, 1), (15, 2), (15, 3), (15, 4), (15, 5), (15, 6), (15, 7), (15, 8), (15, 9), (15, 10), (15, 11), (15, 12), (15, 13), (15, 14)]

def pentadecicTowerSymmBlocks_Kappa : List (Nat × Nat) :=
  [(15, 15), (16, 0), (16, 1), (16, 2), (16, 3), (16, 4), (16, 5), (16, 6), (16, 7), (16, 8), (16, 9), (16, 10), (16, 11), (16, 12), (16, 13)]

def pentadecicTowerSymmBlocks_Lambda : List (Nat × Nat) :=
  [(16, 14), (16, 15), (16, 16), (17, 0), (17, 1), (17, 2), (17, 3), (17, 4), (17, 5), (17, 6), (17, 7), (17, 8), (17, 9), (17, 10), (17, 11)]

def pentadecicTowerSymmBlocks_Mu : List (Nat × Nat) :=
  [(17, 12), (17, 13), (17, 14), (17, 15), (17, 16), (17, 17), (18, 0), (18, 1), (18, 2), (18, 3), (18, 4), (18, 5), (18, 6), (18, 7), (18, 8)]

def pentadecicTowerSymmBlocks_Nu : List (Nat × Nat) :=
  [(18, 9), (18, 10), (18, 11), (18, 12), (18, 13), (18, 14), (18, 15), (18, 16), (18, 17), (18, 18), (19, 0), (19, 1), (19, 2), (19, 3), (19, 4)]

def pentadecicTowerSymmBlocks_Xi : List (Nat × Nat) :=
  [(19, 5), (19, 6), (19, 7), (19, 8), (19, 9), (19, 10), (19, 11), (19, 12), (19, 13), (19, 14), (19, 15), (19, 16), (19, 17), (19, 18), (19, 19)]

def pentadecicTowerAllSymmBlocks : List (Nat × Nat) :=
  (((pentadecicTowerSymmBlocks_Alpha ++ (pentadecicTowerSymmBlocks_Beta ++ pentadecicTowerSymmBlocks_Gamma)) ++ ((pentadecicTowerSymmBlocks_Delta ++ pentadecicTowerSymmBlocks_Epsilon) ++ (pentadecicTowerSymmBlocks_Zeta ++ pentadecicTowerSymmBlocks_Eta))) ++ ((pentadecicTowerSymmBlocks_Theta ++ (pentadecicTowerSymmBlocks_Iota ++ pentadecicTowerSymmBlocks_Kappa)) ++ ((pentadecicTowerSymmBlocks_Lambda ++ pentadecicTowerSymmBlocks_Mu) ++ (pentadecicTowerSymmBlocks_Nu ++ pentadecicTowerSymmBlocks_Xi))))

def pentadecicTowerTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 0, 32), (0, 64, 32, 32), (0, 96, 64, 32), (0, 128, 96, 32), (0, 160, 128, 32), (0, 192, 160, 32), (0, 224, 192, 32), (0, 256, 224, 32), (0, 288, 256, 32), (0, 304, 288, 16), (0, 320, 304, 16), (0, 352, 320, 32), (0, 384, 352, 32), (0, 416, 384, 32), (0, 448, 416, 32), (0, 480, 448, 32), (0, 512, 480, 32), (0, 544, 512, 32), (0, 576, 544, 32), (0, 608, 576, 32), (0, 640, 608, 32), (0, 656, 640, 16), (0, 672, 656, 16), (0, 704, 672, 32), (0, 720, 704, 16), (0, 736, 720, 16), (0, 768, 736, 32), (0, 784, 768, 16), (0, 800, 784, 16), (0, 832, 800, 32)]

def pentadecicTowerTileRects_Beta : List (Nat × Nat × Nat × Nat) :=
  [(0, 848, 832, 16), (0, 864, 848, 16), (0, 880, 864, 16), (0, 896, 880, 16), (0, 912, 896, 16), (0, 928, 912, 16), (0, 944, 928, 16), (0, 960, 944, 16), (0, 976, 960, 16), (0, 992, 976, 16), (0, 1008, 992, 16), (0, 1024, 1008, 16), (0, 1040, 1024, 16), (0, 1056, 1040, 16), (0, 1088, 1056, 32), (0, 1120, 1088, 32), (0, 1152, 1120, 32), (0, 1184, 1152, 32), (0, 1216, 1184, 32), (0, 1248, 1216, 32), (0, 1280, 1248, 32), (0, 1312, 1280, 32), (0, 1344, 1312, 32), (0, 1376, 1344, 32), (0, 1408, 1376, 32), (0, 1440, 1408, 32), (0, 1472, 1440, 32), (0, 1500, 1472, 32), (1500, 4, 1472, 32), (0, 1536, 1504, 32)]

def pentadecicTowerTileRects_Gamma : List (Nat × Nat × Nat × Nat) :=
  [(0, 1568, 1536, 32), (0, 1600, 1568, 32), (0, 1632, 1600, 32), (0, 1664, 1632, 32), (0, 1696, 1664, 32), (0, 1728, 1696, 32), (0, 1760, 1728, 32), (0, 1792, 1760, 32), (0, 1824, 1792, 32), (0, 1856, 1824, 32), (0, 1888, 1856, 32), (0, 1920, 1888, 32), (0, 1952, 1920, 32), (0, 1984, 1952, 32), (0, 2016, 1984, 32), (0, 2048, 2016, 32), (0, 2080, 2048, 32), (0, 2112, 2080, 32), (0, 2144, 2112, 32), (0, 2176, 2144, 32), (0, 2208, 2176, 32), (0, 2240, 2208, 32), (0, 2272, 2240, 32), (0, 2304, 2272, 32), (0, 2320, 2304, 16), (0, 2336, 2320, 16), (0, 2352, 2336, 16), (0, 2368, 2352, 16), (0, 2400, 2368, 32), (0, 2432, 2400, 32)]

def pentadecicTowerTileRects_Delta : List (Nat × Nat × Nat × Nat) :=
  [(0, 2464, 2432, 32), (0, 2496, 2464, 32), (0, 2528, 2496, 32), (0, 2560, 2528, 32), (0, 2592, 2560, 32), (0, 2608, 2592, 16), (0, 2624, 2608, 16), (0, 2656, 2624, 32), (0, 2688, 2656, 32), (0, 2720, 2688, 32), (0, 2752, 2720, 32), (0, 2784, 2752, 32), (0, 2816, 2784, 32), (0, 2848, 2816, 32), (0, 2880, 2848, 32), (0, 2912, 2880, 32), (0, 2944, 2912, 32), (0, 2976, 2944, 32), (0, 3008, 2976, 32), (0, 3040, 3008, 32), (0, 3072, 3040, 32), (0, 3104, 3072, 32), (0, 3136, 3104, 32), (0, 3168, 3136, 32), (0, 3200, 3168, 32), (0, 3216, 3200, 16), (0, 3232, 3216, 16), (0, 3264, 3232, 32), (0, 3296, 3264, 32), (0, 3328, 3296, 32)]

def pentadecicTowerTileRects_Epsilon : List (Nat × Nat × Nat × Nat) :=
  [(0, 3360, 3328, 32), (0, 3392, 3360, 32), (0, 3288, 3392, 32), (3288, 136, 3392, 32), (0, 3456, 3424, 32), (0, 3472, 3456, 16), (0, 3488, 3472, 16), (0, 3520, 3488, 32), (0, 3552, 3520, 32), (0, 3568, 3552, 16), (0, 3584, 3568, 16), (0, 3600, 3584, 16), (0, 3616, 3600, 16), (0, 3632, 3616, 16), (0, 3648, 3632, 16), (0, 3664, 3648, 16), (0, 3680, 3664, 16), (0, 3712, 3680, 32), (0, 3728, 3712, 16), (0, 3744, 3728, 16), (0, 3760, 3744, 16), (0, 3776, 3760, 16), (0, 3808, 3776, 32), (0, 3824, 3808, 16), (0, 3840, 3824, 16), (0, 3872, 3840, 32), (0, 3888, 3872, 16), (0, 3904, 3888, 16), (0, 3936, 3904, 32), (0, 3968, 3936, 32)]

def pentadecicTowerTileRects_Zeta : List (Nat × Nat × Nat × Nat) :=
  [(0, 3984, 3968, 16), (0, 4000, 3984, 16), (0, 4027, 4000, 32), (4027, 5, 4000, 32), (0, 4048, 4032, 16), (0, 4064, 4048, 16), (0, 4096, 4064, 32), (0, 4128, 4096, 32), (0, 4114, 4128, 32), (4114, 46, 4128, 32), (0, 4179, 4160, 32), (4179, 13, 4160, 32), (0, 4208, 4192, 16), (0, 4224, 4208, 16), (0, 4240, 4224, 16), (0, 4256, 4240, 16), (0, 4288, 4256, 32), (0, 4304, 4288, 16), (0, 4320, 4304, 16), (0, 4352, 4320, 32), (0, 4384, 4352, 32), (0, 4416, 4384, 32), (0, 4448, 4416, 32), (0, 4480, 4448, 32), (0, 4512, 4480, 32), (0, 4544, 4512, 32), (0, 4557, 4544, 32), (4557, 19, 4544, 32), (0, 4608, 4576, 32), (0, 4640, 4608, 32)]

def pentadecicTowerTileRects_Eta : List (Nat × Nat × Nat × Nat) :=
  [(0, 4656, 4640, 16), (0, 4672, 4656, 16), (0, 4704, 4672, 32), (0, 4720, 4704, 16), (0, 4736, 4720, 16), (0, 4768, 4736, 32), (0, 4800, 4768, 32), (0, 4832, 4800, 32), (0, 4848, 4832, 16), (0, 4864, 4848, 16), (0, 4892, 4864, 28)]

def pentadecicTowerAllTileRects : List (Nat × Nat × Nat × Nat) :=
  ((pentadecicTowerTileRects_Alpha ++ (pentadecicTowerTileRects_Beta ++ pentadecicTowerTileRects_Gamma)) ++ ((pentadecicTowerTileRects_Delta ++ pentadecicTowerTileRects_Epsilon) ++ (pentadecicTowerTileRects_Zeta ++ pentadecicTowerTileRects_Eta)))

theorem pentadecicTower_sz_cov_ok :
    checkRangeCovers 4892 0 pentadecicTowerSizeChunks = true := by
  decide +kernel

theorem pentadecicTower_sz_batch_ok :
    checkProductSizesBatch 1295 107 4892 decicPrimarySizes quinticPowerSizes
      pentadecicTowerSizes pentadecicTowerRowsPacked pentadecicTowerSizeChunks = true := by
  decide +kernel

theorem pentadecicTower_symm_cov_ok :
    checkSymmBlocksCover 4892 pentadecicTowerAllSymmBlocks = true := by
  decide +kernel

theorem pentadecicTower_cov_ok :
    checkTileListCovers 4892 pentadecicTowerAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
