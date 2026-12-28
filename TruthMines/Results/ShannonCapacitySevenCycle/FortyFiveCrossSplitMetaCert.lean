module

public import TruthMines.Results.ShannonCapacitySevenCycle.FastSymmEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.FortyFiveCrossSplitData
public import TruthMines.Results.ShannonCapacitySevenCycle.PentadecicTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalCrossData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def fortyFiveCrossSplitSizeChunks : List (Nat × Nat) := [(0, 64)]

def fortyFiveCrossSplitSymmBlocks_Alpha : List (Nat × Nat) :=
  [(0, 0)]

def fortyFiveCrossSplitAllSymmBlocks : List (Nat × Nat) :=
  fortyFiveCrossSplitSymmBlocks_Alpha

def fortyFiveCrossSplitTileRects_Alpha : List (Nat × Nat × Nat × Nat) :=
  [(0, 8, 0, 8), (0, 9, 8, 1), (0, 9, 9, 1), (9, 1, 9, 1), (0, 9, 10, 1), (9, 1, 10, 1), (10, 1, 10, 1), (0, 9, 11, 1), (9, 1, 11, 1), (10, 1, 11, 1), (11, 1, 11, 1), (0, 9, 12, 1), (9, 1, 12, 1), (10, 1, 12, 1), (11, 1, 12, 1), (12, 1, 12, 1), (0, 10, 13, 1), (10, 1, 13, 1), (11, 1, 13, 1), (12, 1, 13, 1), (13, 1, 13, 1), (0, 10, 14, 1), (10, 1, 14, 1), (11, 1, 14, 1), (12, 1, 14, 1), (13, 2, 14, 1), (0, 10, 15, 1), (10, 1, 15, 1), (11, 1, 15, 1), (12, 1, 15, 1)]

def fortyFiveCrossSplitTileRects_Beta : List (Nat × Nat × Nat × Nat) :=
  [(13, 2, 15, 1), (15, 1, 15, 1), (0, 10, 16, 1), (10, 1, 16, 1), (11, 1, 16, 1), (12, 1, 16, 1), (13, 2, 16, 1), (15, 2, 16, 1), (0, 9, 17, 1), (9, 1, 17, 1), (10, 1, 17, 1), (11, 1, 17, 1), (12, 1, 17, 1), (13, 1, 17, 1), (14, 1, 17, 1), (15, 1, 17, 1), (16, 1, 17, 1), (17, 1, 17, 1), (0, 10, 18, 1), (10, 1, 18, 1), (11, 1, 18, 1), (12, 1, 18, 1), (13, 2, 18, 1), (15, 2, 18, 1), (17, 2, 18, 1), (0, 10, 19, 1), (10, 1, 19, 1), (11, 1, 19, 1), (12, 1, 19, 1), (13, 2, 19, 1)]

def fortyFiveCrossSplitTileRects_Gamma : List (Nat × Nat × Nat × Nat) :=
  [(15, 2, 19, 1), (17, 1, 19, 1), (18, 2, 19, 1), (0, 9, 20, 1), (9, 1, 20, 1), (10, 1, 20, 1), (11, 1, 20, 1), (12, 1, 20, 1), (13, 2, 20, 1), (15, 1, 20, 1), (16, 1, 20, 1), (17, 1, 20, 1), (18, 2, 20, 1), (20, 1, 20, 1), (0, 9, 21, 1), (9, 1, 21, 1), (10, 1, 21, 1), (11, 1, 21, 1), (12, 1, 21, 1), (13, 1, 21, 1), (14, 1, 21, 1), (15, 1, 21, 1), (16, 1, 21, 1), (17, 1, 21, 1), (18, 1, 21, 1), (19, 1, 21, 1), (20, 1, 21, 1), (21, 1, 21, 1), (0, 10, 22, 1), (10, 1, 22, 1)]

def fortyFiveCrossSplitTileRects_Delta : List (Nat × Nat × Nat × Nat) :=
  [(11, 1, 22, 1), (12, 1, 22, 1), (13, 2, 22, 1), (15, 1, 22, 1), (16, 1, 22, 1), (17, 1, 22, 1), (18, 2, 22, 1), (20, 1, 22, 1), (21, 1, 22, 1), (22, 1, 22, 1), (0, 10, 23, 1), (10, 1, 23, 1), (11, 1, 23, 1), (12, 1, 23, 1), (13, 2, 23, 1), (15, 1, 23, 1), (16, 1, 23, 1), (17, 1, 23, 1), (18, 1, 23, 1), (19, 1, 23, 1), (20, 1, 23, 1), (21, 1, 23, 1), (22, 1, 23, 1), (23, 1, 23, 1), (0, 9, 24, 1), (9, 1, 24, 1), (10, 1, 24, 1), (11, 1, 24, 1), (12, 1, 24, 1), (13, 2, 24, 1)]

def fortyFiveCrossSplitTileRects_Epsilon : List (Nat × Nat × Nat × Nat) :=
  [(15, 1, 24, 1), (16, 1, 24, 1), (17, 1, 24, 1), (18, 1, 24, 1), (19, 1, 24, 1), (20, 1, 24, 1), (21, 1, 24, 1), (22, 1, 24, 1), (23, 1, 24, 1), (24, 1, 24, 1), (0, 9, 25, 1), (9, 1, 25, 1), (10, 1, 25, 1), (11, 1, 25, 1), (12, 1, 25, 1), (13, 1, 25, 1), (14, 1, 25, 1), (15, 1, 25, 1), (16, 1, 25, 1), (17, 1, 25, 1), (18, 1, 25, 1), (19, 1, 25, 1), (20, 1, 25, 1), (21, 1, 25, 1), (22, 1, 25, 1), (23, 1, 25, 1), (24, 1, 25, 1), (25, 1, 25, 1), (0, 9, 26, 1), (9, 1, 26, 1)]

def fortyFiveCrossSplitTileRects_Zeta : List (Nat × Nat × Nat × Nat) :=
  [(10, 1, 26, 1), (11, 1, 26, 1), (12, 1, 26, 1), (13, 1, 26, 1), (14, 1, 26, 1), (15, 1, 26, 1), (16, 1, 26, 1), (17, 1, 26, 1), (18, 1, 26, 1), (19, 1, 26, 1), (20, 1, 26, 1), (21, 1, 26, 1), (22, 1, 26, 1), (23, 1, 26, 1), (24, 1, 26, 1), (25, 1, 26, 1), (26, 1, 26, 1), (0, 9, 27, 1), (9, 1, 27, 1), (10, 1, 27, 1), (11, 1, 27, 1), (12, 1, 27, 1), (13, 2, 27, 1), (15, 1, 27, 1), (16, 1, 27, 1), (17, 1, 27, 1), (18, 1, 27, 1), (19, 1, 27, 1), (20, 1, 27, 1), (21, 1, 27, 1)]

def fortyFiveCrossSplitTileRects_Eta : List (Nat × Nat × Nat × Nat) :=
  [(22, 1, 27, 1), (23, 1, 27, 1), (24, 1, 27, 1), (25, 1, 27, 1), (26, 1, 27, 1), (27, 1, 27, 1), (0, 10, 28, 4), (10, 1, 28, 4), (11, 1, 28, 4), (12, 2, 28, 4), (14, 2, 28, 4), (16, 1, 28, 4), (17, 2, 28, 4), (19, 2, 28, 4), (21, 2, 28, 4), (23, 2, 28, 4), (25, 2, 28, 4), (27, 5, 28, 4), (0, 36, 32, 4), (0, 38, 36, 2), (0, 38, 38, 1), (38, 1, 38, 1), (0, 38, 39, 1), (38, 1, 39, 1), (39, 1, 39, 1), (0, 38, 40, 1), (38, 1, 40, 1), (39, 1, 40, 1), (40, 1, 40, 1), (0, 38, 41, 1)]

def fortyFiveCrossSplitTileRects_Theta : List (Nat × Nat × Nat × Nat) :=
  [(38, 1, 41, 1), (39, 1, 41, 1), (40, 1, 41, 1), (41, 1, 41, 1), (0, 39, 42, 1), (39, 1, 42, 1), (40, 1, 42, 1), (41, 1, 42, 1), (42, 1, 42, 1), (0, 39, 43, 1), (39, 1, 43, 1), (40, 1, 43, 1), (41, 1, 43, 1), (42, 2, 43, 1), (0, 39, 44, 1), (39, 1, 44, 1), (40, 1, 44, 1), (41, 1, 44, 1), (42, 2, 44, 1), (44, 1, 44, 1), (0, 39, 45, 1), (39, 1, 45, 1), (40, 1, 45, 1), (41, 1, 45, 1), (42, 3, 45, 1), (45, 1, 45, 1), (0, 38, 46, 1), (38, 1, 46, 1), (39, 1, 46, 1), (40, 1, 46, 1)]

def fortyFiveCrossSplitTileRects_Iota : List (Nat × Nat × Nat × Nat) :=
  [(41, 1, 46, 1), (42, 2, 46, 1), (44, 1, 46, 1), (45, 1, 46, 1), (46, 1, 46, 1), (0, 39, 47, 1), (39, 1, 47, 1), (40, 1, 47, 1), (41, 1, 47, 1), (42, 3, 47, 1), (45, 2, 47, 1), (47, 1, 47, 1), (0, 39, 48, 1), (39, 1, 48, 1), (40, 1, 48, 1), (41, 1, 48, 1), (42, 2, 48, 1), (44, 2, 48, 1), (46, 1, 48, 1), (47, 2, 48, 1), (0, 39, 49, 1), (39, 1, 49, 1), (40, 1, 49, 1), (41, 1, 49, 1), (42, 2, 49, 1), (44, 2, 49, 1), (46, 1, 49, 1), (47, 2, 49, 1), (49, 1, 49, 1), (0, 38, 50, 1)]

def fortyFiveCrossSplitTileRects_Kappa : List (Nat × Nat × Nat × Nat) :=
  [(38, 1, 50, 1), (39, 1, 50, 1), (40, 1, 50, 1), (41, 1, 50, 1), (42, 1, 50, 1), (43, 1, 50, 1), (44, 1, 50, 1), (45, 1, 50, 1), (46, 1, 50, 1), (47, 1, 50, 1), (48, 1, 50, 1), (49, 1, 50, 1), (50, 1, 50, 1), (0, 39, 51, 1), (39, 1, 51, 1), (40, 1, 51, 1), (41, 1, 51, 1), (42, 2, 51, 1), (44, 2, 51, 1), (46, 1, 51, 1), (47, 2, 51, 1), (49, 1, 51, 1), (50, 1, 51, 1), (51, 1, 51, 1), (0, 39, 52, 1), (39, 1, 52, 1), (40, 1, 52, 1), (41, 1, 52, 1), (42, 2, 52, 1), (44, 2, 52, 1)]

def fortyFiveCrossSplitTileRects_Lambda : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 52, 1), (47, 2, 52, 1), (49, 1, 52, 1), (50, 1, 52, 1), (51, 1, 52, 1), (52, 1, 52, 1), (0, 39, 53, 1), (39, 1, 53, 1), (40, 1, 53, 1), (41, 1, 53, 1), (42, 2, 53, 1), (44, 1, 53, 1), (45, 1, 53, 1), (46, 1, 53, 1), (47, 1, 53, 1), (48, 1, 53, 1), (49, 1, 53, 1), (50, 1, 53, 1), (51, 1, 53, 1), (52, 1, 53, 1), (53, 1, 53, 1), (0, 38, 54, 1), (38, 1, 54, 1), (39, 1, 54, 1), (40, 1, 54, 1), (41, 1, 54, 1), (42, 1, 54, 1), (43, 1, 54, 1), (44, 1, 54, 1), (45, 1, 54, 1)]

def fortyFiveCrossSplitTileRects_Mu : List (Nat × Nat × Nat × Nat) :=
  [(46, 1, 54, 1), (47, 1, 54, 1), (48, 1, 54, 1), (49, 1, 54, 1), (50, 1, 54, 1), (51, 1, 54, 1), (52, 1, 54, 1), (53, 1, 54, 1), (54, 1, 54, 1), (0, 38, 55, 1), (38, 1, 55, 1), (39, 1, 55, 1), (40, 1, 55, 1), (41, 1, 55, 1), (42, 1, 55, 1), (43, 1, 55, 1), (44, 1, 55, 1), (45, 1, 55, 1), (46, 1, 55, 1), (47, 1, 55, 1), (48, 1, 55, 1), (49, 1, 55, 1), (50, 1, 55, 1), (51, 1, 55, 1), (52, 1, 55, 1), (53, 1, 55, 1), (54, 1, 55, 1), (55, 1, 55, 1), (0, 39, 56, 1), (39, 1, 56, 1)]

def fortyFiveCrossSplitTileRects_Nu : List (Nat × Nat × Nat × Nat) :=
  [(40, 1, 56, 1), (41, 1, 56, 1), (42, 2, 56, 1), (44, 1, 56, 1), (45, 1, 56, 1), (46, 1, 56, 1), (47, 1, 56, 1), (48, 1, 56, 1), (49, 1, 56, 1), (50, 1, 56, 1), (51, 1, 56, 1), (52, 1, 56, 1), (53, 1, 56, 1), (54, 1, 56, 1), (55, 1, 56, 1), (56, 1, 56, 1), (0, 39, 57, 1), (39, 1, 57, 1), (40, 1, 57, 1), (41, 2, 57, 1), (43, 2, 57, 1), (45, 2, 57, 1), (47, 2, 57, 1), (49, 2, 57, 1), (51, 2, 57, 1), (53, 2, 57, 1), (55, 2, 57, 1), (57, 1, 57, 1), (0, 60, 58, 2), (0, 64, 60, 4)]

def fortyFiveCrossSplitAllTileRects : List (Nat × Nat × Nat × Nat) :=
  (((fortyFiveCrossSplitTileRects_Alpha ++ (fortyFiveCrossSplitTileRects_Beta ++ fortyFiveCrossSplitTileRects_Gamma)) ++ (fortyFiveCrossSplitTileRects_Delta ++ (fortyFiveCrossSplitTileRects_Epsilon ++ fortyFiveCrossSplitTileRects_Zeta))) ++ ((fortyFiveCrossSplitTileRects_Eta ++ (fortyFiveCrossSplitTileRects_Theta ++ fortyFiveCrossSplitTileRects_Iota)) ++ ((fortyFiveCrossSplitTileRects_Kappa ++ fortyFiveCrossSplitTileRects_Lambda) ++ (fortyFiveCrossSplitTileRects_Mu ++ fortyFiveCrossSplitTileRects_Nu))))

theorem fortyFiveCrossSplit_sz_cov_ok :
    checkRangeCovers 64 0 fortyFiveCrossSplitSizeChunks = true := by
  decide +kernel

theorem fortyFiveCrossSplit_sz_batch_ok :
    checkProductSizesBatch 1968 4892 64 trigesimalCrossSizes pentadecicTowerSizes
      fortyFiveCrossSplitSizes fortyFiveCrossSplitRowsPacked fortyFiveCrossSplitSizeChunks = true := by
  decide +kernel

theorem fortyFiveCrossSplit_symm_cov_ok :
    checkSymmBlocksCover 64 fortyFiveCrossSplitAllSymmBlocks = true := by
  decide +kernel

theorem fortyFiveCrossSplit_cov_ok :
    checkTileListCovers 64 fortyFiveCrossSplitAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
