import TruthMines.ShannonCapacitySevenCycle.FiveHundredTwentyFiveChainData
import TruthMines.ShannonCapacitySevenCycle.FourHundredEightyFiveChainData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalMixedData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def fiveHundredTwentyFiveChainSpecs : List TileSpec := [
  { uLo := 0, uCnt := 11, vLo := 0, V := 11, wBits := 6, actAvPacked := 0x7000600050004000300020001, bvGroups := [(0, 1), (1, 513), (2, 0x401), (3, 769), (4, 257), (5, 0x501), (6, 0x601), (7, 514), (8, 0x402), (9, 0x502), (10, 2), (11, 770), (12, 258), (13, 259), (14, 771), (15, 0x403), (16, 0x503), (17, 515), (18, 3), (19, 0x602), (20, 0x603), (21, 0x504), (22, 516), (23, 4), (24, 260), (25, 0x404), (26, 772), (27, 0x405), (28, 773), (29, 0x605000604), (30, 0x505), (31, 0x107000106), (32, 774), (33, 775), (34, 0x509000508000507), (35, 0x506), (36, 0x409000408000407), (37, 776), (38, 777), (39, 0x609000608000607), (40, 0x207000206), (41, 0x406), (42, 0x606), (43, 521), (44, 0x109000108), (45, 266), (46, 778), (47, 0x9000008000007000006000005), (48, 520), (49, 261), (50, 517), (51, 779), (52, 11), (53, 0x40b), (54, 267), (55, 523), (56, 0x50b), (57, 0x60b)], auHints := [(0, 0x30002), (1, 0x500040001), (2, 0x600040001), (3, 0x6000500030002), (4, 0x600040002), (5, 0x500040003), (6, 0)], buGroups := [(0, 1), (1, 3), (2, 5), (3, 4), (4, 2), (5, 6), (6, 7), (7, 3), (8, 5), (9, 6), (10, 1), (11, 4), (12, 2), (13, 2), (14, 4), (15, 5), (16, 6), (17, 3), (18, 1), (19, 7), (20, 7), (21, 6), (22, 3), (23, 1), (24, 2), (25, 5), (26, 4), (27, 5), (28, 4), (29, 7), (30, 6), (31, 2), (32, 4), (33, 4), (34, 6), (35, 6), (36, 5), (37, 4), (38, 4), (39, 7), (40, 3), (41, 5), (42, 7), (43, 3), (44, 2), (45, 2), (46, 4), (47, 1), (48, 3), (49, 2), (50, 3), (51, 4), (52, 1), (53, 5), (54, 2), (55, 3), (56, 6), (57, 7)] }
]

theorem fiveHundredTwentyFiveChain_meta_ok :
    checkTiledProductMeta 19 58 11 quadragesimalMixedSizes fourHundredEightyFiveChainSizes fiveHundredTwentyFiveChainSizes
      fourHundredEightyFiveChainSepRPacked fourHundredEightyFiveChainSepByA fiveHundredTwentyFiveChainRowsPacked fiveHundredTwentyFiveChainSepByA
      [(0, 11)] [(0, 11)] = true := by
  decide +kernel

theorem fiveHundredTwentyFiveChain_cov_ok :
    checkTileListCovers 11 (tileSpecRects fiveHundredTwentyFiveChainSpecs) = true := by
  decide +kernel

theorem fiveHundredTwentyFiveChain_tiles_ok :
    checkProductTileBatch quadragesimalMixedSepByA fourHundredEightyFiveChainSepRPacked fiveHundredTwentyFiveChainRowsPacked
      fiveHundredTwentyFiveChainSepByA 11 fiveHundredTwentyFiveChainSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
