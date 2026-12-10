import TruthMines.ShannonCapacitySevenCycle.FiveHundredEightyChainData
import TruthMines.ShannonCapacitySevenCycle.OctogesimalMixedData
import TruthMines.ShannonCapacitySevenCycle.SixHundredSixtyChainData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def sixHundredSixtyChainSpecs : List TileSpec := [
  { uLo := 0, uCnt := 7, vLo := 0, V := 7, wBits := 6, actAvPacked := 0x10000b000a0009000800070005000300020001, bvGroups := [(0, 0x301000102), (1, 2), (2, 259), (3, 0x404), (4, 517), (5, 0x504000006), (6, 0x401), (7, 771), (8, 0x304000206), (9, 0x603), (10, 5), (11, 0x703), (12, 260), (13, 515), (14, 257), (15, 514), (16, 0x602), (17, 3), (18, 0x903), (19, 0x605), (20, 0x702), (21, 0x805000302), (22, 263)], auHints := [(0, 0x30002), (1, 0x90008000500040001), (2, 0x80007000600050001), (4, 0x80007000600050002), (6, 0x6000400030002), (7, 0x9000500040003), (8, 0x9000800040003), (9, 0x7000400030002), (10, 0x700060002), (15, 0)], buGroups := [(0, 0x50002), (1, 1), (2, 2), (3, 7), (4, 3), (5, 0x80001), (6, 7), (7, 5), (8, 0x50003), (9, 9), (10, 1), (11, 10), (12, 2), (13, 3), (14, 2), (15, 3), (16, 9), (17, 1), (18, 16), (19, 9), (20, 10), (21, 0xb0005), (22, 2)] }
]

theorem sixHundredSixtyChain_meta_ok :
    checkTiledProductMeta 28 23 7 octogesimalMixedSizes fiveHundredEightyChainSizes sixHundredSixtyChainSizes
      fiveHundredEightyChainSepRPacked fiveHundredEightyChainSepByA sixHundredSixtyChainRowsPacked sixHundredSixtyChainSepByA
      [(0, 7)] [(0, 7)] = true := by
  decide +kernel

theorem sixHundredSixtyChain_cov_ok :
    checkTileListCovers 7 (tileSpecRects sixHundredSixtyChainSpecs) = true := by
  decide +kernel

theorem sixHundredSixtyChain_tiles_ok :
    checkProductTileBatch octogesimalMixedSepByA fiveHundredEightyChainSepRPacked sixHundredSixtyChainRowsPacked
      sixHundredSixtyChainSepByA 7 sixHundredSixtyChainSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
