import TruthMines.ShannonCapacitySevenCycle.FiftyFiveMixedData
import TruthMines.ShannonCapacitySevenCycle.FiveHundredEightyChainData
import TruthMines.ShannonCapacitySevenCycle.FiveHundredTwentyFiveChainData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def fiveHundredEightyChainSpecs : List TileSpec := [
  { uLo := 0, uCnt := 23, vLo := 0, V := 23, wBits := 4, actAvPacked := 0x10000900080007000600050004000300020001, bvGroups := [(0, 0x60900060400050100040700040500040300020b00020800010a000102000006), (1, 0x30400030300010d00010c), (2, 0x30e00030700020c00010f), (3, 0x810000412000308000111000002), (4, 0x710), (5, 0x60500030a00011400000b), (6, 0x613), (7, 0x417000216000115), (8, 780), (9, 0x910), (10, 773)], auHints := [(0, 0x30002), (1, 0xa00080006000500040001), (2, 0xa00090008000700040001), (3, 0x7000500030002), (4, 0xa00090008000700040002), (5, 0x70002), (6, 0x6000500040003), (7, 0x9000500030002), (8, 0xa000800050003), (15, 0x9000500030002)], buGroups := [(0, 0x700060005000300020001), (1, 0x40002), (2, 0x400030002), (3, 0x90005000400020001), (4, 8), (5, 0x7000400020001), (6, 7), (7, 0x500030002), (8, 4), (9, 16), (10, 4)] }
]

theorem fiveHundredEightyChain_meta_ok :
    checkTiledProductMeta 28 11 23 fiftyFiveMixedSizes fiveHundredTwentyFiveChainSizes fiveHundredEightyChainSizes
      fiveHundredTwentyFiveChainSepRPacked fiveHundredTwentyFiveChainSepByA fiveHundredEightyChainRowsPacked fiveHundredEightyChainSepByA
      [(0, 23)] [(0, 23)] = true := by
  decide +kernel

theorem fiveHundredEightyChain_cov_ok :
    checkTileListCovers 23 (tileSpecRects fiveHundredEightyChainSpecs) = true := by
  decide +kernel

theorem fiveHundredEightyChain_tiles_ok :
    checkProductTileBatch fiftyFiveMixedSepByA fiveHundredTwentyFiveChainSepRPacked fiveHundredEightyChainRowsPacked
      fiveHundredEightyChainSepByA 23 fiveHundredEightyChainSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
