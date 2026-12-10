import TruthMines.ShannonCapacitySevenCycle.QuadragesimalMixedData
import TruthMines.ShannonCapacitySevenCycle.SevenHundredRootData
import TruthMines.ShannonCapacitySevenCycle.SixHundredSixtyChainData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def sevenHundredRootSpecs : List TileSpec := [
  { uLo := 0, uCnt := 1, vLo := 0, V := 1, wBits := 6, actAvPacked := 0x7000600050004000300020001, bvGroups := [(0, 513), (1, 0x401), (2, 769), (3, 257), (4, 0x501), (5, 1), (6, 0x601)], auHints := [(0, 0x30002), (1, 0x500040001), (2, 0x600040001), (3, 0x6000500030002), (4, 0x600040002), (5, 0x500040003), (6, 0)], buGroups := [(0, 3), (1, 5), (2, 4), (3, 2), (4, 6), (5, 1), (6, 7)] }
]

theorem sevenHundredRoot_meta_ok :
    checkTiledProductMeta 19 7 1 quadragesimalMixedSizes sixHundredSixtyChainSizes sevenHundredRootSizes
      sixHundredSixtyChainSepRPacked sixHundredSixtyChainSepByA sevenHundredRootRowsPacked sevenHundredRootSepByA
      [(0, 1)] [(0, 1)] = true := by
  decide +kernel

theorem sevenHundredRoot_cov_ok :
    checkTileListCovers 1 (tileSpecRects sevenHundredRootSpecs) = true := by
  decide +kernel

theorem sevenHundredRoot_tiles_ok :
    checkProductTileBatch quadragesimalMixedSepByA sixHundredSixtyChainSepRPacked sevenHundredRootRowsPacked
      sevenHundredRootSepByA 1 sevenHundredRootSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
