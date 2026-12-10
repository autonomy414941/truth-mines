import TruthMines.ShannonCapacitySevenCycle.FortyFiveCrossSplitData
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def fortyFiveCrossSplitSpecs_LLLLLLLL : List TileSpec := [
  { uLo := 0, uCnt := 8, vLo := 0, V := 8, wBits := 5, actAvPacked := 0xa000900080007000600050004000300020001, bvGroups := [(0, 1), (1, 0x708000607000506000405000304000203000102), (2, 0x908000807000401000302000202000103), (3, 0x807000501000302000202000104), (4, 0x301000105), (5, 0x201000106)], auHints := [(0, 0x60005), (1, 0x90006000500040003), (2, 0x500040002), (3, 0x80007000600030002), (4, 0x80007000300020001), (5, 0x7000400020001), (6, 0x8000600050004), (7, 0x700050004), (8, 0xa0002), (9, 9)], buGroups := [(0, 1), (1, 0x8000700060005000400030002), (2, 0xa00090005000400030002), (3, 0x90006000400030002), (4, 0x40002), (5, 0x30002)] },
  { uLo := 0, uCnt := 9, vLo := 8, V := 1, wBits := 3, actAvPacked := 0xa0004, bvGroups := [(1, 1), (3, 257)], auHints := [(1, 1), (3, 0), (5, 1), (6, 1), (7, 1), (8, 2), (9, 0)], buGroups := [(1, 0x8000700060004), (2, 0xa0009), (3, 0xa0009), (5, 2)] }
]

theorem fortyFiveCrossSplit_tiles_LLLLLLLL_ok :
    checkProductTileBatch trigesimalCrossSepByA pentadecicTowerSepRPacked fortyFiveCrossSplitRowsPacked
      fortyFiveCrossSplitSepByA 64 fortyFiveCrossSplitSpecs_LLLLLLLL = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
