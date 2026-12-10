import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData
import TruthMines.ShannonCapacitySevenCycle.FiftyFiveCrossData
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def fiftyFiveCrossSpecs : List TileSpec := [
  { uLo := 0, uCnt := 20, vLo := 0, V := 20, wBits := 5, actAvPacked := 0x1e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a000900080007000600050004000300020001, bvGroups := [(0, 0x110d000001), (1, 0x1d14001c13001b12001a1100171000160f00150e00100c000f0b000e0a000d09000c08000b07000806000705000604000503000402), (2, 0x191100181400181200150d000a0500090c00090b000909000907000904000401), (3, 0x191300191000181400181200160d000a0a000a08000a0600090c00090b000909000907000904000501), (4, 0x140d00120e000301000102), (5, 0x130d00120f000201000103)], auHints := [(0, 0x60005), (1, 0xa0006000500040003), (2, 0x500040002), (3, 0x600030002), (4, 0x110010000e000c00080007000300020001), (5, 0x110010000f000e000d000c00090007000400020001), (6, 0x9000800060005), (7, 0x110010000f000e000d000c000900070005), (8, 0x800070006), (9, 0xb0002), (10, 10), (11, 0xf000d000800060005), (12, 0x11000c00080006), (13, 0xf000800060005), (14, 0x10000e000c00080006), (15, 0xf000800060005), (16, 0xd000800060005), (17, 0x170016), (18, 0x190017001600150014), (19, 0x1600150013), (20, 0x1700140013), (21, 0x1e001c001b001400130012), (22, 0x1e001d001c0018001500130012), (23, 0x1c001b0017), (24, 0x1a0013), (25, 25), (26, 0x1e001d001c00180016), (27, 0x1b001800170016), (28, 0x1e001b0017), (29, 0x1d001b00170016)], buGroups := [(0, 0x120001), (1, 0x1e001d001c001b00180017001600110010000f000e000d000c00090008000700060005), (2, 0x1a00190016000b000a0005), (3, 0x1a00190017000b000a0006), (4, 0x15001300040002), (5, 0x14001300030002)] }
]

theorem fiftyFiveCross_meta_ok :
    checkTiledProductMeta 30 1295 20 fortyFiveBridgeSizes decicPrimarySizes fiftyFiveCrossSizes
      decicPrimarySepRPacked decicPrimarySepByA fiftyFiveCrossRowsPacked fiftyFiveCrossSepByA
      [(0, 20)] [(0, 20)] = true := by
  decide +kernel

theorem fiftyFiveCross_cov_ok :
    checkTileListCovers 20 (tileSpecRects fiftyFiveCrossSpecs) = true := by
  decide +kernel

theorem fiftyFiveCross_tiles_ok :
    checkProductTileBatch fortyFiveBridgeSepByA decicPrimarySepRPacked fiftyFiveCrossRowsPacked
      fiftyFiveCrossSepByA 20 fiftyFiveCrossSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
