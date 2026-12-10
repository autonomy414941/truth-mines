import TruthMines.ShannonCapacitySevenCycle.HundredSeventyFiveChainData
import TruthMines.ShannonCapacitySevenCycle.HundredThirtyFiveChainData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalMixedData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def hundredSeventyFiveChainSpecs : List TileSpec := [
  { uLo := 0, uCnt := 21, vLo := 0, V := 21, wBits := 7, actAvPacked := 0x1200110010000f000e000d000c000b000a000900080007000600050004000300020001, bvGroups := [(0, 0x401), (1, 0x501), (2, 257), (3, 1), (4, 513), (5, 769), (6, 0x40c000402), (7, 770), (8, 0x50c00050b000509000507000505000502), (9, 0x60c00060b000609000607000606000605000602), (10, 771), (11, 0x504000503000408), (12, 772), (13, 773), (14, 0x409000406000405), (15, 0x506), (16, 774), (17, 776), (18, 0x30a000309), (19, 0x40a), (20, 0x40b000407), (21, 775), (22, 780), (23, 0x20d00010e), (24, 781), (25, 782), (26, 0x91000090f), (27, 0xb0f), (28, 0x71200071000070f), (29, 0x101100100f), (30, 0xd12000d10000d0f), (31, 0x80f), (32, 0xe12000e10000e0f), (33, 0xc12000c10000c0f), (34, 0xa12000a10000a0f), (35, 0x1112001014001013000f10000f0f), (36, 0xb10), (37, 0x812000810), (38, 0x915000913000811), (39, 0xb11), (40, 0xb14000b13), (41, 0xb12), (42, 0x912)], auHints := [(0, 0x30002), (1, 0x500040001), (2, 0x600040001), (3, 0x6000500030002), (4, 0x600040002), (5, 0x500040003), (6, 0), (7, 0xa0009), (8, 0x11000f000e000d000c0008), (9, 0x1200110010000e000c000b0008), (10, 0x11000f000e000d000c000a), (11, 0xd000b000a0009), (12, 0x1200110010000e000c000b0009), (13, 0xf000d000b000a0009), (14, 0x1200110010000e000b0009), (15, 0x11000f000d000a), (16, 0x10000f000d000b000a0009), (17, 0xf000d000a)], buGroups := [(0, 5), (1, 6), (2, 2), (3, 1), (4, 3), (5, 4), (6, 5), (7, 4), (8, 6), (9, 7), (10, 4), (11, 0x60005), (12, 4), (13, 4), (14, 5), (15, 6), (16, 4), (17, 4), (18, 4), (19, 5), (20, 5), (21, 4), (22, 4), (23, 0x30002), (24, 4), (25, 4), (26, 10), (27, 12), (28, 8), (29, 17), (30, 14), (31, 9), (32, 15), (33, 13), (34, 11), (35, 0x1200110010), (36, 12), (37, 9), (38, 0xa0009), (39, 12), (40, 12), (41, 12), (42, 10)] }
]

theorem hundredSeventyFiveChain_meta_ok :
    checkTiledProductMeta 19 43 21 quadragesimalMixedSizes hundredThirtyFiveChainSizes hundredSeventyFiveChainSizes
      hundredThirtyFiveChainSepRPacked hundredThirtyFiveChainSepByA hundredSeventyFiveChainRowsPacked hundredSeventyFiveChainSepByA
      [(0, 21)] [(0, 21)] = true := by
  decide +kernel

theorem hundredSeventyFiveChain_cov_ok :
    checkTileListCovers 21 (tileSpecRects hundredSeventyFiveChainSpecs) = true := by
  decide +kernel

theorem hundredSeventyFiveChain_tiles_ok :
    checkProductTileBatch quadragesimalMixedSepByA hundredThirtyFiveChainSepRPacked hundredSeventyFiveChainRowsPacked
      hundredSeventyFiveChainSepByA 21 hundredSeventyFiveChainSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
