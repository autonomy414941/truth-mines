import TruthMines.ShannonCapacitySevenCycle.FiftyFiveRefinedMixedData
import TruthMines.ShannonCapacitySevenCycle.HundredThirtyFiveChainData
import TruthMines.ShannonCapacitySevenCycle.OctogesimalMixedData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def hundredThirtyFiveChainSpecs : List TileSpec := [
  { uLo := 0, uCnt := 43, vLo := 0, V := 43, wBits := 5, actAvPacked := 0x1c001b001a0019001800170016001500140013001200110010, bvGroups := [(0, 0x40300011000010c000107000104), (1, 0x90700081a00081400080f00051000050c000506000218000101), (2, 0xa10000a0900081900061500060f000607000606000102), (3, 0x70500020a000206000117000112000108), (4, 0x70300030c), (5, 0x60300030400021700021600020e00010d00001100000b), (6, 0xa17000a0800091100081300080e00061200050d00050b00031900021a), (7, 0x605000302000201), (8, 0x71800031500030f000309), (9, 0x310000307), (10, 0xc26000c2000011d), (11, 0x91c00082800052a00052500022b000227000220000122), (12, 0xa2a00082900062500061c000123), (13, 0x62600062000031d), (14, 0xb1b00032300021f), (15, 0x32400021e), (16, 0x62b00061b000221), (17, 0xb26), (18, 0xb27), (19, 0xb2b), (20, 0xb20)], auHints := [(15, 0), (16, 0x40003), (17, 0xc000b0009000800070002), (18, 0xd000c000a00090008000600050002), (19, 0x800070004), (20, 0xb000900070004), (21, 0xd000c000a00090008000600050003), (22, 0x7000500040003), (23, 0x7000600040003), (24, 0x70004), (25, 0x60003), (26, 0xd000700040003), (27, 0xc00070004)], buGroups := [(0, 0x140011), (1, 0x190018001500120011), (2, 0x1a001800160011), (3, 0x1700120011), (4, 0x170013), (5, 0x160013001200110010), (6, 0x1a001900180016001500130012), (7, 0x1600130012), (8, 0x170013), (9, 19), (10, 0x1c0011), (11, 0x190018001500120011), (12, 0x1a001800160011), (13, 0x160013), (14, 0x1b00130012), (15, 0x130012), (16, 0x160012), (17, 27), (18, 27), (19, 27), (20, 27)] }
]

theorem hundredThirtyFiveChain_meta_ok :
    checkTiledProductMeta 28 21 43 octogesimalMixedSizes fiftyFiveRefinedMixedSizes hundredThirtyFiveChainSizes
      fiftyFiveRefinedMixedSepRPacked fiftyFiveRefinedMixedSepByA hundredThirtyFiveChainRowsPacked hundredThirtyFiveChainSepByA
      [(0, 43)] [(0, 43)] = true := by
  decide +kernel

theorem hundredThirtyFiveChain_cov_ok :
    checkTileListCovers 43 (tileSpecRects hundredThirtyFiveChainSpecs) = true := by
  decide +kernel

theorem hundredThirtyFiveChain_tiles_ok :
    checkProductTileBatch octogesimalMixedSepByA fiftyFiveRefinedMixedSepRPacked hundredThirtyFiveChainRowsPacked
      hundredThirtyFiveChainSepByA 43 hundredThirtyFiveChainSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
