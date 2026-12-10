import TruthMines.ShannonCapacitySevenCycle.FortyFiveCrossData
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
import TruthMines.ShannonCapacitySevenCycle.OctogesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def octogesimalCrossSpecs : List TileSpec := [
  { uLo := 0, uCnt := 21, vLo := 0, V := 21, wBits := 5, actAvPacked := 0x1c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a000900080007000600050004000300020001, bvGroups := [(11, 0xe0c000001), (15, 0x110c000f0d000301000102), (16, 0x100c000f0e000201000103), (17, 0x1b15001a1400191300181100171200161000130e00120d00110f000d0a000c09000b0700080600070b00070500060b000604000503000402000308), (18, 0x151100141400141300141200120c000a0b000a0500090b00090a000907000904000401), (19, 0x151500151000150f00141400141300141200130c000a09000a08000a0600090b00090a000907000904000501)], auHints := [(0, 0x60005), (1, 0xa0006000500040003), (2, 0x500040002), (3, 0xe000c0008000600030002), (4, 0xe000c00080007000300020001), (5, 0xe000d000c00090007000400020001), (6, 0x9000800060005), (7, 0xe000d000c0009000700050004), (8, 0x800070006), (9, 0xb0002), (10, 10), (11, 0x8000600050004), (12, 0xe00080006), (13, 0xd0008000600050004), (14, 0x140013), (15, 0x150014001300120011), (16, 0x1300120010), (17, 0x190018001400110010), (18, 0x1b001a0019001800110010000f), (19, 0x1c001b001a0018001700120010000f), (20, 0x160010), (21, 21), (22, 0x1a00190014), (23, 0x19001400130012), (24, 0x1c001b001a0018001700130012), (25, 0x19001700140013), (26, 0x1c001900140013), (27, 0x1b00190014)], buGroups := [(11, 0xf0001), (15, 0x12001000040002), (16, 0x11001000030002), (17, 0x1c001b001a001900180017001400130012000e000d000c000900080007000600050004), (18, 0x1600150013000b000a0005), (19, 0x1600150014000b000a0006)] }
]

theorem octogesimalCross_meta_ok :
    checkTiledProductMeta 28 386 21 fortyFiveCrossSizes midThirtyFiveTowerSizes octogesimalCrossSizes
      midThirtyFiveTowerSepRPacked midThirtyFiveTowerSepByA octogesimalCrossRowsPacked octogesimalCrossSepByA
      [(0, 21)] [(0, 21)] = true := by
  decide +kernel

theorem octogesimalCross_cov_ok :
    checkTileListCovers 21 (tileSpecRects octogesimalCrossSpecs) = true := by
  decide +kernel

theorem octogesimalCross_tiles_ok :
    checkProductTileBatch fortyFiveCrossSepByA midThirtyFiveTowerSepRPacked octogesimalCrossRowsPacked
      octogesimalCrossSepByA 21 octogesimalCrossSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
