module

public import TruthMines.Results.ShannonCapacitySevenCycle.CompactTileEvaluator
public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
public import TruthMines.Results.ShannonCapacitySevenCycle.MidThirtyFiveTowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.QuinticPowerData
public import TruthMines.Results.ShannonCapacitySevenCycle.TrigesimalPrimaryData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def midThirtyFiveTower_specs_Beta_Alpha : List CompactTileSpec := [
  { uLo := 0, uCnt := 386, vLo := 384, V := 2, wBits := 4, actAvPacked := 0x4cd04c0000b000a, auPacked := 0x4cd04c204c0003400320031002f002e000b000a, bvGroups := [(1, 0x302000201), (2, 2), (3, 0x101000002)], buGroups := [(1, 0x4cd04c204c0003400320031002f), (2, 0xb000a), (3, 0xb000a), (4, 46), (5, 46)] }
]

theorem midThirtyFiveTower_tileSub_Beta_Alpha_ok :
    checkCompactTileBatch trigesimalPrimarySepByA quinticPowerSepByA midThirtyFiveTowerRowsPacked midThirtyFiveTowerSepByA 386 midThirtyFiveTower_specs_Beta_Alpha = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
