import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileLLRLR
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileLLRRL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem midThirtyFiveTower_tileNode_LLRR_ok
    (hRows : ProductRowsBound 1229 107 386 midThirtyFiveTowerRowsPacked) :
    ∀ rect ∈ midThirtyFiveTowerRectNode_LLRR,
      TileRectOK trigesimalPrimarySepByA quinticPowerSepByA midThirtyFiveTowerRowsPacked midThirtyFiveTowerSepByA 386 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_LLRLR_ok) (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_LLRRL_ok))

end TruthMines.ShannonCapacitySevenCycle
