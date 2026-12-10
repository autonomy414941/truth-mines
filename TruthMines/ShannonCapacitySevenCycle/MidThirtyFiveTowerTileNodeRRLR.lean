import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileRLRRL
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileRLRRR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem midThirtyFiveTower_tileNode_RRLR_ok
    (hRows : ProductRowsBound 1229 107 386 midThirtyFiveTowerRowsPacked) :
    ∀ rect ∈ midThirtyFiveTowerRectNode_RRLR,
      TileRectOK trigesimalPrimarySepByA quinticPowerSepByA midThirtyFiveTowerRowsPacked midThirtyFiveTowerSepByA 386 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_RLRRL_ok) (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_RLRRR_ok))

end TruthMines.ShannonCapacitySevenCycle
