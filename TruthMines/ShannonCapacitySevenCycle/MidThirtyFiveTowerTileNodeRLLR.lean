import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileLRRRR
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileRLLLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem midThirtyFiveTower_tileNode_RLLR_ok
    (hRows : ProductRowsBound 1229 107 386 midThirtyFiveTowerRowsPacked) :
    ∀ rect ∈ midThirtyFiveTowerRectNode_RLLR,
      TileRectOK trigesimalPrimarySepByA quinticPowerSepByA midThirtyFiveTowerRowsPacked midThirtyFiveTowerSepByA 386 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_LRRRR_ok) (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_RLLLL_ok))

end TruthMines.ShannonCapacitySevenCycle
