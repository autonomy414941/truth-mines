import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileLRLLL
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileLRLLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem midThirtyFiveTower_tileNode_LRLR_ok
    (hRows : ProductRowsBound 1229 107 386 midThirtyFiveTowerRowsPacked) :
    ∀ rect ∈ midThirtyFiveTowerRectNode_LRLR,
      TileRectOK trigesimalPrimarySepByA quinticPowerSepByA midThirtyFiveTowerRowsPacked midThirtyFiveTowerSepByA 386 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_LRLLL_ok) (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_LRLLR_ok))

end TruthMines.ShannonCapacitySevenCycle
