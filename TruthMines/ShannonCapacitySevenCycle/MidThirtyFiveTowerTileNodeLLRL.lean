import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileLLLRR
import TruthMines.ShannonCapacitySevenCycle.MidThirtyFiveTowerTileLLRLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem midThirtyFiveTower_tileNode_LLRL_ok
    (hRows : ProductRowsBound 1229 107 386 midThirtyFiveTowerRowsPacked) :
    ∀ rect ∈ midThirtyFiveTowerRectNode_LLRL,
      TileRectOK trigesimalPrimarySepByA quinticPowerSepByA midThirtyFiveTowerRowsPacked midThirtyFiveTowerSepByA 386 rect :=
  (tileRectOK_append (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_LLLRR_ok) (tileRectOK_of_localShard hRows rfl midThirtyFiveTower_tiles_LLRLL_ok))

end TruthMines.ShannonCapacitySevenCycle
