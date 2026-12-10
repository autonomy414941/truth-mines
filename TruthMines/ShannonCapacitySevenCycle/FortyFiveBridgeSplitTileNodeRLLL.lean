import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitMetaCert
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLRLLLR
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLRLLRL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridgeSplit_tileNode_RLLL_ok
    (hCtx : ProductTileCtx 818 107 76 quinticPowerSepRPacked quinticPowerSepByA fortyFiveBridgeSplitRowsPacked) :
    ∀ rect ∈ fortyFiveBridgeSplitRectNode_RLLL,
      TileRectOK quadragesimalWideSepByA quinticPowerSepByA fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSepByA 76 rect :=
  (tileRectOK_append (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LRLLLR_ok) (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LRLLRL_ok))

end TruthMines.ShannonCapacitySevenCycle
