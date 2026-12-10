import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitMetaCert
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLLRLRL
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLLRLRR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridgeSplit_tileNode_LRLR_ok
    (hCtx : ProductTileCtx 818 107 76 quinticPowerSepRPacked quinticPowerSepByA fortyFiveBridgeSplitRowsPacked) :
    ∀ rect ∈ fortyFiveBridgeSplitRectNode_LRLR,
      TileRectOK quadragesimalWideSepByA quinticPowerSepByA fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSepByA 76 rect :=
  (tileRectOK_append (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LLRLRL_ok) (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LLRLRR_ok))

end TruthMines.ShannonCapacitySevenCycle
