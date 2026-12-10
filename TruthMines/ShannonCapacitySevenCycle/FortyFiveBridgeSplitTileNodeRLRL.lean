import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitMetaCert
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLRLRLR
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLRLRRL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridgeSplit_tileNode_RLRL_ok
    (hCtx : ProductTileCtx 818 107 76 quinticPowerSepRPacked quinticPowerSepByA fortyFiveBridgeSplitRowsPacked) :
    ∀ rect ∈ fortyFiveBridgeSplitRectNode_RLRL,
      TileRectOK quadragesimalWideSepByA quinticPowerSepByA fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSepByA 76 rect :=
  (tileRectOK_append (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LRLRLR_ok) (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LRLRRL_ok))

end TruthMines.ShannonCapacitySevenCycle
