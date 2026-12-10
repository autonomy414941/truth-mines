import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitMetaCert
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLRLLRR
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLRLRLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridgeSplit_tileNode_RLLR_ok
    (hCtx : ProductTileCtx 818 107 76 quinticPowerSepRPacked quinticPowerSepByA fortyFiveBridgeSplitRowsPacked) :
    ∀ rect ∈ fortyFiveBridgeSplitRectNode_RLLR,
      TileRectOK quadragesimalWideSepByA quinticPowerSepByA fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSepByA 76 rect :=
  (tileRectOK_append (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LRLLRR_ok) (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LRLRLL_ok))

end TruthMines.ShannonCapacitySevenCycle
