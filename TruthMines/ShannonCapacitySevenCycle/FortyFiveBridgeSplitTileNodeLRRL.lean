import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitMetaCert
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLLRRLL
import TruthMines.ShannonCapacitySevenCycle.FortyFiveBridgeSplitTileLLRRLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem fortyFiveBridgeSplit_tileNode_LRRL_ok
    (hCtx : ProductTileCtx 818 107 76 quinticPowerSepRPacked quinticPowerSepByA fortyFiveBridgeSplitRowsPacked) :
    ∀ rect ∈ fortyFiveBridgeSplitRectNode_LRRL,
      TileRectOK quadragesimalWideSepByA quinticPowerSepByA fortyFiveBridgeSplitRowsPacked fortyFiveBridgeSplitSepByA 76 rect :=
  (tileRectOK_append (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LLRRLL_ok) (tileRectOK_of_batch hCtx rfl fortyFiveBridgeSplit_tiles_LLRRLR_ok))

end TruthMines.ShannonCapacitySevenCycle
