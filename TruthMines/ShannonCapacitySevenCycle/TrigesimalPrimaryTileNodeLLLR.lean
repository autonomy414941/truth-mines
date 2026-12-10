import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLLLRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLLRLL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLLRLR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLLRRL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_LLLR_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_LLLR,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLLLRR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLLRLL_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLLRLR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLLRRL_ok)))

end TruthMines.ShannonCapacitySevenCycle
