import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRLLLR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRLLRL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRLLRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRLRLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_LRLR_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_LRLR,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRLLLR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRLLRL_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRLLRR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRLRLL_ok)))

end TruthMines.ShannonCapacitySevenCycle
