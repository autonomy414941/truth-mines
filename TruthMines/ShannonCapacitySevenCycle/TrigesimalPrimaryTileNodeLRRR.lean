import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRRLLR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRRLRL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRRLRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRRRLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_LRRR_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_LRRR,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRRLLR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRRLRL_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRRLRR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRRRLL_ok)))

end TruthMines.ShannonCapacitySevenCycle
