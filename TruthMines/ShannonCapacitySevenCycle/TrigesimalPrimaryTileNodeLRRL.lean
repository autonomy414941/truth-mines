import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRLRLR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRLRRL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRLRRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRRLLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_LRRL_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_LRRL,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRLRLR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRLRRL_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRLRRR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRRLLL_ok)))

end TruthMines.ShannonCapacitySevenCycle
