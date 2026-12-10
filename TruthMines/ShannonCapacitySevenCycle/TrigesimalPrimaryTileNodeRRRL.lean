import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRLLRL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRLLRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRLRLL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRLRLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_RRRL_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_RRRL,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRLLRL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRLLRR_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRLRLL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRLRLR_ok)))

end TruthMines.ShannonCapacitySevenCycle
