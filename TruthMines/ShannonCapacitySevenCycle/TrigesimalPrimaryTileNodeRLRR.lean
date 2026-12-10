import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLLRRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLRLLL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLRLLR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLRLRL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_RLRR_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_RLRR,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLLRRR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLRLLL_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLRLLR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLRLRL_ok)))

end TruthMines.ShannonCapacitySevenCycle
