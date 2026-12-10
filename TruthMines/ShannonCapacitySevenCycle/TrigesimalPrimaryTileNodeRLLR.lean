import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLLLLL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLLLLR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLLLRL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLLLRR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_RLLR_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_RLLR,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLLLLL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLLLLR_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLLLRL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLLLRR_ok)))

end TruthMines.ShannonCapacitySevenCycle
