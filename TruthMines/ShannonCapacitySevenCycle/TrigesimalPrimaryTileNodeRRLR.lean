import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLRRRL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLRRRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRLLLL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRLLLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_RRLR_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_RRLR,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLRRRL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLRRRR_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRLLLL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRLLLR_ok)))

end TruthMines.ShannonCapacitySevenCycle
