import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLRLRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLRRLL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRLRRLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_RRLL_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_RRLL,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLRLRR_ok) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLRRLL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RLRRLR_ok)))

end TruthMines.ShannonCapacitySevenCycle
