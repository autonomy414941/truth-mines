import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRLRRL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRLRRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRRLLL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileRRRLLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_RRRR_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_RRRR,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRLRRL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRLRRR_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRRLLL_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_RRRLLR_ok)))

end TruthMines.ShannonCapacitySevenCycle
