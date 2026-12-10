import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLLLLL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLLLLR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLLLRL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_LLLL_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_LLLL,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLLLLL_ok) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLLLLR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLLLRL_ok)))

end TruthMines.ShannonCapacitySevenCycle
