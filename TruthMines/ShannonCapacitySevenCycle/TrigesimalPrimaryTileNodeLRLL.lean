import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryMetaCert
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLRRRL
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLLRRRR
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryTileLRLLLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalPrimary_tileNode_LRLL_ok
    (hCtx : ProductTileCtx 3571 107 1229 quinticPowerSepRPacked quinticPowerSepByA trigesimalPrimaryRowsPacked) :
    ∀ rect ∈ trigesimalPrimaryRectNode_LRLL,
      TileRectOK quarterCenturyTowerSepByA quinticPowerSepByA trigesimalPrimaryRowsPacked trigesimalPrimarySepByA 1229 rect :=
  (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLRRRL_ok) (tileRectOK_append (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LLRRRR_ok) (tileRectOK_of_batch hCtx rfl trigesimalPrimary_tiles_LRLLLL_ok)))

end TruthMines.ShannonCapacitySevenCycle
