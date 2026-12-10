import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileRLLLRLL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileRLLLRLR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileRLLLRRL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileRLLLRRR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileRLLRLLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_tileNode_RRLL_ok
    (hCtx : ProductTileCtx 1295 107 4892 quinticPowerSepRPacked quinticPowerSepByA pentadecicTowerRowsPacked) :
    ∀ rect ∈ pentadecicTowerRectNode_RRLL,
      TileRectOK decicPrimarySepByA quinticPowerSepByA pentadecicTowerRowsPacked pentadecicTowerSepByA 4892 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_RLLLRLL_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_RLLLRLR_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_RLLLRRL_ok) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_RLLLRRR_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_RLLRLLL_ok))))

end TruthMines.ShannonCapacitySevenCycle
