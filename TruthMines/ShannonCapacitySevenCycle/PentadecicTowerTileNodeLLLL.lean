import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLLLLL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLLLLR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLLLRL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLLLRR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLLRLL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_tileNode_LLLL_ok
    (hCtx : ProductTileCtx 1295 107 4892 quinticPowerSepRPacked quinticPowerSepByA pentadecicTowerRowsPacked) :
    ∀ rect ∈ pentadecicTowerRectNode_LLLL,
      TileRectOK decicPrimarySepByA quinticPowerSepByA pentadecicTowerRowsPacked pentadecicTowerSepByA 4892 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLLLLL_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLLLLR_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLLLRL_ok) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLLLRR_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLLRLL_ok))))

end TruthMines.ShannonCapacitySevenCycle
