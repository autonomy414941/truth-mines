import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLRLRR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLRRLL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLRRLR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLRRRL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLLRRRR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_tileNode_LLRL_ok
    (hCtx : ProductTileCtx 1295 107 4892 quinticPowerSepRPacked quinticPowerSepByA pentadecicTowerRowsPacked) :
    ∀ rect ∈ pentadecicTowerRectNode_LLRL,
      TileRectOK decicPrimarySepByA quinticPowerSepByA pentadecicTowerRowsPacked pentadecicTowerSepByA 4892 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLRLRR_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLRRLL_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLRRLR_ok) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLRRRL_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLLRRRR_ok))))

end TruthMines.ShannonCapacitySevenCycle
