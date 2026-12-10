import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLRLRRL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLRLRRR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLRRLLL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLRRLLR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLLRRLRL

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_tileNode_LRLL_ok
    (hCtx : ProductTileCtx 1295 107 4892 quinticPowerSepRPacked quinticPowerSepByA pentadecicTowerRowsPacked) :
    ∀ rect ∈ pentadecicTowerRectNode_LRLL,
      TileRectOK decicPrimarySepByA quinticPowerSepByA pentadecicTowerRowsPacked pentadecicTowerSepByA 4892 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLRLRRL_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLRLRRR_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLRRLLL_ok) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLRRLLR_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LLRRLRL_ok))))

end TruthMines.ShannonCapacitySevenCycle
