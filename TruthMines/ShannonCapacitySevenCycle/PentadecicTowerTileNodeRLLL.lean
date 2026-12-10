import TruthMines.ShannonCapacitySevenCycle.ShardHelpers
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerMetaCert
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLRLRRLR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLRLRRRL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLRLRRRR
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLRRLLLL
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerTileLRRLLLR

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_tileNode_RLLL_ok
    (hCtx : ProductTileCtx 1295 107 4892 quinticPowerSepRPacked quinticPowerSepByA pentadecicTowerRowsPacked) :
    ∀ rect ∈ pentadecicTowerRectNode_RLLL,
      TileRectOK decicPrimarySepByA quinticPowerSepByA pentadecicTowerRowsPacked pentadecicTowerSepByA 4892 rect :=
  (tileRectOK_append (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LRLRRLR_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LRLRRRL_ok)) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LRLRRRR_ok) (tileRectOK_append (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LRRLLLL_ok) (tileRectOK_of_batch hCtx rfl pentadecicTower_tiles_LRRLLLR_ok))))

end TruthMines.ShannonCapacitySevenCycle
