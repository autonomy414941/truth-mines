import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLRLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(7, 2), (7, 3), (7, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
