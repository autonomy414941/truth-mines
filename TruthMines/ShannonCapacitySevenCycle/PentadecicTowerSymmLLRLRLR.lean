import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRLRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(10, 8), (10, 9), (10, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
