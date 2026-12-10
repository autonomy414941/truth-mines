import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRRRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(12, 9), (12, 10), (12, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
