import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLLRRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(14, 9), (14, 10), (14, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
