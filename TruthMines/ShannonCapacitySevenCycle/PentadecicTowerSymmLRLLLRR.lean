import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLLLRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(14, 0), (14, 1), (14, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
