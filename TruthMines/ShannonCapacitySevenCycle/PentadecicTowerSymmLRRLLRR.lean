import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRLLRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(17, 0), (17, 1), (17, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
