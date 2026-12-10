import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRRLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(11, 9), (11, 10), (11, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
