import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRRLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(12, 0), (12, 1), (12, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
