import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRRLRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(12, 3), (12, 4), (12, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
