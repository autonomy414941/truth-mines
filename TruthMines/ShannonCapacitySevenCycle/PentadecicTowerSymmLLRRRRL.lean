import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRRRRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(12, 12), (13, 0), (13, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
