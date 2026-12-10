import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRLRRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(11, 0), (11, 1), (11, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
