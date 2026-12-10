import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLLRRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(5, 3), (5, 4), (5, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
