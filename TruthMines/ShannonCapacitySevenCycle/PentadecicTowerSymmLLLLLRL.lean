import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLLLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(3, 0), (3, 1), (3, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
