import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_RLLLLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(19, 8), (19, 9), (19, 10), (19, 11), (19, 12)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
