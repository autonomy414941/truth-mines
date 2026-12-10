import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_RLLLLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(19, 2), (19, 3), (19, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
