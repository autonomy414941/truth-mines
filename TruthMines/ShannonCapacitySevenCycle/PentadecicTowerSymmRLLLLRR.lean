import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_RLLLLRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(19, 13), (19, 14), (19, 15)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
