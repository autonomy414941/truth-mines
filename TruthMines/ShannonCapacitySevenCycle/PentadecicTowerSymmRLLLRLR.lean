import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_RLLLRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(19, 19)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
