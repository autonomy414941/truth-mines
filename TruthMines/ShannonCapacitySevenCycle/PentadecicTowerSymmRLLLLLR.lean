import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_RLLLLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(19, 5), (19, 6), (19, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
