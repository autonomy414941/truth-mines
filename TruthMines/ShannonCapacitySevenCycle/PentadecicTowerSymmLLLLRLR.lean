import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLLRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(5, 0), (5, 1), (5, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
