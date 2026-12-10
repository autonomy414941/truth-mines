import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLLRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(14, 6), (14, 7), (14, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
