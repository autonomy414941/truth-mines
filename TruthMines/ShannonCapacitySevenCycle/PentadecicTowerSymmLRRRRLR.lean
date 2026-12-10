import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRRRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(18, 12), (18, 13), (18, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
