import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLLRRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(14, 12), (14, 13), (14, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
