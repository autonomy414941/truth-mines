import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLLRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(14, 3), (14, 4), (14, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
