import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRLLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(16, 11), (16, 12), (16, 13)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
