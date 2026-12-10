import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLLLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(13, 8), (13, 9), (13, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
