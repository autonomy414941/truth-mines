import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRLLRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(10, 2), (10, 3), (10, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
