import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLRLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(6, 6), (7, 0), (7, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
