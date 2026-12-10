import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLLLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(2, 0), (2, 1), (2, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
