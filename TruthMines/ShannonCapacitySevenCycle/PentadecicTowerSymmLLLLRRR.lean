import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLLRRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(6, 0), (6, 1), (6, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
