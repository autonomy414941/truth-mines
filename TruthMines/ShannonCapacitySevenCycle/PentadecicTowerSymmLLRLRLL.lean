import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRLRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(10, 5), (10, 6), (10, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
