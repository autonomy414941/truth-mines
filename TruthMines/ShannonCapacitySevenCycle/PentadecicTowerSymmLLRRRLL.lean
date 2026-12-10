import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRRRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(12, 6), (12, 7), (12, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
