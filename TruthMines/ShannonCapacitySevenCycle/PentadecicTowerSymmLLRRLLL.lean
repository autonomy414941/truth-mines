import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRRLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(11, 6), (11, 7), (11, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
