import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRLLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(9, 6), (9, 7), (9, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
