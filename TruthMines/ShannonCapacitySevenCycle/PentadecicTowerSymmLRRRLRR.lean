import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRRLRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(18, 6), (18, 7), (18, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
