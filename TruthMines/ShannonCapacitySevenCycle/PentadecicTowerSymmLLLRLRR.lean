import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLRLRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(7, 5), (7, 6), (7, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
