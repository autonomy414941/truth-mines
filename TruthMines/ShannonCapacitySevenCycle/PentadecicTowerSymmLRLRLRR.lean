import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLRLRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(15, 9), (15, 10), (15, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
