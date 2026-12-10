import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLRRRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(9, 0), (9, 1), (9, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
