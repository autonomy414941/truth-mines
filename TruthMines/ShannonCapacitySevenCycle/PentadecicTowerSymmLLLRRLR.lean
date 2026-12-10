import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLRRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(8, 3), (8, 4), (8, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
