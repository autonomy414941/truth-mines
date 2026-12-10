import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLRRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(15, 15), (16, 0), (16, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
