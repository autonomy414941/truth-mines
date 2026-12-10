import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRLRLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(17, 6), (17, 7), (17, 8)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
