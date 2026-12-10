import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRLRRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(17, 12), (17, 13), (17, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
