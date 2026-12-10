import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRLRRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(17, 9), (17, 10), (17, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
