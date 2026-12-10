import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRLRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(17, 3), (17, 4), (17, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
