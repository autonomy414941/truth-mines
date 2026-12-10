import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRRLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(17, 15), (17, 16), (17, 17)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
