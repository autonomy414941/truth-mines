import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRLLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(16, 8), (16, 9), (16, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
