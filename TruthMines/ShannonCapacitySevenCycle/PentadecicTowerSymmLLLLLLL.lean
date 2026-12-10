import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLLLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(0, 0), (1, 0), (1, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
