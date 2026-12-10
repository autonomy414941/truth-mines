import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLRLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(6, 3), (6, 4), (6, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
