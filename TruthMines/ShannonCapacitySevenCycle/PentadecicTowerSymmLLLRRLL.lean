import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLRRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(8, 0), (8, 1), (8, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
