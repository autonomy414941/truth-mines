import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRRRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(18, 9), (18, 10), (18, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
