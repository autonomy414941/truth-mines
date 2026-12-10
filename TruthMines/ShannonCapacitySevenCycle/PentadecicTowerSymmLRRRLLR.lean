import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRRLLR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(18, 0), (18, 1), (18, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
