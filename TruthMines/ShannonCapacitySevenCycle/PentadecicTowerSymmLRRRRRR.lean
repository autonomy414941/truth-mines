import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRRRRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(18, 18), (19, 0), (19, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
