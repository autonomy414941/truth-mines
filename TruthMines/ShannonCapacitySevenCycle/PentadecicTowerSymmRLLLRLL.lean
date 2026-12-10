import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_RLLLRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(19, 16), (19, 17), (19, 18)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
