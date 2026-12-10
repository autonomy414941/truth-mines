import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLLLRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(4, 2), (4, 3), (4, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
