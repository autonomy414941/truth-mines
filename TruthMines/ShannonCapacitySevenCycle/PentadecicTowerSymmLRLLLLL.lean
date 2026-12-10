import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLLLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(13, 5), (13, 6), (13, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
