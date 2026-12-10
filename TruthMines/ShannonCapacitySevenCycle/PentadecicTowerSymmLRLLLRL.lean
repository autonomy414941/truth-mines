import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLLLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(13, 11), (13, 12), (13, 13)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
