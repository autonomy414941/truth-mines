import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRLLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(9, 9), (10, 0), (10, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
