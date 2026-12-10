import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRRRRR_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(13, 2), (13, 3), (13, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
