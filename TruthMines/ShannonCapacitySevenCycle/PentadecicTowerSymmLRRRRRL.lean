import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRRRRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(18, 15), (18, 16), (18, 17)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
