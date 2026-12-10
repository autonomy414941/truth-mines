import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRRLLRL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(16, 14), (16, 15), (16, 16)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
