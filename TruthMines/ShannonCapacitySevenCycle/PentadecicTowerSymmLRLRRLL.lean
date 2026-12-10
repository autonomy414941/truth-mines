import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LRLRRLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(15, 12), (15, 13), (15, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
