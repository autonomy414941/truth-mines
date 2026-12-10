import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem pentadecicTower_symm_LLRLLLL_ok :
    checkFastSymmBlockBatch 4892 pentadecicTowerSepByA [(9, 3), (9, 4), (9, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
