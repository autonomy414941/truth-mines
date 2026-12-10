import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLLRRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(5, 3), (5, 4), (5, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
