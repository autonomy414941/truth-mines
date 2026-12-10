import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLLLRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(3, 0), (3, 1), (3, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
