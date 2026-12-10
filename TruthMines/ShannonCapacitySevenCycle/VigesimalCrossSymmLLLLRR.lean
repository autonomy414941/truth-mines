import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLLLRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(3, 3), (4, 0), (4, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
