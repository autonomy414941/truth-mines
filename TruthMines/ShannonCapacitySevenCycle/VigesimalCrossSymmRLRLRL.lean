import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLRLRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(20, 15), (20, 16), (20, 17)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
