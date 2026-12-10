import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLRLRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(20, 18), (20, 19), (20, 20), (21, 0), (21, 1), (21, 2), (21, 3), (21, 4), (21, 5), (21, 6), (21, 7), (21, 8), (21, 9), (21, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
