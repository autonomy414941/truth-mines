import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRRLRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(13, 12), (13, 13), (14, 0), (14, 1), (14, 2), (14, 3), (14, 4), (14, 5), (14, 6), (14, 7), (14, 8), (14, 9), (14, 10), (14, 11)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
