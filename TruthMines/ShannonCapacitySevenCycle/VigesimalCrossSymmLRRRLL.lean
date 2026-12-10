import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRRRLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(14, 12), (14, 13), (14, 14), (15, 0), (15, 1), (15, 2), (15, 3), (15, 4), (15, 5), (15, 6), (15, 7), (15, 8), (15, 9), (15, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
