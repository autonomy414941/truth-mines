import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_LRR_ok :
    checkFastSymmBlockBatch 1968 trigesimalCrossSepByA [(3, 3), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
