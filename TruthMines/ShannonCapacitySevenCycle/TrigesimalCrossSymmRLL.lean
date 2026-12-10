import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_RLL_ok :
    checkFastSymmBlockBatch 1968 trigesimalCrossSepByA [(5, 3), (5, 4), (5, 5), (6, 0), (6, 1), (6, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
