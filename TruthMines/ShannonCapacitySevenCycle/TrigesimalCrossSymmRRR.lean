import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_RRR_ok :
    checkFastSymmBlockBatch 1968 trigesimalCrossSepByA [(7, 5), (7, 6), (7, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
