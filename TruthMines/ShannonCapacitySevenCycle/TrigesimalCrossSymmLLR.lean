import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_LLR_ok :
    checkFastSymmBlockBatch 1968 trigesimalCrossSepByA [(2, 0), (2, 1), (2, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
