import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_RLR_ok :
    checkFastSymmBlockBatch 1968 trigesimalCrossSepByA [(6, 3), (6, 4), (6, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
