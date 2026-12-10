import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem trigesimalCross_symm_RRL_ok :
    checkFastSymmBlockBatch 1968 trigesimalCrossSepByA [(6, 6), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
