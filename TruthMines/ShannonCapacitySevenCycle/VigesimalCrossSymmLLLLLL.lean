import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLLLLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(0, 0), (1, 0), (1, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
