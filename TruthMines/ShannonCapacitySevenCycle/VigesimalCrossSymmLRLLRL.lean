import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRLLRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(9, 9), (10, 0), (10, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
