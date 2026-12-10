import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLLRRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(19, 15), (19, 16), (19, 17)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
