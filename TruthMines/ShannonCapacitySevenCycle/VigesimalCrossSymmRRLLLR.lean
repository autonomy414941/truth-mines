import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RRLLLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(22, 15), (22, 16), (22, 17)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
