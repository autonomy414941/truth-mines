import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RRLLRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(22, 21), (22, 22)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
