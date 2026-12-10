import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RRLLRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(22, 18), (22, 19), (22, 20)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
