import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLRRRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(21, 17), (21, 18), (21, 19)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
