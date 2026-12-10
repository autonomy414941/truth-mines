import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLRRLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(21, 11), (21, 12), (21, 13)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
