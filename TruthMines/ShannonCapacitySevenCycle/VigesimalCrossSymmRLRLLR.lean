import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLRLLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(20, 12), (20, 13), (20, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
