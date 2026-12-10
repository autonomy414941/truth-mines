import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLRLRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(7, 5), (7, 6), (7, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
