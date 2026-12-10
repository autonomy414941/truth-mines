import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLLRRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(19, 12), (19, 13), (19, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
