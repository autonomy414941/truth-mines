import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLRLRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(7, 2), (7, 3), (7, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
