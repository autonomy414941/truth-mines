import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RRLLLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(22, 12), (22, 13), (22, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
