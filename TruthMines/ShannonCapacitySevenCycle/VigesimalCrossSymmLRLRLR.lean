import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRLRLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(10, 8), (10, 9), (10, 10)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
