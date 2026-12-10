import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRLLRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(10, 2), (10, 3), (10, 4)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
