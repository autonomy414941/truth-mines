import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLLRLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(5, 0), (5, 1), (5, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
