import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRRRLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(15, 11), (15, 12), (15, 13)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
