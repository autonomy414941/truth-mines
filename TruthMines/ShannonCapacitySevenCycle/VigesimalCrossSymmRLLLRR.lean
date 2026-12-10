import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLLLRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(18, 11), (18, 12), (18, 13)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
