import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLRLLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(6, 6), (7, 0), (7, 1)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
