import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LLRRLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(8, 3), (8, 4), (8, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
