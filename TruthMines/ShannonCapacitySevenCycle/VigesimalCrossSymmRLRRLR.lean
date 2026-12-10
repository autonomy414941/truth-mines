import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLRRLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(21, 14), (21, 15), (21, 16)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
