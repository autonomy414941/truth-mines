import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_RLLLLR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(17, 12), (17, 13), (17, 14)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
