import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRLRRR_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(11, 3), (11, 4), (11, 5)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
