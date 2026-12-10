import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRLRRL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(11, 0), (11, 1), (11, 2)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
