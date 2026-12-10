import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem vigesimalCross_symm_LRLRLL_ok :
    checkFastSymmBlockBatch 5636 vigesimalCrossSepByA [(10, 5), (10, 6), (10, 7)] = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
